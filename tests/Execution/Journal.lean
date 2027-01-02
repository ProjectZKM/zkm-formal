import Boundary

/-! Syscall provenance of the public stream. A COMMIT must belong to
the same ordered execution as the writes whose digest it reports. -/
namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall Formal.Execution Lib.StateMachine
open ZirenDet.Bridge.Alu (Encodes)
open Composition.Ziren.Normalize

variable {p : Isa.Program} {env : Environment} {u : Shard} {regs : LinuxRow → ℕ → Isa.W}
  {s t : Isa.State} {rows : List MachineRow} {calls : List Call}

/-- The call includes the actual pre-state of this instruction. -/
inductive Events (step : Isa.State → MachineRow → Isa.State → Prop) :
    Isa.State → List MachineRow → Isa.State → List Call → Prop where
  | done (s : Isa.State) : Events step s [] s []
  | cpu {s a t r rs cs} : step s (.inl r) a → Events step a rs t cs →
      Events step s (.inl r :: rs) t cs
  | syscall {s a t r rs cs} : step s (.inr r) a → Events step a rs t cs →
      Events step s (.inr r :: rs) t ((r,s)::cs)

variable {step : Isa.State → MachineRow → Isa.State → Prop}

theorem events_of_run (run : Run step s rows t) : ∃ cs, Events step s rows t cs := by
  induction run with
  | nil => exact ⟨[], .done _⟩
  | @cons s r a rs t h _ ih =>
    obtain ⟨cs, log⟩ := ih
    cases r with
    | inl => exact ⟨_, .cpu h log⟩
    | inr => exact ⟨_, .syscall h log⟩

def stream (cs : List Call) : Bytes :=
  cs.flatMap fun c => publicWrite c.2 (.inr c.1)

theorem writes_of_events (log : Events step s rows t calls) :
    Written step publicWrite s rows t (stream calls) := by
  induction log with
  | done => exact .nil _
  | cpu h _ ih => exact .cons h ih
  | syscall h _ ih => exact .cons h ih

theorem called (log : Events (Legal p env u regs) s rows t calls) :
    ∀ c ∈ calls, c ∈ u.calls := by
  induction log with
  | done => simp
  | cpu _ _ ih => exact ih
  | syscall h _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|tail
    · exact h.1.2.1
    · exact ih c tail

/-- Guest obligation on a concrete sequence of calls. Hash the bytes
preceding each COMMIT. There can be no further public writes afterwards.
No verifier public value or claimed output is an input to this predicate. -/
def Commits (encode : Bytes → Fin 32 → F) (cs : List Call) : Prop :=
  ∀ j : Fin 8, ∃ pre c post, cs = pre ++ (c : Call) :: post ∧ stream post = [] ∧
    c.2.reg 2 = 16 ∧ (c.2.reg 4).toNat = j.val ∧ Encodes (digits (encode (stream pre)) j) (c.2.reg 5)

/-- Public-value routing is separate from the guest algorithm. For a
COMMIT, the relevant PV reads must be those of the terminal observation.
An untouched digest is permitted only on the empty stream. -/
def RoutedDigest (x : Input) (cs : List Call) : Prop :=
  (∀ c ∈ cs, c.2.reg 2 = 16 → Reads (corePV x) c.1) ∧
  ((∀ c ∈ cs, c.2.reg 2 ≠ 16) → (projected x).committed = 0)

def Guest (encode : Bytes → Fin 32 → F) (cs : List Call) : Prop :=
  (stream cs = [] ∧ encode [] = 0 ∧ ∀ c ∈ cs, c.2.reg 2 ≠ 16) ∨ Commits encode cs

theorem events_sealed {T : List (List F)} {shards : List Shard} {x : Input}
    {encode : Bytes → Fin 32 → F}
    (net : Network T regs shards) (log : Events (Legal p env (gather shards) regs) s rows t calls)
    (guest : Guest encode calls) (route : RoutedDigest x calls) :
    Sealed T (gather shards) x (stream calls) encode := by
  rcases guest with ⟨none, empty, noCommit⟩|commits
  · exact Or.inl ⟨none, empty, route.2 noCommit⟩
  right
  intro j
  obtain ⟨pre, c, post, eq, late, code, ix, arg⟩ := commits j
  have member : c ∈ calls := eq.symm ▸ List.mem_append_right pre List.mem_cons_self
  have mem := called log c member
  have bytes : stream calls = stream pre := by
    rw [eq]
    unfold stream
    rw [List.flatMap_append, List.flatMap_cons]
    change stream pre ++ (publicWrite c.2 (.inr c.1) ++ stream post) = stream pre
    simp [publicWrite, code, late]
  rw [bytes]
  exact ⟨c, mem, (gather_sound net.sound).calls c mem, route.1 c member code, code, ix, arg⟩

#print axioms ZirenDet.Receivers.events_of_run
#print axioms ZirenDet.Receivers.writes_of_events
#print axioms ZirenDet.Receivers.called
#print axioms ZirenDet.Receivers.events_sealed
end ZirenDet.Receivers

namespace ZirenDet
open Composition.Ziren Composition.Ziren.Execution Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine Lib.StateMachine
open Formal.Execution Receivers

open ZirenDet.Syscall

/-- Conditional acceptance with a checked application key. The caller supplies
the authenticated effects at each cut, receiver semantics, delay-slot links,
COMMIT read routing and a guest hashing contract. The output history, seam
equalities, boot state and occurrence of each selected call are derived. -/
theorem accepted_program {A E W U : Type} [Field E] [Fintype E] [DecidableEq E]
    [CharP E 2130706433] {valid : A → Prop} {observe : A → Input}
    {witness : A → Normalize.Witness} {commitment : A → Digest Composition.Ziren.F}
    {start stop : A → Isa.State}
    (p : Isa.Program) (memory : List (Isa.W × Isa.W))
    (programCommitment : Isa.Program → List (Isa.W × Isa.W) → Digest Composition.Ziren.F)
    (env : Environment) (shards : List Shard) (regs : LinuxRow → ℕ → Isa.W)
    (T : List (List ZirenDet.F)) (v : Check E) (check : A → Check E)
    (trace : A → Trace E (List ZirenDet.F) Isa.State MachineRow)
    (H : HashWords Composition.Ziren.F) (C : CompressPair Composition.Ziren.F)
    (V : VerifyChild Composition.Ziren.F W) (n : Fin 249)
    (k : Digest Composition.Ziren.F) (auth : Admission Composition.Ziren.F)
    (ver : VerifyChild Composition.Ziren.F U) (sn : Fin 249) (sa : Admission Composition.Ziren.F)
    (kind : ShrinkKind) (cs : List (Child Composition.Ziren.F W)) (flag : Composition.Ziren.F)
    (r : Row Composition.Ziren.F) (c : Child Composition.Ziren.F U)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1) (d : Nat)
    (groups : List (List A))
    (shrinkSound : v.accepted → v.native →
      shrinkProgram H C ver sn true k sa kind c v.proof.row)
    (compressSound : ver c (observeChild sn c) →
      compressProgram H C V n true k auth cs flag r c.row ∧
      List.Forall₂ (Descent check valid observe H C V n k d) cs groups)
    (normalize : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (history : ZirenDet.F → List Update)
    (empty : history 1 = [])
    (front : ∀ x, Frontiers (Isa.initState p.code memory) history (observe x) (start x) (stop x))
    (delay : groups.flatten.IsChain (fun x y => (observe x).core 176 = (observe y).core 175))
    (bootDelay : ∀ x, valid x → (observe x).cpu = true → (observe x).core 43 = 1 →
      ((observe x).core 175).val = (p.code + 4).toNat)
    (fits : p.code.toNat < 2130706433)
    (requested : (summary v.proof.row).programKey = H (keyWords (programCommitment p memory) p.code.toNat))
    (net : Network T regs shards)
    (encode : Bytes → Fin 32 → Composition.Ziren.F) (published : Bytes)
    (guest : ∀ rs t cs, Events (Legal p env (gather shards) regs)
      (Isa.initState p.code memory) rs t cs → t.pc = 0 → Guest encode cs)
    (route : ∀ y, valid y → (observe y).core 41 = 0 → ∀ rs cs,
      Events (Legal p env (gather shards) regs) (Isa.initState p.code memory) rs (stop y) cs →
      RoutedDigest (observe y) cs)
    (values : encode published = (summary v.proof.row).committed)
    (evaluated : v.rest.constraints v.proof → Lookups.Evaluated v.names v.extra v.proof)
    (leafEvaluated : ∀ x, valid x → (check x).rest.constraints (check x).proof →
      Lookups.Evaluated (check x).names (check x).extra (check x).proof)
    (openings : ∀ x, valid x → (check x).accepted → (check x).native → (trace x).test.accepts (trace x).point)
    (fractions : ∀ x, valid x → (check x).native → (trace x).test.correct →
      (trace x).bus.accepts (trace x).seed)
    (rows : ∀ x, valid x → (trace x).test.correct →
      Plain p env shards T regs (observe x) (trace x) (start x) (stop x))
    (outside : ∀ x, valid x → (trace x).outside) (accepted : v.accepted) :
    (∃ x, valid x ∧
      H (keyWords (commitment x) (witness x).entry) = H (keyWords (programCommitment p memory) p.code.toNat) ∧
      keyWords (commitment x) (witness x).entry ≠ keyWords (programCommitment p memory) p.code.toNat) ∨
    ((∀ x ∈ groups.flatten, (check x).accepted ∧ (check x).native ∧ (trace x).bounds) ∧
    v.native ∧
    Statement (frontend (Certified check valid) observe) H kind flag c.row v.proof.row groups.flatten ∧
    (summary v.proof.row).programKey = H (keyWords (programCommitment p memory) p.code.toNat) ∧
    (summary v.proof.row).exitCode = 0 ∧
    encode published = (summary v.proof.row).committed ∧
    ∃ order t written, Run (Legal p env (gather shards) regs) (Isa.initState p.code memory) order t ∧
      t.pc = 0 ∧ Written (Legal p env (gather shards) regs) publicWrite
        (Isa.initState p.code memory) order t written ∧ encode written = encode published) := by
  by_cases collision : ∃ x, valid x ∧
      H (keyWords (commitment x) (witness x).entry) = H (keyWords (programCommitment p memory) p.code.toNat) ∧
      keyWords (commitment x) (witness x).entry ≠ keyWords (programCommitment p memory) p.code.toNat
  · exact Or.inl collision
  right
  have binding : ∀ x, valid x →
      H (keyWords (commitment x) (witness x).entry) = H (keyWords (programCommitment p memory) p.code.toNat) →
      keyWords (commitment x) (witness x).entry = keyWords (programCommitment p memory) p.code.toNat :=
    fun x ok eq => Classical.byContradiction fun ne => collision ⟨x, ok, eq, ne⟩
  have init : ∀ x, valid x → (observe x).cpu = true →
      (observe x).core 40 = (witness x).entry → (observe x).core 43 = 1 →
      (summary v.proof.row).programKey = H (keyWords (commitment x) (witness x).entry) →
      start x = Isa.initState p.code memory ∧ commitment x = programCommitment p memory ∧
        (witness x).entry = p.code.toNat := by
    intro x ok cpu pc first key
    have preimage := binding x ok (key.symm.trans requested)
    unfold Normalize.keyWords at preimage
    obtain ⟨fields, singleton⟩ := List.append_inj preimage (by simp)
    have bound := List.ofFn_injective fields
    have code := (List.cons.inj singleton).1
    refine ⟨boot_frame (front x) empty first ?_ (bootDelay x ok cpu first), bound, code⟩
    rw [pc, code, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt fits
  obtain ⟨all, native, stmt, key, zero, order, y, ok, pc, run, digest⟩ :=
    accepted_path v check trace (Legal p env (gather shards) regs)
      H C V n k auth ver sn sa kind cs flag r c count single d groups
      shrinkSound compressSound normalize delay
      (fun x y joint slot => link_frames (front x) (front y) joint slot) init evaluated
      ⟨leafEvaluated, openings, fractions, fun x h yes => plain_refines net (front x) (rows x h yes)⟩
      outside accepted
  have halted := terminal_pc (front y) pc
  obtain ⟨calls, log⟩ := events_of_run run
  have sealed := events_sealed net log (guest _ _ _ log halted) (route y ok pc _ _ log)
  exact ⟨all, native, stmt, key, zero, values, order, stop y, stream calls, run, halted,
    writes_of_events log, (seal_eq sealed).trans (digest.trans values.symm)⟩

#print axioms ZirenDet.accepted_program
end ZirenDet
