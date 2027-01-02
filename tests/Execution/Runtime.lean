import Idle

/-! Calling convention of syscall_halt at Ziren bf38a7e (unchanged since 0d7c47d). The input is
the sequence of real syscall pre-states. Code generation, hasher updates
and the link between the receiver reads and the terminal PV are external. -/
namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall Formal.Execution Composition.Ziren.Normalize
open ZirenDet.Bridge.Alu (encodes_cast)

abbrev HashBytes := Bytes → Fin 32 → BitVec 8

def fields (hash : HashBytes) (bs : Bytes) : Fin 32 → F :=
  fun i => Bridge.Alu.cast (hash bs i)

/-- Rust u32::from_le_bytes on the four positions of word j. -/
def loadWord (b : Fin 32 → BitVec 8) (j : Fin 8) : Isa.W :=
  b ⟨4*j.val+3, by omega⟩ ++ b ⟨4*j.val+2, by omega⟩ ++
  b ⟨4*j.val+1, by omega⟩ ++ b ⟨4*j.val, by omega⟩

/-- Eight digest commits, eight deferred-proof commits and HALT, in that
order. Deferred payloads are arbitrary here. The two guest feature variants
supply different payloads but do not change these call numbers. -/
structure Suffix (hash : HashBytes) (cs : List Call) where
  prior : List Call
  words : Fin 8 → Call
  deferred : Fin 8 → Call
  halt : Call
  order : cs = prior ++ (List.ofFn words ++ List.ofFn deferred ++ [halt])
  commit : ∀ j, (words j).2.reg 2 = 16 ∧ ((words j).2.reg 4).toNat = j.val ∧
    (words j).2.reg 5 = loadWord (hash (stream prior)) j
  defer : ∀ j, (deferred j).2.reg 2 = 26 ∧ ((deferred j).2.reg 4).toNat = j.val
  finish : halt.2.reg 2 = 0

variable {hash : HashBytes} {cs : List Call} {x : Input}
  {p : Isa.Program} {env : Environment} {shards : List Shard} {regs : LinuxRow → ℕ → Isa.W}
  {s t : Isa.State} {rows : List MachineRow} {T : List (List F)}

/-- HALT sends the PC to zero. A program without an instruction there
cannot execute further CPU rows after its last syscall. -/
theorem halt_last {last : Call} (missing : p.fetch 0 = none)
    (log : Events (Legal p env (gather shards) regs) s rows t cs)
    (endCall : cs.getLast? = some last) (code : last.2.reg 2 = 0) :
    rows.getLast? = some (.inr last.1) := by
  induction log with
  | done => simp at endCall
  | @cpu _ _ _ _ rs calls _ _ ih =>
    have later := ih endCall
    cases rs with
    | nil => simp at later
    | cons => exact later
  | @syscall start a _ r rs calls h rest ih =>
    cases calls with
    | cons =>
      have later := ih endCall
      cases rs with
      | nil => simp at later
      | cons => exact later
    | nil =>
      obtain rfl := Option.some.inj endCall
      have zero : start.reg 2 = 0 := code
      obtain ⟨_, answer, _, _, rfl⟩ := h
      have stopped : (finish env.memory (r,start) answer).pc = 0 := by
        have halts : Halts (start.reg 2) := by rw [zero]; decide
        cases answer <;> exact after_halt start 0 halts
      cases rest with
      | done => rfl
      | cpu step _ =>
        have moves := step.2.2.1
        unfold Isa.step at moves
        rw [stopped, missing] at moves
        cases moves

#print axioms ZirenDet.Receivers.halt_last

namespace Suffix
variable (r : Suffix hash cs)
include r

theorem length : cs.length = r.prior.length + 17 := by
  have eq := congrArg List.length r.order
  simpa using eq

theorem quiet : stream cs = stream r.prior := by
  have same : ∀ c ∈ (List.ofFn r.words ++ List.ofFn r.deferred ++ [r.halt]),
      publicWrite c.2 (.inr c.1) = [] := by
    intro c h
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at h
    rcases h with ((⟨i,rfl⟩|⟨i,rfl⟩)|rfl)
    · simp [publicWrite, (r.commit i).1]
    · simp [publicWrite, (r.defer i).1]
    · simp [publicWrite, r.finish]
  have empty : stream (List.ofFn r.words ++ List.ofFn r.deferred ++ [r.halt]) = [] :=
    List.flatMap_eq_nil_iff.mpr same
  conv => lhs; rw [r.order]
  unfold stream at *
  rw [List.flatMap_append, empty, List.append_nil]

/-- Routing is needed only for the eight selected rows and HALT. It
does not require that every earlier COMMIT reads the terminal words. -/
def ReadsFinal (x : Input) : Prop :=
  (∀ i, Reads (corePV x) (r.words i).1) ∧ Reads (corePV x) r.halt.1

theorem checked (net : Network T regs shards)
    (log : Events (Legal p env (gather shards) regs) s rows t cs)
    (route : r.ReadsFinal x) (zero : x.core 42 = 0) :
    fields hash (stream cs) = (projected x).committed ∧
    cs.getLast? = some r.halt ∧ r.halt.2.reg 4 = 0 := by
  have mem := called log
  have pre := (gather_sound net.sound).calls
  have last : cs.getLast? = some r.halt := by
    conv => lhs; rw [r.order]
    simp
  have h := halt_row (pre r.halt (mem _ (List.mem_of_getLast? last))) route.2 r.finish
  have exit : (x.core 42).val = (r.halt.2.reg 4).toNat := h.2.2.2.1
  rw [zero] at exit
  refine ⟨seal_eq (T := T) (u := gather shards) (Or.inr ?_), last, BitVec.eq_of_toNat_eq exit.symm⟩
  intro i
  have member : r.words i ∈ cs := by
    apply Eq.mpr (congrArg (fun xs => r.words i ∈ xs) r.order)
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  obtain ⟨code, pos, arg⟩ := r.commit i
  exact ⟨r.words i, mem _ member, pre _ (mem _ member), route.1 i, code, pos,
    by rw [arg, r.quiet]; exact encodes_cast _ _ _ _⟩

end Suffix

#print axioms ZirenDet.Receivers.Suffix.length
#print axioms ZirenDet.Receivers.Suffix.quiet
#print axioms ZirenDet.Receivers.Suffix.checked
end ZirenDet.Receivers

namespace ZirenDet
open Composition.Ziren Composition.Ziren.Execution Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine Lib.StateMachine
open Formal.Execution Receivers

open ZirenDet.Syscall

private theorem any_edges {A : Type} : ∀ xs : List A, xs.IsChain (fun _ _ => True)
  | [] => by simp
  | [_] => by simp
  | _ :: y :: xs => List.isChain_cons_cons.mpr ⟨trivial, any_edges (y :: xs)⟩

/-- Conditional execution for guests following the pinned syscall_halt
convention. Idle shards have no machine instructions. Every actual CPU
boundary is checked by Normalize. The final syscall and its exit argument
are part of the conclusion, in addition to the published exit code. -/
theorem accepted_runtime {A E W U : Type} [Field E] [Fintype E] [DecidableEq E]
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
    (idle : ∀ x, valid x → (trace x).test.correct → (observe x).cpu = false →
      (trace x).rows = [])
    (missing : p.fetch 0 = none)
    (fits : p.code.toNat + 4 < 2130706433)
    (requested : (summary v.proof.row).programKey = H (keyWords (programCommitment p memory) p.code.toNat))
    (net : Network T regs shards)
    (hash : HashBytes) (published : Bytes)
    (runtime : ∀ y, valid y → (observe y).core 41 = 0 → ∀ rs calls,
      Events (Legal p env (gather shards) regs) (Isa.initState p.code memory)
        rs (resume (stop y)) calls → ∃ tail : Suffix hash calls, tail.ReadsFinal (observe y))
    (values : fields hash published = (summary v.proof.row).committed)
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
    fields hash published = (summary v.proof.row).committed ∧
    ∃ order t calls last written, Run (Legal p env (gather shards) regs)
      (Isa.initState p.code memory) order t ∧ t.pc = 0 ∧
      Events (Legal p env (gather shards) regs) (Isa.initState p.code memory) order t calls ∧
      order.getLast? = some (.inr last.1) ∧ calls.getLast? = some last ∧ last.2.reg 2 = 0 ∧ last.2.reg 4 = 0 ∧
      Written (Legal p env (gather shards) regs) publicWrite
        (Isa.initState p.code memory) order t written ∧ fields hash written = fields hash published) := by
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
      resume (start x) = Isa.initState p.code memory ∧ commitment x = programCommitment p memory ∧
        (witness x).entry = p.code.toNat := by
    intro x ok _ pc first key
    have preimage := binding x ok (key.symm.trans requested)
    unfold Normalize.keyWords at preimage
    obtain ⟨fields, singleton⟩ := List.append_inj preimage (by simp)
    have bound := List.ofFn_injective fields
    have code := (List.cons.inj singleton).1
    refine ⟨resume_boot (front x) empty first ?_ fits, bound, code⟩
    rw [pc, code, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (show p.code.toNat < 2130706433 by omega)
  have checks := fun x (ok : valid x) =>
    (assertions_iff _ _).mp (normalize x ok).asserted
  obtain ⟨all, native, stmt, key, zero, order, y, ok, pc, run, digest⟩ :=
    accepted_path (start := resume ∘ start) (stop := resume ∘ stop)
      (Glue := fun _ _ => True) v check (fun x => boundaryTrace (observe x) (trace x))
      (Legal p env (gather shards) regs)
      H C V n k auth ver sn sa kind cs flag r c count single d groups
      shrinkSound compressSound normalize (any_edges _)
      (fun x y joint _ => resume_joint (front x) (front y) joint) init evaluated
      ⟨leafEvaluated, openings, fractions, fun x h yes =>
        resume_refines (front x) (checks x h) (idle x h yes)
          (plain_refines net (front x) (rows x h yes))⟩
      outside accepted
  obtain ⟨calls, log⟩ := events_of_run run
  obtain ⟨tail, route⟩ := runtime y ok pc order calls log
  obtain ⟨committed, last, code⟩ := tail.checked net log route (checks y ok).succeeds
  exact ⟨all, native, stmt, key, zero, values, order, resume (stop y), calls, tail.halt, stream calls,
    run, (show (stop y).pc = 0 from terminal_pc (front y) pc), log,
    halt_last missing log last tail.finish, last, tail.finish, code, writes_of_events log,
    committed.trans (digest.trans values.symm)⟩

#print axioms ZirenDet.accepted_runtime
end ZirenDet
