import Claims.Execution.Acceptance

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open ZirenDet.Step (Represents)
open Lib.Memory

/-- A single fragment in the machine relation used by execution_root.
Recover the whole terminal state, including registers and memory, from
the boundary interpretation. -/
theorem checked_fragment {p : Isa.Program} {xs : List (Access F (List F) ℕ)}
    {init : List (Cell F (List F) ℕ)} {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W}
    {shards : List Shard} (history : Supplies xs init)
    (net : Network T regs shards) (env : Environment)
    (effects : ∀ c ∈ (gather shards).calls, ∀ a, Responds (gather shards) regs c a → env.permits c a)
    (pv : ℕ → F) (rows : List MachineRow) (inv : Isa.State → List F → Prop)
    (balance : Ziren.Lookup.Balanced (initial pv :: rows.map send) (final pv :: rows.map receive))
    (grows : ∀ r ∈ rows, timestamp (receive r) < timestamp (send r))
    (inputs : ∀ r ∈ rows, ∀ s, Represents inv s (receive r) → Inputs p T xs init (gather shards) s r)
    (preserve : ∀ r ∈ rows, ∀ s t, Represents inv s (receive r) →
      Legal p env (gather shards) regs s r t → inv t (send r))
    {start stop : Isa.State} (boot : Represents inv start (initial pv))
    (extract : ∀ t, Represents inv t (final pv) → t = stop) :
    (Composition.Ziren.Execution.machine (Legal p env (gather shards) regs)).run start stop :=
  Composition.Ziren.Execution.fragment
    (mixed_shard history net env effects pv rows inv balance grows inputs preserve) boot extract

#print axioms ZirenDet.Receivers.checked_fragment
#print axioms Composition.Ziren.Execution.fragment
#print axioms Composition.Ziren.Execution.published_fields
#print axioms Composition.Ziren.Execution.execution_root
end ZirenDet.Receivers

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open ZirenDet.Step (Represents)
open Lib.Memory Formal.Execution

variable {E : Type} [Field E]

/-- The executor's WRITE and SYS_WRITE both call write_fd. File descriptor 3
appends a2 bytes of pre-state memory at a1. This models successful in-range
buffers. The guest hasher and its binding to Core commitments remain external. -/
def publicWrite (s : Isa.State) : MachineRow → Bytes
  | .inl _ => []
  | .inr _ =>
    if (s.reg 2 = 2 ∨ s.reg 2 = 4004) ∧ s.reg 4 = 3 then
      (List.range (s.reg 6).toNat).map fun i => s.mem.readByte (s.reg 5 + BitVec.ofNat 32 i)
    else []

abbrev LoggedState := Isa.State × Bytes

open ZirenDet.Bridge.Alu (Encodes num toNat_word)

private theorem canonical {a b c d u v w z : F} {x : Isa.W}
    (one : Encodes [a,b,c,d] x) (two : Encodes [u,v,w,z] x) :
    [a,b,c,d] = [u,v,w,z] := by
  obtain ⟨left, eq⟩ := one
  obtain ⟨right, eq'⟩ := two
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at left right
  obtain ⟨ha, hb, hc, hd⟩ := left
  obtain ⟨hu, hv, hw, hz⟩ := right
  have same := congrArg BitVec.toNat (eq.trans eq'.symm)
  rw [toNat_word ha hb hc hd, toNat_word hu hv hw hz] at same
  unfold num at same
  simp only [List.cons.injEq, and_true]
  exact ⟨ZMod.val_injective _ (by omega), ZMod.val_injective _ (by omega),
    ZMod.val_injective _ (by omega), ZMod.val_injective _ (by omega)⟩

def digits (d : Fin 32 → F) (j : Fin 8) : List F :=
  [d ⟨4*j.val, by omega⟩, d ⟨4*j.val+1, by omega⟩,
   d ⟨4*j.val+2, by omega⟩, d ⟨4*j.val+3, by omega⟩]

def corePV (x : Composition.Ziren.Normalize.Input) (i : Nat) : F :=
  if h : i < 200 then x.core ⟨i, h⟩ else 0

/-- Guest hashing and provenance of each COMMIT argument are obligations
on the application. The empty, uninitialised case is restricted to a zero
digest and zero public words. Neither alternative assumes a root output. -/
def Sealed (T : List (List F)) (u : Shard) (x : Composition.Ziren.Normalize.Input)
    (bs : Bytes) (digest : Bytes → Fin 32 → F) : Prop :=
  (bs = [] ∧ digest [] = 0 ∧ (Composition.Ziren.Normalize.projected x).committed = 0) ∨
  ∀ j : Fin 8, ∃ c ∈ u.calls, Premises T c.2 c.1 ∧ Reads (corePV x) c.1 ∧
    c.2.reg 2 = 16 ∧ (c.2.reg 4).toNat = j.val ∧ Encodes (digits (digest bs) j) (c.2.reg 5)

theorem seal_eq {T : List (List F)} {u : Shard} {x : Composition.Ziren.Normalize.Input}
    {bs : Bytes} {digest : Bytes → Fin 32 → F} (h : Sealed T u x bs digest) :
    digest bs = (Composition.Ziren.Normalize.projected x).committed := by
  rcases h with ⟨rfl, zero, empty⟩ | writes
  · exact zero.trans empty.symm
  have matchWord (j : Fin 8) :
      digits (digest bs) j = digits (Composition.Ziren.Normalize.projected x).committed j := by
    obtain ⟨c, _, pre, read, call, index, arg⟩ := writes j
    obtain ⟨_, _, word, pos, enc⟩ := commit_row pre read call
    rw [index] at pos
    have got : word.map (corePV x) = digits (Composition.Ziren.Normalize.projected x).committed j := by
      fin_cases j <;> simp [committedValueDigest] at pos <;> subst word <;> rfl
    rw [got] at enc
    exact canonical arg enc
  funext i
  let j : Fin 8 := ⟨i.val / 4, by omega⟩
  have word := matchWord j
  simp only [digits, List.cons.injEq, and_true] at word
  obtain ⟨a,b,c,d⟩ := word
  have h : i.val = 4*j.val ∨ i.val = 4*j.val+1 ∨ i.val = 4*j.val+2 ∨ i.val = 4*j.val+3 := by
    dsimp [j]; omega
  rcases h with h|h|h|h
  · exact (show i = ⟨4*j.val, by omega⟩ from Fin.ext h) ▸ a
  · exact (show i = ⟨4*j.val+1, by omega⟩ from Fin.ext h) ▸ b
  · exact (show i = ⟨4*j.val+2, by omega⟩ from Fin.ext h) ▸ c
  · exact (show i = ⟨4*j.val+3, by omega⟩ from Fin.ext h) ▸ d

#print axioms ZirenDet.Receivers.seal_eq

/-- These premises mention the rows, their interpretations and the effects
of successful transitions. They do not assume that any transition succeeds. -/
structure Hardware (p : Isa.Program) (env : Environment) (shards : List Shard)
    (T : List (List F)) (regs : LinuxRow → ℕ → Isa.W)
    (q : Trace E (List F) LoggedState MachineRow) (start stop : LoggedState) where
  pv : ℕ → F
  inv : Isa.State → List F → Prop
  xs : List (Access F (List F) ℕ)
  init : List (Cell F (List F) ℕ)
  history : Supplies xs init
  net : Network T regs shards
  effects : ∀ c ∈ (gather shards).calls, ∀ a, Responds (gather shards) regs c a → env.permits c a
  journal : List F → Bytes
  representation : q.rep = fun s m => Represents inv s.1 m ∧ s.2 = journal m
  advance : ∀ r ∈ q.rows, ∀ s, Represents inv s (receive r) →
    journal (send r) = journal (receive r) ++ publicWrite s r
  reads : q.receive = receive
  writes : q.send = send
  first : q.first = initial pv
  last : q.last = final pv
  time : q.clock = timestamp
  grows : ∀ r ∈ q.rows, timestamp (receive r) < timestamp (send r)
  boot : Represents inv start.1 (initial pv) ∧ start.2 = journal (initial pv)
  extract : ∀ t, Represents inv t (final pv) → (t, journal (final pv)) = stop
  inputs : ∀ r ∈ q.rows, ∀ s, Represents inv s (receive r) → Inputs p T xs init (gather shards) s r
  preserve : ∀ r ∈ q.rows, ∀ s t, Represents inv s (receive r) →
    Legal p env (gather shards) regs s r t → inv t (send r)

theorem hardware_refines {p : Isa.Program} {env : Environment} {shards : List Shard}
    {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W}
    {q : Trace E (List F) LoggedState MachineRow} {start stop : LoggedState}
    (h : Hardware p env shards T regs q start stop) :
    q.Refinement (Record (Legal p env (gather shards) regs) publicWrite) start stop := by
  constructor
  · rw [h.representation, h.first]
    exact h.boot
  · rw [h.representation, h.last]
    rintro ⟨t, bytes⟩ ⟨rep, eq⟩
    change bytes = _ at eq
    subst bytes
    exact h.extract t rep
  · rw [h.time, h.reads, h.writes]
    exact h.grows
  · rw [h.representation, h.reads, h.writes]
    rintro r hr ⟨s, bytes⟩ ⟨rep, eq⟩
    obtain ⟨t, step, out⟩ :=
      mixed_next h.history h.net env h.effects q.rows h.inv h.inputs h.preserve r hr s rep
    exact ⟨(t, h.journal (send r)), ⟨step, (h.advance r hr s rep).trans
      (congrArg (· ++ publicWrite s r) eq.symm)⟩, out, rfl⟩

#print axioms ZirenDet.Receivers.hardware_refines
end ZirenDet.Receivers

namespace ZirenDet
open Composition.Ziren Composition.Ziren.Execution Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine Lib.StateMachine
open Formal.Execution Receivers

/-- Instantiate the kernel theorem with the actual row relation. The
program fixes both PCs, all registers, the trap flag and the loaded image.
Program commitment and local guest hash correspondence are explicit premises.
The published bytes are obtained from the actual ordered write history. -/
theorem accepted_ziren {A E W U : Type} [Field E] [Fintype E] [DecidableEq E]
    [CharP E 2130706433] {valid : A → Prop} {observe : A → Input}
    {witness : A → Normalize.Witness} {commitment : A → Digest Composition.Ziren.F}
    {start stop : A → LoggedState} {Glue : A → A → Prop}
    (p : Isa.Program) (memory : List (Isa.W × Isa.W))
    (programCommitment : Isa.Program → List (Isa.W × Isa.W) → Digest Composition.Ziren.F)
    (env : Environment) (shards : List Shard) (regs : LinuxRow → ℕ → Isa.W)
    (T : List (List ZirenDet.F)) (v : Check E) (check : A → Check E)
    (trace : A → Trace E (List ZirenDet.F) LoggedState MachineRow)
    (H : HashWords Composition.Ziren.F) (C : CompressPair Composition.Ziren.F)
    (V : VerifyChild Composition.Ziren.F W) (n : Fin 249)
    (k image : Digest Composition.Ziren.F) (auth : Admission Composition.Ziren.F)
    (ver : VerifyChild Composition.Ziren.F U) (sn : Fin 249) (sa : Admission Composition.Ziren.F)
    (kind : ShrinkKind) (cs : List (Child Composition.Ziren.F W)) (flag : Composition.Ziren.F)
    (r : Row Composition.Ziren.F) (c : Child Composition.Ziren.F U)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1) (d : Nat)
    (groups : List (List A)) (programImage : image = programCommitment p memory)
    (shrinkSound : v.accepted → v.native →
      shrinkProgram H C ver sn true k sa kind c v.proof.row)
    (compressSound : ver c (observeChild sn c) →
      compressProgram H C V n true k auth cs flag r c.row ∧
      List.Forall₂ (Descent check valid observe H C V n k d) cs groups)
    (normalize : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : groups.flatten.IsChain Glue)
    (seam : ∀ x y, Normalize.exit (observe x) = entry (observe y) → Glue x y → stop x = start y)
    (encode : Bytes → Fin 32 → Composition.Ziren.F) (published : Bytes)
    (initial : ∀ x, valid x → (observe x).cpu = true →
      (observe x).core 40 = (witness x).entry → (observe x).core 43 = 1 →
      start x = (Isa.initState p.code memory, []) ∧ commitment x = image ∧
      (witness x).entry = (p.code.toNat : Composition.Ziren.F))
    (terminal : ∀ y, valid y → (observe y).core 41 = 0 →
      (stop y).1.pc = 0 ∧ Sealed T (gather shards) (observe y) (stop y).2 encode)
    (values : encode published = (summary v.proof.row).committed)
    (outputBinding : ∀ a, encode a = encode published → a = published)
    (evaluated : v.rest.constraints v.proof → Lookups.Evaluated v.names v.extra v.proof)
    (leafEvaluated : ∀ x, valid x → (check x).rest.constraints (check x).proof →
      Lookups.Evaluated (check x).names (check x).extra (check x).proof)
    (openings : ∀ x, valid x → (check x).accepted → (check x).native → (trace x).test.accepts (trace x).point)
    (fractions : ∀ x, valid x → (check x).native → (trace x).test.correct →
      (trace x).bus.accepts (trace x).seed)
    (rows : ∀ x, valid x → (trace x).test.correct →
      Hardware p env shards T regs (trace x) (start x) (stop x))
    (outside : ∀ x, valid x → (trace x).outside) (accepted : v.accepted) :
    (∀ x ∈ groups.flatten, (check x).accepted ∧ (check x).native ∧ (trace x).bounds) ∧
    v.native ∧
    Statement (frontend (Certified check valid) observe) H kind flag c.row v.proof.row groups.flatten ∧
    (summary v.proof.row).programKey = H (keyWords (programCommitment p memory) p.code.toNat) ∧
    (summary v.proof.row).exitCode = 0 ∧
    encode published = (summary v.proof.row).committed ∧
    ∃ order t, Run (Legal p env (gather shards) regs) (Isa.initState p.code memory) order t ∧
      t.pc = 0 ∧ Written (Legal p env (gather shards) regs) publicWrite
        (Isa.initState p.code memory) order t published := by
  have interp : Interpretation valid observe witness commitment start stop image
      (p.code.toNat : Composition.Ziren.F) (Isa.initState p.code memory, [])
      ((fun t : Isa.State => t.pc = 0) ∘ Prod.fst) (encode ∘ Prod.snd) :=
    ⟨initial, fun y ok pc => ⟨(terminal y ok pc).1, seal_eq (terminal y ok pc).2⟩⟩
  rw [← programImage]
  exact accepted_execution (halt := fun t : Isa.State => t.pc = 0)
    v check trace (Legal p env (gather shards) regs) publicWrite
    H C V n k auth ver sn sa kind cs flag r c count single d groups shrinkSound
    compressSound normalize glued seam encode published interp values outputBinding evaluated
    ⟨leafEvaluated, openings, fractions, fun x h ok => hardware_refines (rows x h ok)⟩ outside accepted

#print axioms ZirenDet.accepted_ziren
end ZirenDet
