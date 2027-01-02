import Successors

/-! ISA boundaries for a plain state trace. No journal belongs to the
State ports. The input tapes are abstract records of architectural writes. -/
namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall Lib.Memory Formal.Execution
open ZirenDet.Step (At Represents)
open Composition.Ziren.Normalize

/-- A projection of the architectural effects that must be supplied by
the memory, instruction and receiver histories. The two PCs come from PV. -/
inductive Update where
  | reg (index : Fin 32) (value : Isa.W)
  | byte (address : Isa.W) (value : BitVec 8)
  | hi (value : Isa.W)
  | lo (value : Isa.W)
  | trap

def update (s : Isa.State) : Update → Isa.State
  | .reg i v => s.setReg i v
  | .byte a b => {s with mem := s.mem.writeByte a b}
  | .hi v => {s with hi := v}
  | .lo v => {s with lo := v}
  | .trap => {s with trapped := true}

/-- Use the same ordered effects at both sides of a cut. In particular
the sparse memory is reconstructed in insertion order. -/
def frame (boot : Isa.State) (writes : List Update) (s : Isa.State) : Prop :=
  s = {writes.foldl update boot with pc := s.pc, nextPc := s.nextPc}

structure Frontiers (boot : Isa.State) (history : F → List Update)
    (x : Input) (s t : Isa.State) : Prop where
  enter : At s (initial (corePV x))
  leave : At t (final (corePV x))
  before : frame boot (history (entry x).shard) s
  after : frame boot (history (Composition.Ziren.Normalize.exit x).shard) t

/-- The Normalize entry omits the delay slot. Consequently field 176 of
the predecessor and field 175 of the successor require a separate check. -/
theorem link_frames {boot s t u v : Isa.State} {history : F → List Update}
    {x y : Input} (left : Frontiers boot history x s t) (right : Frontiers boot history y u v)
    (joint : Composition.Ziren.Normalize.exit x = entry y)
    (delay : x.core 176 = y.core 175) : t = u := by
  obtain ⟨a,b⟩ := (shard_boundary _ _).2.mp left.leave
  obtain ⟨c,d⟩ := (shard_boundary _ _).1.mp right.enter
  have same : x.core 41 = y.core 40 := congrArg (fun z => z.pc) joint
  have pc : t.pc = u.pc := BitVec.eq_of_toNat_eq
    (a.symm.trans ((congrArg ZMod.val same).trans c))
  have next : t.nextPc = u.nextPc := BitVec.eq_of_toNat_eq
    (b.symm.trans ((congrArg ZMod.val delay).trans d))
  have lhs := left.after
  unfold frame at lhs
  rw [joint, pc, next] at lhs
  exact lhs.trans right.before.symm

/-- In the opposite direction, agreement of the states forces this extra
public-value check. A proof about only the current PC cannot replace it. -/
theorem delay_required {boot s t u v : Isa.State} {history : F → List Update}
    {x y : Input} (left : Frontiers boot history x s t) (right : Frontiers boot history y u v)
    (same : t = u) : x.core 176 = y.core 175 := by
  subst u
  exact ZMod.val_injective _
    (((shard_boundary _ _).2.mp left.leave).2.trans
      ((shard_boundary _ _).1.mp right.enter).2.symm)

theorem boot_frame {boot s t : Isa.State} {history : F → List Update}
    {x : Input} (front : Frontiers boot history x s t) (empty : history 1 = [])
    (first : x.core 43 = 1) (start : (x.core 40).val = boot.pc.toNat)
    (delay : (x.core 175).val = boot.nextPc.toNat) : s = boot := by
  obtain ⟨a,b⟩ := (shard_boundary _ _).1.mp front.enter
  have pc : s.pc = boot.pc := BitVec.eq_of_toNat_eq (a.symm.trans start)
  have next : s.nextPc = boot.nextPc := BitVec.eq_of_toNat_eq (b.symm.trans delay)
  have lhs := front.before
  unfold frame at lhs
  rw [show (entry x).shard = 1 from first, empty, pc, next] at lhs
  exact lhs

theorem terminal_pc {boot s t : Isa.State} {history : F → List Update}
    {x : Input} (front : Frontiers boot history x s t) (zero : x.core 41 = 0) :
    t.pc = 0 := by
  have a := ((shard_boundary _ _).2.mp front.leave).1
  change (x.core 41).val = t.pc.toNat at a
  rw [zero] at a
  exact BitVec.eq_of_toNat_eq a.symm

/-- Only local row inputs and invariant preservation remain. The actual
receiver network supplies the candidate response for each syscall. -/
structure Plain (p : Isa.Program) (env : Environment) (shards : List Shard)
    (T : List (List F)) (regs : LinuxRow → ℕ → Isa.W)
    {E : Type} [Field E] (x : Input) (q : Trace E (List F) Isa.State MachineRow)
    (start stop : Isa.State) where
  inv : Isa.State → List F → Prop
  xs : List (Access F (List F) ℕ)
  init : List (Cell F (List F) ℕ)
  history : Supplies xs init
  effects : ∀ c ∈ (gather shards).calls, ∀ a, Responds (gather shards) regs c a → env.permits c a
  representation : q.rep = Represents inv
  reads : q.receive = receive
  writes : q.send = send
  first : q.first = initial (corePV x)
  last : q.last = final (corePV x)
  time : q.clock = timestamp
  grows : ∀ r ∈ q.rows, timestamp (receive r) < timestamp (send r)
  boot : inv start (initial (corePV x))
  extract : ∀ t, Represents inv t (final (corePV x)) → t = stop
  inputs : ∀ r ∈ q.rows, ∀ s, Represents inv s (receive r) → Inputs p T xs init (gather shards) s r
  preserve : ∀ r ∈ q.rows, ∀ s t, Represents inv s (receive r) →
    Legal p env (gather shards) regs s r t → inv t (send r)

theorem plain_refines {p : Isa.Program} {env : Environment} {shards : List Shard}
    {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {E : Type} [Field E]
    {x : Input} {q : Trace E (List F) Isa.State MachineRow}
    {boot start stop : Isa.State} {history : F → List Update}
    (net : Network T regs shards) (front : Frontiers boot history x start stop)
    (h : Plain p env shards T regs x q start stop) :
    q.Refinement (Legal p env (gather shards) regs) start stop := by
  constructor
  · rw [h.representation, h.first]
    exact ⟨front.enter, h.boot⟩
  · rw [h.representation, h.last]
    exact h.extract
  · rw [h.time, h.reads, h.writes]
    exact h.grows
  · rw [h.representation, h.reads, h.writes]
    exact mixed_next h.history net env h.effects q.rows h.inv h.inputs h.preserve

#print axioms ZirenDet.Receivers.plain_refines
#print axioms ZirenDet.Receivers.link_frames
#print axioms ZirenDet.Receivers.delay_required
#print axioms ZirenDet.Receivers.boot_frame
#print axioms ZirenDet.Receivers.terminal_pc
#print axioms Formal.Execution.accepted_path
#print axioms Composition.Ziren.Execution.execution_path
end ZirenDet.Receivers
