import Successors
import Experiment
import Verifier
import Singleton
import Projects.Ziren.ZkmCoreMachine.Syscall.Examples

/-! A nonempty instance across all interfaces, including the extracted
instruction relation. External cryptographic interfaces use test doubles. -/
namespace ZirenDet.Sample
open Syscall Receivers Formal.Execution Formal.Execution.Example
open ZirenDet.Step (encode Represents)
open ZirenDet.Bridge.Alu (encodes_limbs)
open ZirenDet.Chips.SyscallInstrs.SyscallInstrs
  (constraints constraints_0 constraints_1 constraints_2 constraints_3)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def p : Isa.Program := ⟨4194304, [12]⟩
def boot := Isa.initState p.code []
def stop := after boot 0
def halt : Row := { haltRow with v16 := 0, v196 := 0 }
def pv : ℕ → F := values
def program := [encode 4194304 form]
def shard : Receivers.Shard := ⟨[(halt,boot)], [], [], [], [], []⟩
def regs : LinuxRow → ℕ → Isa.W := fun _ _ => 0
def env : Environment := ⟨fun c _ => c.2.mem, fun _ _ => True⟩

theorem checked : Premises program boot halt ∧ Reads pv halt := by
  refine ⟨⟨?_, single 4194304, List.mem_singleton.mpr (by decide),
    ⟨_, _, _, _, rfl, by decide, by decide⟩,
    holds_of (by decide) (by decide) (by decide)
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide))
      (encodes_limbs (by decide) (by decide) (by decide) (by decide) (by decide)),
    fun running => absurd (show Halts (boot.reg 2) by decide) running, by decide⟩, ?_⟩
  · unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
    repeat' apply And.intro
    all_goals decide
  · unfold Reads
    decide

private theorem empty : Ziren.Lookup.Balanced ([] : List (List F)) [] := by
  intro key
  simp

theorem net : Network program regs [shard] := by
  constructor
  · intro s hs
    have eq := List.mem_singleton.mp hs
    subst s
    refine ⟨?_, by simp [shard], by simp [shard], by simp [shard], by simp [shard], by simp [shard]⟩
    intro c hc
    have eq := List.mem_singleton.mp hc
    subst c
    exact checked.1
  · intro s hs
    have eq := List.mem_singleton.mp hs
    subst s
    exact ⟨empty, empty, empty⟩
  · exact ⟨empty, empty⟩
  · exact List.nodup_singleton _

def inv (s : Isa.State) (m : List F) : Prop :=
  s = if timestamp m = 8 then boot else stop

def trace : Trace Composition.Ziren.F (List F) LoggedState MachineRow where
  test := test
  point := coins
  alphabet := 2
  bus := bus
  decode := fun i => if i = 0 then initial pv else final pv
  seed := seed
  rows := [.inr halt]
  first := initial pv
  last := final pv
  receive := receive
  send := send
  sends := rfl
  receives := rfl
  clock := timestamp
  rep := fun s m => Represents inv s.1 m ∧ s.2 = []

theorem hardware : Nonempty (Hardware p env [shard] program regs trace (boot, []) (stop, [])) := by
  refine ⟨{
    pv := pv
    inv := inv
    xs := []
    init := []
    history := by simp [Lib.Memory.Supplies]
    net := net
    effects := by intros; trivial
    journal := fun _ => []
    representation := rfl
    advance := ?_
    reads := rfl
    writes := rfl
    first := rfl
    last := rfl
    time := rfl
    grows := ?_
    boot := ⟨⟨(shard_boundary _ _).1.mpr ⟨rfl, rfl⟩, rfl⟩, rfl⟩
    extract := fun _ h => Prod.ext h.2 rfl
    inputs := ?_
    preserve := ?_ }⟩
  · intro r hr s hs
    have eq : r = .inr halt := List.mem_singleton.mp hr
    subst r
    have eq : s = boot := hs.2
    subst s
    rfl
  · intro r hr
    have eq : r = .inr halt := List.mem_singleton.mp hr
    subst r
    decide
  · intro r hr s hs
    have eq : r = .inr halt := List.mem_singleton.mp hr
    subst r
    have eq : s = boot := hs.2
    subst s
    exact ⟨rfl, List.mem_cons_self, 12, rfl, by unfold Decode.Syscall; decide⟩
  · intro r hr s t hs legal
    have eq : r = .inr halt := List.mem_singleton.mp hr
    subst r
    have eq : s = boot := hs.2
    subst s
    obtain ⟨_, a, ⟨route, _⟩, _, rfl⟩ := legal
    cases a with
    | linux => exact absurd route.1 (by decide)
    | table => exact absurd route.2.1 (by decide)
    | localCall result =>
      have eq : result = 0 := route.2.2.2 (by decide) (by decide) route.1
      subst result
      rfl

-- The encoding distinguishes the empty output from every nonempty list.
def digestOf (bs : Bytes) : Fin 32 → Composition.Ziren.F :=
  if bs = [] then 0 else 1

/-- Exercise the two write paths, the descriptor filter and byte order.
These are byte extraction checks, separate from the HALT execution. -/
def writing (code fd : Isa.W) : Isa.State :=
  { boot with mem := Isa.Mem.empty.writeWord 100 0x44332211
              gpr := fun i => if i = 2 then code else if i = 4 then fd else
                if i = 5 then 101 else if i = 6 then 2 else 0 }

theorem write_controls :
    publicWrite (writing 2 3) (.inr halt) = [0x22, 0x33] ∧
    publicWrite (writing 4004 3) (.inr halt) = [0x22, 0x33] ∧
    publicWrite (writing 2 1) (.inr halt) = [] ∧
    publicWrite (writing 16 3) (.inr halt) = [] ∧
    digestOf [0x22] ≠ digestOf [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro eq
  exact one_ne_zero (congrFun eq 0)

#print axioms ZirenDet.Sample.write_controls

theorem acceptance :
    Nonempty (Hardware p env [shard] program regs trace (boot, []) (stop, [])) ∧
    Reads pv halt ∧ trace.rows ≠ [] ∧
    (verifier row).accepted ∧ (verifier row).native ∧
    ∃ order t, Lib.StateMachine.Run (Legal p env (gather [shard]) regs) boot order t ∧
      order ≠ [] ∧ t.pc = 0 ∧
      Written (Legal p env (gather [shard]) regs) publicWrite boot order t [] ∧
      (zkm_recursion_circuit.machine.summary row).exitCode = 0 ∧
      digestOf [] = (zkm_recursion_circuit.machine.summary row).committed := by
  obtain ⟨hw⟩ := hardware
  have full := accepted_ziren
    (valid := fun _ : Unit => True) (observe := fun _ => input)
    (witness := fun _ => wit) (commitment := fun _ => 0)
    (start := fun _ => (boot, [])) (stop := fun _ => (stop, [])) (Glue := fun _ _ => False)
    p [] (fun _ _ => 0) env [shard] regs program (verifier row) (fun _ => verifier row)
    (fun _ => trace) hash pair verify 0 0 0 auth verify 0 auth .native
    [child] 1 row child rfl rfl 0 [[()]] rfl
    (fun _ _ => shrunk)
    (fun _ => ⟨compressed, .cons (fun _ => ⟨(), rfl, ⟨trivial, accepts row⟩, projects⟩) .nil⟩)
    (fun _ _ => normalized) (by simp) (fun _ _ _ bad => bad.elim)
    digestOf []
    (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) (by
      intro _ _ _
      refine ⟨rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
      funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (fun _ => evaluated row) (fun _ _ _ => evaluated row)
    (fun _ _ _ _ => passed) (fun _ _ _ _ => balanced)
    (fun _ _ _ => hw) (fun _ _ => good) (accepts row)
  obtain ⟨leaves, _, _, _, code, output, order, t, w, run, done, history, same⟩ := full
  -- The test digest separates the empty stream from every other one.
  have empty : w = [] := by
    by_contra ne
    have h := congrFun same 0
    simp [digestOf, ne] at h
  subst empty
  have leaf := leaves () (by simp)
  refine ⟨⟨hw⟩, checked.2, List.cons_ne_nil _ _, leaf.1, leaf.2.1,
    order, t, run, ?_, done, history, code, output⟩
  intro emptyOrder
  subst order
  cases run
  exact absurd done (by decide)

#print axioms ZirenDet.Sample.acceptance
end
end ZirenDet.Sample
