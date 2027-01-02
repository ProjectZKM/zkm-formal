import Claims.Execution.Acceptance

/-! One successful CPU shard, one Compress and one native Shrink.
The hash and child interfaces are deliberately small test doubles. -/
namespace Formal.Execution.Example
open Composition.Ziren Composition.Ziren.Normalize Spec.Ziren zkm_recursion_circuit.machine
open Proofs.Ziren.ZkmRecursionCircuit
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def values (i : Nat) : F :=
  if i = 40 then 4194304 else if i = 43 ∨ i = 44 then 1 else
  if i = 173 then 8 else if i = 174 then 13 else
  if i = 175 then 4194308 else if i = 176 then 4 else 0

def input : Input := ⟨fun i => values i.val, true, 0, 0, 0, 0, 0, 1⟩
def wit : Normalize.Witness := ⟨true, true, false, 1, 4194304, 0, 0⟩
def hash : HashWords F := fun _ => 0
def pair : CompressPair F := fun _ _ => 0
def row : Row F := fun i =>
  if i.val = 40 then 4194304 else
  if i.val = 42 ∨ i.val = 44 ∨ i.val = 237 ∨ i.val = 238 then 1 else
  if i.val = 43 ∨ i.val = 45 then 2 else 0

def child : Child F Unit := ⟨0, 0, row, 0, ()⟩
def verify : VerifyChild F Unit := fun c words => c = child ∧ words = observeChild 0 child
def auth : Admission F := ⟨[⟨[], [], rfl⟩], [0], rfl⟩

theorem normalized : Normalized hash input wit 0 := by
  refine ⟨(assertions_iff _ _).mpr ?_, rfl⟩
  refine ⟨.inr rfl, iff_of_true rfl rfl, fun _ => ⟨rfl, ?_⟩,
    by simp [wit], by simp [input], fun _ => ⟨by decide, by decide, by decide⟩, rfl,
    by simp [wit], by simp [wit], ⟨1, by decide, by decide⟩⟩
  intro i
  fin_cases i <;> exact ⟨rfl, rfl⟩

theorem projects : Projects input row := by
  simp only [Projects, summary, projected, Summary.mk.injEq]
  repeat' first | rfl | apply And.intro | (funext i; fin_cases i <;> rfl)

private theorem admission : Children hash pair verify 0 true 0 auth [child] := by
  exact ⟨⟨rfl, fun _ => rfl, trivial⟩, by
    intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, (observations 0 child).symm⟩⟩

private theorem digest : stored row = hash (reduceWords row) := by
  funext i; fin_cases i <;> rfl

private theorem reduced : reduceRow hash row = row := by
  funext i
  unfold reduceRow withDigest
  split
  · rfl
  · simp [callerDigest, hash, row, show i.val ≠ 40 by omega, show i.val ≠ 42 by omega,
      show i.val ≠ 43 by omega, show i.val ≠ 44 by omega, show i.val ≠ 45 by omega,
      show i.val ≠ 237 by omega, show i.val ≠ 238 by omega]

theorem compressed : compressProgram hash pair verify 0 true 0 auth [child] 1 row row := by
  apply (compress_program_iff hash pair verify 0 true 0 auth [child] 1 row row rfl).mpr
  refine ⟨admission, ⟨⟨digest, ?_, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩,
    Or.inr rfl, ⟨2080768, by decide, by decide⟩⟩, ?_⟩, Or.inr ⟨rfl, ?_⟩, reduced.symm⟩
  · funext i; fin_cases i <;> rfl
  · change beginSegment 0 1 (summary row) = summary row
    rw [beginSegment, ite_eq_left (show (summary row).execution = 1 from rfl)]
    simp only [summary, Summary.mk.injEq]
    trivial
  · rw [reduced]
    refine ⟨rfl, rfl, by decide, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> exact ⟨rfl, fun _ => rfl⟩
    · intro i; fin_cases i <;> rfl

theorem shrunk : shrinkProgram hash pair verify 0 true 0 auth .native child row := by
  apply (shrink_program_iff hash pair verify 0 true 0 auth .native child row rfl).mpr
  refine ⟨admission, rfl, ?_, digest, rfl⟩
  rintro k h
  obtain rfl := Option.some.inj h
  funext i; fin_cases i <;> rfl

end
end Formal.Execution.Example
