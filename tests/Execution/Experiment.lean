import Claims.Execution.Acceptance

/-! A finite, explicitly checked experiment for the non-vacuity regression.
It exercises the mathematical verifier with zero residuals and neutral
fractions. It is not a PCS proof or a deployment witness. -/
namespace Formal.Execution.Example
open Composition.Ziren Composition.Ziren.Soundness
noncomputable section

def unitTable : Table F := fun _ => (0, 1)

def shard : Shard F :=
  ⟨0, 0, 0, 0, 1, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ _ _ => 0,
    fun z _ => (cubeExt 2 (fun _ => 0) z, cubeExt 2 (fun _ => 1) z)⟩

def test : Test F where
  S := shard
  k := 1
  R := 1
  K := 4
  hk := by decide
  hR := by decide
  T := unitTable
  L := unitTable
  proverG := fun _ => ⟨[1, -1], 0, 0, 1, 1⟩
  opening := fun _ _ _ => 0
  proverZ := fun _ _ => []
  recon := fun _ => rfl
  deg60 := by intros; exact ⟨0, by simp, by simp [shard]⟩
  deg4 := by intros; exact ⟨0, by simp, by simp [shard]⟩
  honest := by
    intro z o a b l p hp
    simp [Zc.skipSum, hp, Zc.truth, Shard.zc, shard, Zc.P, openBatch, cubeExt]

def coins : test.Coins := (fun _ => 0, fun _ => 0)

private theorem unitCube (n : Nat) (z : Nat → F) : cubeExt n (fun _ => 1) z = 1 := by
  induction n generalizing z with
  | zero => simp [cubeExt, eqF]
  | succ n ih =>
    have eq : z = ncons (z 0) (fun i => z (i+1)) := by funext i; cases i <;> rfl
    rw [eq, cubeExt_cons, ih]
    ring

theorem passed : test.accepts coins := by
  refine ⟨fun _ => one_ne_zero, 0, 1, ncons 0 (fun _ => 0), ?_, ?_,
    .sc 0 0 0 0 0 0 (fun _ => 0), ?_, ?_⟩
  · simp [test, coins, Protocol.run, gkr, gkrStep, Soundness.next, seq,
      listPoly, unitTable, eqF, unitCube]
  · simp [test, shard, unitCube, show ∀ z, cubeExt 2 (fun _ => (0 : F)) z = 0 by simp [cubeExt]]
  · simp [test, coins, Protocol.run, zerocheck, zcStep, seq, Zc.skipSum,
      Zc.claim, listPoly, Shard.zc, shard, openBatch]
  · exact ⟨rfl, rfl⟩

theorem correct : test.correct := by
  refine ⟨root_fractions 1 1 unitTable unitTable (fun _ => one_ne_zero) ?_, fun _ _ _ => rfl⟩
  intro y
  simp [layer, tree, comb, unitTable]

def bus : Bus F (Fin 2) where
  d := 0
  slots := fun x _ => if x = 0 then 0 else 1
  distinct := by
    intro x y ne
    refine ⟨0, by decide, ?_⟩
    fin_cases x <;> fin_cases y <;> first | contradiction | decide
  sent := [0, 1]
  received := [1, 0]
  small := by intro i; fin_cases i <;> decide

def seed : bus.Coins := (1, Fin.elim0)

open Lib.LogUp
theorem balanced : bus.accepts seed := by
  simp [Bus.accepts, Bus.entries, seed, bus, signed, Passes, fingerprint, eqWeight]
  constructor
  · decide
  · ring

theorem good : coins ∉ test.bad ∧ seed ∉ bus.bad := by
  constructor
  · exact test.outside coins correct
  · apply Bus.outside
    intro μ
    fin_cases μ <;> simp [weight, Bus.entries, bus, signed]

end
end Formal.Execution.Example
