import Claims.ShardLevel
import Claims.Balance
import Claims.Conformance

/-! Explicit exceptional sets for one fixed instance of each challenge experiment. -/
namespace Formal.Execution
open Composition.Ziren.Soundness Lib.LogUp Finset
open scoped Classical
variable {E M : Type} [Field E] [Fintype E] [DecidableEq E] [DecidableEq M]

structure Test (E : Type) [Field E] where
  S : Shard E
  k : ℕ
  R : ℕ
  K : ℕ
  hk : 0 < k
  hR : 0 < R
  T : Table E
  L : Table E
  proverG : List E → Msg E
  opening : (Fin K → E) → Fin S.n → Fin S.w → E
  proverZ : (Fin K → E) → List E → List E
  recon : ∀ z, S.recon z (S.Vz z) = (cubeExt (k + R) (fun y => (L y).1) z,
      cubeExt (k + R) (fun y => (L y).2) z)
  deg60 : ∀ z a b l (y : Fin S.M → Bool), ∃ p : Polynomial E, p.natDegree ≤ 60 ∧
      ∀ X, S.Ψ z a b l X (emb y) = p.eval X
  deg4 : ∀ z a b l r0 j, j < S.M → ∀ w, ∃ p : Polynomial E, p.natDegree ≤ 4 ∧
      ∀ t, S.Ψ z a b l r0 (Function.update w j t) = p.eval t
  honest : ∀ z o a b l (p : Polynomial E),
      (∀ X, p.eval X = ∑ y : Fin S.M → Bool, S.Ψ z a b l X (emb y)) →
      (S.zc k R z o).skipSum p = (S.zc k R z o).truth a b l

namespace Test
variable (q : Test E)
abbrev Coins := (Fin q.K → E) × (Fin (q.S.M + 4) → E)
def accepts (p : q.Coins) : Prop :=
  ShardAccept q.S q.k q.R q.K q.T q.L q.proverG q.opening q.proverZ p.1 p.2
def correct : Prop :=
  RootFractions q.k q.R q.T q.L ∧
    ∀ i c (x : Fin (q.k + q.R) → Bool), q.S.Ctab i c (ext x) = 0
noncomputable def bad : Finset q.Coins := {p | q.accepts p ∧ ¬ q.correct}
def bound : ℕ :=
  (3 * q.K + (q.k + q.R)) * Fintype.card E ^ (q.K - 1) * Fintype.card E ^ (q.S.M + 4) +
    Fintype.card E ^ q.K * (q.S.bound * Fintype.card E ^ (q.S.M + 3))

theorem guarantee : q.bad.card ≤ q.bound ∧ ∀ p ∉ q.bad, q.accepts p → q.correct := by
  constructor
  · apply le_trans _ (Formal.shard_sound q.S q.k q.R q.K q.hk q.hR q.T q.L q.proverG q.opening q.proverZ
    q.recon q.deg60 q.deg4 q.honest)
    exact card_le_card fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  intro p good passed
  by_contra wrong
  exact good (mem_filter.mpr ⟨mem_univ _, passed, wrong⟩)
theorem outside (p : q.Coins) (h : q.correct) : p ∉ q.bad :=
  fun member => (mem_filter.mp member).2.2 h

end Test

structure Bus (E M : Type) [Field E] [DecidableEq M] where
  d : ℕ
  slots : M → ℕ → E
  distinct : ∀ x y, x ≠ y → ∃ i < 2 ^ d, slots x i ≠ slots y i
  sent : List M
  received : List M
  small : ∀ x, sent.count x < 2130706433 ∧ received.count x < 2130706433

namespace Bus
variable (b : Bus E M)
abbrev Coins := E × (Fin b.d → E)
def entries := signed (F := E) b.sent b.received
noncomputable def accepts (p : b.Coins) : Prop :=
  Passes b.entries fun μ => p.1 + fingerprint (List.ofFn p.2) (b.slots μ)
noncomputable def bad : Finset b.Coins :=
  {p | b.accepts p ∧ ∃ μ, weight b.entries μ ≠ 0}
def bound : ℕ := (b.entries.length - 1) * ((b.d + 1) * Fintype.card E ^ b.d)

theorem guarantee [CharP E 2130706433] :
    b.bad.card ≤ b.bound ∧ ∀ p ∉ b.bad, b.accepts p → b.sent.Perm b.received := by
  constructor
  · by_cases wrong : ∃ μ, weight b.entries μ ≠ 0
    · apply le_trans _ (Formal.balance_sound b.d b.entries b.slots b.distinct wrong)
      exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
    · simp [bad, wrong]
  · intro p good pass
    apply Formal.balance_exact (F := E) 2130706433 _ _ b.small
    intro μ
    by_contra wrong
    exact good (mem_filter.mpr ⟨mem_univ _, pass, μ, wrong⟩)
theorem outside (p : b.Coins) (h : ∀ μ, weight b.entries μ = 0) : p ∉ b.bad := by
  intro member
  obtain ⟨μ, wrong⟩ := (mem_filter.mp member).2.2
  exact wrong (h μ)

end Bus

open Spec.Ziren Spec.Ziren.Shard Spec.Ziren.Jagged Spec.Ziren.Machine zkm_recursion_core
open Composition.Ziren Composition.Ziren.Constraints Proofs.Ziren.ZkmRecursionCircuit.Tape
open zkm_recursion_circuit.shard zkm_pcs.shard_level

structure Check (E : Type) [Field E] where
  ω : E
  rest : Interfaces KoalaBear.Field E (Opening E)
  names : OrdinaryChild E → List ChipName
  extra : OrdinaryChild E → Tape.Extra E
  proof : OrdinaryChild E
  words : List KoalaBear.Field

namespace Check
variable (v : Check E)
def accepted : Prop := Accepted v.ω v.rest v.proof v.words
def native : Prop :=
  Logup.Ordinary v.proof.proof.interactionBits v.proof.proof.height v.proof.proof.output
    v.proof.proof.globalSum v.proof.proof.layers v.proof.proof.row
    ((Lookups.nativeLeaves (v.names v.proof) (v.extra v.proof) v.proof).flatMap Opened.lookups)

omit [Fintype E] [DecidableEq E] in
theorem native_check (evaluated : v.rest.constraints v.proof →
    Lookups.Evaluated v.names v.extra v.proof) (h : v.accepted) : v.native :=
  Formal.native_logup v.ω v.rest v.names v.extra v.proof v.words evaluated h
end Check
end Formal.Execution
