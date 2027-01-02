import Claims.Execution.Challenges
import Composition.Ziren.Execution.Root

namespace Formal.Execution
open Composition.Ziren Composition.Ziren.Normalize Spec.Ziren zkm_recursion_circuit.machine

variable {A E W : Type} [Field E] (check : A → Check E) (valid : A → Prop)
  (observe : A → Input) (H : HashWords F) (C : CompressPair F)
  (V : VerifyChild F W) (n : Fin 249) (k : Digest F)

/-- The core verifier belongs to this leaf, independently of the outer proof. -/
def Certified (x : A) := valid x ∧ (check x).accepted

/-- One local soundness obligation per Normalize or Compress invocation.
A node may be opened only with the verifier result for that exact child,
including its key, transcript and proof. Siblings are paired in list order. -/
def Descent : Nat → Child F W → List A → Prop
  | 0 => fun c xs => V c (observeChild n c) →
      Leaf (frontend (Certified check valid) observe) c.row xs
  | d + 1 => fun c xs => V c (observeChild n c) →
      Leaf (frontend (Certified check valid) observe) c.row xs ∨
        ∃ (auth : Admission F) (cs : List (Child F W)) (flag : F) (r : Row F)
          (groups : List (List A)), auth.paths.length = cs.length ∧
          compressProgram H C V n true k auth cs flag r c.row ∧
          List.Forall₂ (Descent d) cs groups ∧ xs = groups.flatten

variable {check valid observe H C V n k}

private theorem branches {P : Child F W → List A → Prop} {Q : Row F → List A → Prop}
    {cs : List (Child F W)} {groups : List (List A)} {test : Child F W → Prop}
    (matched : List.Forall₂ P cs groups) (verified : ∀ c ∈ cs, test c)
    (lift : ∀ c xs, P c xs → test c → Q c.row xs) :
    Blocks Q (cs.map Child.row) groups.flatten := by
  induction matched with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (lift _ _ h (verified _ List.mem_cons_self))
      (ih fun c hc => verified c (List.mem_cons_of_mem _ hc))

theorem descend (d : Nat) (c : Child F W) (xs : List A)
    (sound : Descent check valid observe H C V n k d c xs)
    (accepted : V c (observeChild n c)) :
    Tree (frontend (Certified check valid) observe) H C V n k d c.row xs := by
  induction d generalizing c xs with
  | zero => exact sound accepted
  | succ d ih =>
    rw [Composition.Ziren.Tree]
    rcases sound accepted with leaf | ⟨a, cs, flag, r, groups, count, ok, pairs, rfl⟩
    · exact Or.inl leaf
    · exact Or.inr ⟨a, cs, flag, r, count, ok, branches pairs ok.1.2 ih⟩

/-- Eliminate the verification results in each Compress invocation down to
the Core checks. The outermost Compress output is exactly Shrink's child. -/
theorem checked_forest {auth : Admission F} {cs : List (Child F W)} {flag : F}
    {r out : Row F} {groups : List (List A)} {d : Nat}
    (compress : compressProgram H C V n true k auth cs flag r out)
    (pairs : List.Forall₂ (Descent check valid observe H C V n k d) cs groups) :
    Blocks (Tree (frontend (Certified check valid) observe) H C V n k d)
      (cs.map Child.row) groups.flatten :=
  branches pairs compress.1.2 (descend d)

end Formal.Execution
