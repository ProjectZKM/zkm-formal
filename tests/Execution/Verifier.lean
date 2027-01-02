import Claims.Execution.Acceptance

/-! Height-five ordinary child with neutral interactions, a genuine LogUp
reduction and all-zero skip polynomial. External transcript, AIR and PCS
interfaces here are test doubles. -/
namespace Formal.Execution.Example
open Composition.Ziren Spec.Ziren Spec.Ziren.Logup
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def table : Table F := ⟨[0,0], [1,1], [], false, 0, [0]⟩
def round : Round F := ⟨[1,-1], 0⟩
def layer (n : Nat) : Layer F :=
  ⟨0, 1, List.replicate n round, List.replicate n 0, 1, 0, 0, 1, 1, 0⟩
def layers : List (Layer F) := [layer 1, layer 2, layer 3, layer 4]
def zeros : List F := List.replicate 5 0

theorem neutral : Ordinary 0 5 table 0 layers zeros [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨0,1,zeros⟩, ?_, ?_⟩
  · simp [Balanced, table, Table.amount, Table.entries, List.zipIdx]
  · have start : table.start = ⟨0,1,[0]⟩ := by
      simp [Table.start, table, multilinear, vertices, basis]
    rw [start]
    have step (n : Nat) (h : n ∈ [1,2,3,4]) :
        Equations 0 ⟨0,1,List.replicate n 0⟩ (layer n) := by
      simp at h
      rcases h with rfl|rfl|rfl|rfl <;>
        simp [Equations, layer, round, PartialSumcheck, RoundEquations, powers,
          equality, List.replicate_succ]
    have next (n : Nat) : reduced 0 (layer n) = ⟨0,1,List.replicate (n+1) 0⟩ := by
      simp [reduced, layer, interpolate, List.replicate_succ]
    unfold layers
    refine .next (step 1 (by simp)) ?_
    rw [next]
    refine .next (step 2 (by simp)) ?_
    rw [next]
    refine .next (step 3 (by simp)) ?_
    rw [next]
    refine .next (step 4 (by simp)) ?_
    rw [next]
    exact .done _
  · simp [Leaves, zeros, multilinear, vertices, basis]

def zeroProof : Zero.Proof F :=
  ⟨zeros, 0, 0, ⟨List.replicate 61 0, 0⟩, [⟨zeros, 0⟩], 0, 0, none⟩

private theorem vanishes (n d : Nat) (x : F) : powers x d (List.replicate n 0) = 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, powers, ih]

theorem residuals : Zero.Ordinary 1 5 0 zeros [] zeroProof := by
  refine ⟨rfl, rfl, by simp, ?_, by simp [zeroProof], rfl, rfl⟩
  refine ⟨rfl, by simp [zeroProof], by simp [zeroProof, zeros], ?_, ?_, rfl⟩
  · simp only [zeroProof, vanishes, Finset.sum_const_zero]
  · simp only [zeroProof, RoundEquations, zeros, vanishes, zero_add, and_self]

def verifier (row : Row F) : Check F where
  ω := 1
  rest := ⟨fun _ _ => True, fun _ => True, fun _ _ _ => True⟩
  names := fun _ => []
  extra := fun _ => ⟨[], ⟨0,0⟩, 0, List.replicate zkm_recursion_core.seedDim 0, 0,
    ⟨[],[],[],[],[],[],[],0,0⟩⟩
  proof := ⟨0, 0, row, 0, ⟨5, 0, [], [], table, 0, layers, zeros, zeroProof,
    ⟨[], [], [], [], [], ⟨[], ⟨0,0,[],[]⟩, ⟨0,0,[],[]⟩, 0⟩, ⟨0,[],[]⟩⟩⟩⟩
  words := []

theorem accepts (row : Row F) : (verifier row).accepted :=
  ⟨trivial, trivial, neutral, residuals, trivial⟩

theorem evaluated (row : Row F) : Lookups.Evaluated (verifier row).names
    (verifier row).extra (verifier row).proof := ⟨rfl, .nil⟩

end
end Formal.Execution.Example
