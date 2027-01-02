import Composition.Ziren.Normalize.Checked
import Lib.StateMachine

namespace Composition.Ziren.Execution
open Normalize Spec.Ziren zkm_recursion_circuit.machine Lib.StateMachine
variable {A S R W U : Type}

/-- The interpreter is fixed for every fragment. Composition uses the entire
intermediate state and concatenates the actual row lists. -/
def machine (step : S → R → S → Prop) : Machine S where
  run s t := ∃ rows, Run step s rows t
  trans := by
    rintro a b c ⟨xs, h⟩ ⟨ys, g⟩
    exact ⟨xs ++ ys, h.append g⟩

/-- Eliminate the representation boundary in a shard certificate. If the
final port is ambiguous, the decoder has to supply further state evidence. -/
theorem fragment {step : S → R → S → Prop} {start stop : S}
    {initial final : S → Prop} {rows : List R} {links : List R → Prop}
    (order : ∃ rs, rs.Perm rows ∧ links rs ∧
      ∀ s, initial s → ∃ t, Run step s rs t ∧ final t)
    (boot : initial start) (extract : ∀ t, final t → t = stop) :
    (machine step).run start stop := by
  obtain ⟨rs, _, _, replay⟩ := order
  obtain ⟨t, run, last⟩ := replay start boot
  exact ⟨rs, extract t last ▸ run⟩

/-- Bind the two application fields to a single published row. -/
theorem published_fields {p q : Row F} (same : rootWords p = rootWords q) :
    (summary p).programKey = (summary q).programKey ∧
      (summary p).committed = (summary q).committed ∧
      (summary p).exitCode = (summary q).exitCode := by
  simp only [rootWords, List.append_assoc] at same
  obtain ⟨key, tail⟩ := List.append_inj same (by simp [slice])
  obtain ⟨words, rest⟩ := List.append_inj tail (by simp [slice])
  have code := List.append_inj_left rest (by simp [slice])
  exact ⟨List.ofFn_injective key, List.ofFn_injective words, congrFun (List.ofFn_injective code) 0⟩

/-- Bind the host program image and the output encoder to *local* core
words. Neither clause mentions the final proof or the root digest. -/
structure Interpretation (valid : A → Prop) (observe : A → Input) (witness : A → Witness)
    (commitment : A → Digest F) (start stop : A → S)
    (image : Digest F) (pc : F) (boot : S) (halt : S → Prop) (output : S → Fin 32 → F) : Prop where
  initial : ∀ x, valid x → (observe x).cpu = true →
    (observe x).core 40 = (witness x).entry → (observe x).core 43 = 1 →
    start x = boot ∧ commitment x = image ∧ (witness x).entry = pc
  terminal : ∀ y, valid y → (observe y).core 41 = 0 →
    halt (stop y) ∧ output (stop y) = committed observe y

variable {valid : A → Prop} {observe : A → Input} {witness : A → Witness}
  {commitment : A → Digest F} {start stop : A → S} {Glue : A → A → Prop}
  {image : Digest F} {pc : F} {boot : S} {halt : S → Prop} {output : S → Fin 32 → F}

/-- Keep the terminal leaf and its digest together. No output function on
the last ISA state is needed to recover a history from the ordered rows. -/
theorem execution_path (step : S → R → S → Prop)
    (H : HashWords F) (C : CompressPair F) (V : VerifyChild F W)
    (n : Fin 249) (k : Digest F) (auth : Admission F)
    (ver : VerifyChild F U) (sn : Fin 249) (sa : Admission F) (kind : ShrinkKind)
    (cs : List (Child F W)) (flag : F) (r compressed : Row F) (c : Child F U) (out : Row F)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (hc : compressProgram H C V n true k auth cs flag r compressed)
    (hs : shrinkProgram H C ver sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row)
    (d : Nat) (xs : List A)
    (forest : Blocks (Tree (frontend valid observe) H C V n k d) (cs.map Child.row) xs)
    (runs : ∀ x, valid x → (machine step).run (start x) (stop x))
    (calls : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, Normalize.exit (observe x) = entry (observe y) → Glue x y → stop x = start y)
    (initial : ∀ x, valid x → (observe x).cpu = true →
      (observe x).core 40 = (witness x).entry → (observe x).core 43 = 1 →
      (summary out).programKey = H (keyWords (commitment x) (witness x).entry) →
      start x = boot ∧ commitment x = image ∧ (witness x).entry = pc) :
    Statement (frontend valid observe) H kind flag compressed out xs ∧
    (summary out).programKey = H (keyWords image pc) ∧
    (summary out).exitCode = 0 ∧
    ∃ order y, valid y ∧ (observe y).core 41 = 0 ∧
      Run step boot order (stop y) ∧ committed observe y = (summary out).committed := by
  obtain ⟨stmt, ⟨x, y, hx, hy, run, cpu, entryPc, key, lastPc⟩, pinned, _, _, zero⟩ :=
    normalized_chain_root valid observe (machine step) start stop Glue H C V n k auth ver sn sa
      kind cs flag r compressed c out count single hc hs link binding d xs forest runs calls glued seam
  have tree : Tree (frontend valid observe) H C V n k (d+1) compressed xs := by
    rw [Tree]
    exact Or.inr ⟨auth, cs, flag, r, count, hc, forest⟩
  obtain ⟨a, _, ha, _, mem, leaves, _, _, first, _⟩ :=
    chained_parts (machine step) start stop Glue tree stmt.complete runs glued seam
  have startEq := Option.some.inj (ha.symm.trans hx)
  subst a
  obtain ⟨z, hz, committedLast⟩ := pinned.2
  have eq := Option.some.inj (hz.symm.trans hy)
  subst z
  obtain ⟨pk, values, status⟩ := published_fields stmt.published
  obtain ⟨initial, code, address⟩ := initial x
    (leaves x mem) cpu entryPc first (pk.trans key)
  obtain ⟨order, steps⟩ := run
  rw [initial] at steps
  rw [code, address] at key
  exact ⟨stmt, pk.trans key, status.trans zero, order, y,
    leaves y (List.mem_of_getLast? hy), lastPc, steps, committedLast.trans values.symm⟩

theorem execution_root (step : S → R → S → Prop)
    (H : HashWords F) (C : CompressPair F) (V : VerifyChild F W)
    (n : Fin 249) (k : Digest F) (auth : Admission F)
    (ver : VerifyChild F U) (sn : Fin 249) (sa : Admission F) (kind : ShrinkKind)
    (cs : List (Child F W)) (flag : F) (r compressed : Row F) (c : Child F U) (out : Row F)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (hc : compressProgram H C V n true k auth cs flag r compressed)
    (hs : shrinkProgram H C ver sn true k sa kind c out)
    (link : stored compressed = stored c.row)
    (binding : H (reduceWords compressed) = H (reduceWords c.row) →
      reduceWords compressed = reduceWords c.row)
    (d : Nat) (xs : List A)
    (forest : Blocks (Tree (frontend valid observe) H C V n k d) (cs.map Child.row) xs)
    (runs : ∀ x, valid x → (machine step).run (start x) (stop x))
    (calls : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : xs.IsChain Glue)
    (seam : ∀ x y, Normalize.exit (observe x) = entry (observe y) → Glue x y → stop x = start y)
    (interp : Interpretation valid observe witness commitment start stop image pc boot halt output) :
    Statement (frontend valid observe) H kind flag compressed out xs ∧
    (summary out).programKey = H (keyWords image pc) ∧
    (summary out).exitCode = 0 ∧
    ∃ rows t, Run step boot rows t ∧ halt t ∧ output t = (summary out).committed := by
  obtain ⟨stmt, key, zero, order, y, validY, pcY, steps, digest⟩ :=
    execution_path step H C V n k auth ver sn sa kind cs flag r compressed c out
      count single hc hs link binding d xs forest runs calls glued seam
      (fun x ok cpu pc first _ => interp.initial x ok cpu pc first)
  obtain ⟨ends, bytes⟩ := interp.terminal y validY pcY
  exact ⟨stmt, key, zero, order, stop y, steps, ends, bytes.trans digest⟩

end Composition.Ziren.Execution
