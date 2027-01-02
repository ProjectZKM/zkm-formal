import Claims.Execution.Descent
import Composition.Ziren.Execution.Root
import Lib.Chain

/-! Conditional end-to-end execution, above the named refinement interfaces. -/
namespace Formal.Execution
open Composition.Ziren Composition.Ziren.Execution Composition.Ziren.Normalize
open Spec.Ziren zkm_recursion_circuit.machine Lib.StateMachine
variable {A S R M E W U : Type} [Field E] [Fintype E] [DecidableEq E]
  [CharP E 2130706433] [DecidableEq M]

/-- One shard's trace and its actual State messages, challenged independently
of the GKR/zerocheck experiment. Both challenges are explicit. -/
structure Trace (E M S R : Type) [Field E] [DecidableEq M] where
  test : Test E
  point : test.Coins
  -- Only the finite alphabet used by this experiment needs an injective
  -- fingerprint encoding. The ISA-facing messages may have unbounded length.
  alphabet : Nat
  bus : Bus E (Fin alphabet)
  decode : Fin alphabet → M
  seed : bus.Coins
  rows : List R
  first : M
  last : M
  receive : R → M
  send : R → M
  sends : bus.sent.map decode = first :: rows.map send
  receives : bus.received.map decode = last :: rows.map receive
  clock : M → ℕ
  rep : S → M → Prop

namespace Trace
variable (q : Trace E M S R)

def outside : Prop := q.point ∉ q.test.bad ∧ q.seed ∉ q.bus.bad

def bounds : Prop := q.test.bad.card ≤ q.test.bound ∧ q.bus.bad.card ≤ q.bus.bound

/-- This interface is local to one instruction and a represented input.
The concrete instance is proved by case analysis in the staged checker. -/
structure Refinement (step : S → R → S → Prop) (start stop : S) : Prop where
  initial : q.rep start q.first
  final : ∀ t, q.rep t q.last → t = stop
  grows : ∀ r ∈ q.rows, q.clock (q.receive r) < q.clock (q.send r)
  next : ∀ r ∈ q.rows, ∀ s, q.rep s (q.receive r) →
    ∃ t, step s r t ∧ q.rep t (q.send r)

theorem verified (step : S → R → S → Prop) (start stop : S)
    (point : q.test.accepts q.point) (pass : q.test.correct → q.bus.accepts q.seed)
    (good : q.outside)
    (rows : q.test.correct → q.Refinement step start stop) :
    (machine step).run start stop ∧ q.bounds := by
  obtain ⟨shardBound, cert⟩ := q.test.guarantee
  obtain ⟨busBound, exactBus⟩ := q.bus.guarantee
  have correct := cert _ good.1 point
  have perm := (exactBus _ good.2 (pass correct)).map q.decode
  rw [q.sends, q.receives] at perm
  have impl := rows correct
  exact ⟨fragment (Lib.Chain.run q.clock q.receive q.send q.rep step q.rows q.first q.last
    perm impl.grows impl.next) impl.initial impl.final, shardBound, busBound⟩
end Trace

/-- The constraint lowering boundary. These are checks on *individual*
shards. No accepted execution, global order or public output is assumed. -/
structure Lowering (check : A → Check E) (valid : A → Prop) (trace : A → Trace E M S R)
    (step : S → R → S → Prop) (start stop : A → S) : Prop where
  evaluated : ∀ x, valid x → (check x).rest.constraints (check x).proof →
    Lookups.Evaluated (check x).names (check x).extra (check x).proof
  openings : ∀ x, valid x → (check x).accepted → (check x).native → (trace x).test.accepts (trace x).point
  fractions : ∀ x, valid x → (check x).native → (trace x).test.correct →
    (trace x).bus.accepts (trace x).seed
  instructions : ∀ x, valid x → (trace x).test.correct →
    (trace x).Refinement step (start x) (stop x)

abbrev Bytes := List (BitVec 8)

/-- The second component is an append-only history, starting empty. -/
def Record (step : S → R → S → Prop) (emit : S → R → Bytes)
    (s : S × Bytes) (r : R) (t : S × Bytes) : Prop :=
  step s.1 r t.1 ∧ t.2 = s.2 ++ emit s.1 r

/-- Independent relational reading of the stream, from the pre-state of each row. -/
inductive Written (step : S → R → S → Prop) (emit : S → R → Bytes) :
    S → List R → S → Bytes → Prop
  | nil (s : S) : Written step emit s [] s []
  | cons {s u t : S} {r : R} {rs : List R} {tail : Bytes} :
      step s r u → Written step emit u rs t tail →
      Written step emit s (r :: rs) t (emit s r ++ tail)

theorem recorded {step : S → R → S → Prop} {emit : S → R → Bytes}
    {s t : S × Bytes} {rows : List R} (run : Run (Record step emit) s rows t) :
    Run step s.1 rows t.1 ∧ ∃ bytes, Written step emit s.1 rows t.1 bytes ∧ t.2 = s.2 ++ bytes := by
  induction run with
  | nil => exact ⟨.nil _, [], .nil _, (List.append_nil _).symm⟩
  | cons h _ ih =>
    obtain ⟨rest, tail, written, eq⟩ := ih
    exact ⟨.cons h.1 rest, _, .cons h.1 written, by rw [eq, h.2, List.append_assoc]⟩

variable {valid : A → Prop} {observe : A → Input} {witness : A → Normalize.Witness}
  {commitment : A → Digest F} {start stop : A → S × Bytes} {Glue : A → A → Prop}
  {image : Digest F} {pc : F} {boot : S} {halt : S → Prop}

/-- First recover an actual finite path. The verifier only needs a
per-shard ISA refinement. Output interpretation is a separate step. -/
theorem accepted_path {start stop : A → S} (v : Check E) (check : A → Check E)
    (trace : A → Trace E M S R) (step : S → R → S → Prop)
    (H : HashWords F) (C : CompressPair F) (V : VerifyChild F W)
    (n : Fin 249) (k : Digest F) (auth : Admission F)
    (ver : VerifyChild F U) (sn : Fin 249) (sa : Admission F) (kind : ShrinkKind)
    (cs : List (Child F W)) (flag : F) (r : Row F) (c : Child F U)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (d : Nat) (groups : List (List A))
    (shrinkSound : v.accepted → v.native →
      shrinkProgram H C ver sn true k sa kind c v.proof.row)
    (compressSound : ver c (observeChild sn c) →
      compressProgram H C V n true k auth cs flag r c.row ∧
      List.Forall₂ (Descent check valid observe H C V n k d) cs groups)
    (normalize : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : groups.flatten.IsChain Glue)
    (seam : ∀ x y, Normalize.exit (observe x) = entry (observe y) → Glue x y → stop x = start y)
    (initial : ∀ x, valid x → (observe x).cpu = true →
      (observe x).core 40 = (witness x).entry → (observe x).core 43 = 1 →
      (summary v.proof.row).programKey = H (keyWords (commitment x) (witness x).entry) →
      start x = boot ∧ commitment x = image ∧ (witness x).entry = pc)
    (evaluated : v.rest.constraints v.proof → Lookups.Evaluated v.names v.extra v.proof)
    (lowering : Lowering check valid trace step start stop)
    (outside : ∀ x, valid x → (trace x).outside) (accepted : v.accepted) :
    (∀ x ∈ groups.flatten, (check x).accepted ∧ (check x).native ∧ (trace x).bounds) ∧
    v.native ∧
    Statement (frontend (Certified check valid) observe) H kind flag c.row v.proof.row groups.flatten ∧
    (summary v.proof.row).programKey = H (keyWords image pc) ∧
    (summary v.proof.row).exitCode = 0 ∧
    ∃ order y, valid y ∧ (observe y).core 41 = 0 ∧
      Run step boot order (stop y) ∧ committed observe y = (summary v.proof.row).committed := by
  have native := v.native_check evaluated accepted
  have hs := shrinkSound accepted native
  obtain ⟨hc, pairs⟩ := compressSound (hs.1.2 c List.mem_cons_self)
  have forest := checked_forest hc pairs
  have leaf := fun x (ok : Certified check valid x) =>
    (check x).native_check (lowering.evaluated x ok.1) ok.2
  have certified := fun x (ok : Certified check valid x) =>
    (trace x).verified step (start x) (stop x)
      (lowering.openings x ok.1 ok.2 (leaf x ok))
      (lowering.fractions x ok.1 (leaf x ok)) (outside x ok.1) (lowering.instructions x ok.1)
  obtain ⟨stmt, key, zero, order, y, certifiedY, lastPc, run, digest⟩ :=
    execution_path step H C V n k auth ver sn sa kind cs flag r c.row c v.proof.row count
      single hc hs rfl (fun _ => rfl) d groups.flatten forest (fun x ok => (certified x ok).1)
      (fun x ok => normalize x ok.1) glued seam (fun x ok => initial x ok.1)
  have all : ∀ x ∈ groups.flatten, Certified check valid x :=
    (walk_path (E := entry ∘ observe) (X := Normalize.exit ∘ observe) (P := Certified check valid) stmt.execution).1
  exact ⟨fun x hx => ⟨(all x hx).2, leaf x (all x hx), (certified x (all x hx)).2⟩,
    native, stmt, key, zero, order, y, certifiedY.1, lastPc, run, digest⟩

/-- Conditional execution from an accepted final child. Recursive soundness
is a premise: `shrinkSound` at Shrink, `compressSound` (with `Descent`) at each
Compress, and `normalize` at each Normalize invocation. `boot` and `image` are tied
to the first shard only by `interp`; that `image` commits to the program is not
proved here. The full premise list is in the Execution README. We derive
acceptance and native LogUp for every Core leaf using the actual ordered child
checks. Transcript, keys, PCS, constraint lowering, exceptional-set avoidance,
and machine interpretation are independent premises. No premise says that `encode`
is injective: the run writes bytes `written` with the same encoding as `published`,
so either they are the published bytes or the two collide under `encode`. -/
theorem accepted_execution (v : Check E) (check : A → Check E)
    (trace : A → Trace E M (S × Bytes) R) (step : S → R → S → Prop) (emit : S → R → Bytes)
    (H : HashWords F) (C : CompressPair F) (V : VerifyChild F W)
    (n : Fin 249) (k : Digest F) (auth : Admission F)
    (ver : VerifyChild F U) (sn : Fin 249) (sa : Admission F) (kind : ShrinkKind)
    (cs : List (Child F W)) (flag : F) (r : Row F) (c : Child F U)
    (count : auth.paths.length = cs.length) (single : sa.paths.length = 1)
    (d : Nat) (groups : List (List A))
    (shrinkSound : v.accepted → v.native →
      shrinkProgram H C ver sn true k sa kind c v.proof.row)
    (compressSound : ver c (observeChild sn c) →
      compressProgram H C V n true k auth cs flag r c.row ∧
      List.Forall₂ (Descent check valid observe H C V n k d) cs groups)
    (normalize : ∀ x, valid x → Normalized H (observe x) (witness x) (commitment x))
    (glued : groups.flatten.IsChain Glue)
    (seam : ∀ x y, Normalize.exit (observe x) = entry (observe y) → Glue x y → stop x = start y)
    (encode : Bytes → Fin 32 → F) (published : Bytes)
    (interp : Interpretation valid observe witness commitment start stop image pc (boot, [])
      (halt ∘ Prod.fst) (encode ∘ Prod.snd))
    (values : encode published = (summary v.proof.row).committed)
    (evaluated : v.rest.constraints v.proof → Lookups.Evaluated v.names v.extra v.proof)
    (lowering : Lowering check valid trace (Record step emit) start stop)
    (outside : ∀ x, valid x → (trace x).outside) (accepted : v.accepted) :
    (∀ x ∈ groups.flatten, (check x).accepted ∧ (check x).native ∧ (trace x).bounds) ∧
    v.native ∧
    Statement (frontend (Certified check valid) observe) H kind flag c.row v.proof.row groups.flatten ∧
    (summary v.proof.row).programKey = H (keyWords image pc) ∧
    (summary v.proof.row).exitCode = 0 ∧
    encode published = (summary v.proof.row).committed ∧
    ∃ rows t written, Run step boot rows t ∧ halt t ∧ Written step emit boot rows t written ∧
      encode written = encode published := by
  obtain ⟨all, native, stmt, key, zero, rows, y, validY, pcY, run, digest⟩ :=
    accepted_path v check trace (Record step emit) H C V n k auth ver sn sa kind cs flag r c
      count single d groups shrinkSound compressSound normalize glued seam
      (fun x ok cpu pc first _ => interp.initial x ok cpu pc first)
      evaluated lowering outside accepted
  obtain ⟨halted, encoded⟩ := interp.terminal y validY pcY
  obtain ⟨plain, bytes, history, endLog⟩ := recorded run
  have same : encode bytes = encode published := by
    change (stop y).2 = [] ++ bytes at endLog
    rw [← List.nil_append bytes, ← endLog]
    exact encoded.trans (digest.trans values.symm)
  exact ⟨all, native, stmt, key, zero, values, rows, (stop y).1, bytes, plain, halted, history, same⟩

end Formal.Execution
