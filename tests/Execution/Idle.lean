import Journal

/-! Join active machine fragments through arbitrary runs of idle shards.
Only the boundary interpretation changes. Internal branch delay slots and
every constraint, challenge, message and instruction remain unchanged. -/
namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall Composition.Ziren.Normalize Formal.Execution

/-- Canonical representative of a delay slot at a CPU shard boundary.
Addition takes place in the public-value field, as in Normalize. -/
def resume (s : Isa.State) : Isa.State :=
  {s with nextPc := BitVec.ofNat 32 ((s.pc.toNat : F) + 4).val}

variable {boot s t u v : Isa.State} {tape : F → List Update} {x y : Input}
  {w : Witness}

/-- Active fragments already have these endpoints, including after a branch.
No arithmetic in this lemma silently converts field addition into word addition. -/
theorem active_endpoints (edge : Frontiers boot tape x s t)
    (checked : Accepted x w) (active : x.cpu = true) :
    resume s = s ∧ resume t = t := by
  obtain ⟨a,b⟩ := (shard_boundary _ _).1.mp edge.enter
  obtain ⟨c,d⟩ := (shard_boundary _ _).2.mp edge.leave
  obtain ⟨_,left,right⟩ := checked.active active
  change (x.core 40).val = s.pc.toNat at a
  change (x.core 175).val = s.nextPc.toNat at b
  change (x.core 41).val = t.pc.toNat at c
  change (x.core 176).val = t.nextPc.toNat at d
  constructor
  · unfold resume
    rw [← a, ZMod.natCast_zmod_val, ← left, b, BitVec.ofNat_toNat]
    simp
  · unfold resume
    rw [← c, ZMod.natCast_zmod_val, ← right, d, BitVec.ofNat_toNat]
    simp

/-- The current PC and the common architectural history suffice at a
normalized cut, even if an idle shard carries an unrelated next-PC field. -/
theorem resume_joint (a : Frontiers boot tape x s t) (b : Frontiers boot tape y u v)
    (edge : Composition.Ziren.Normalize.exit x = entry y) : resume t = resume u := by
  have pc : t.pc = u.pc := by
    have eq : x.core 41 = y.core 40 := congrArg (fun z => z.pc) edge
    exact BitVec.eq_of_toNat_eq (((shard_boundary _ _).2.mp a.leave).1.symm.trans
      ((congrArg ZMod.val eq).trans ((shard_boundary _ _).1.mp b.enter).1))
  have eq := a.after
  unfold frame at eq
  rw [edge, pc] at eq
  exact (congrArg resume eq).trans (congrArg resume b.before).symm

theorem resume_boot {p : Isa.Program} {image : List (Isa.W × Isa.W)}
    (a : Frontiers (Isa.initState p.code image) tape x s t)
    (empty : tape 1 = []) (first : x.core 43 = 1)
    (pc : (x.core 40).val = p.code.toNat)
    (fits : p.code.toNat + 4 < 2130706433) : resume s = Isa.initState p.code image := by
  have eq := a.before
  unfold frame at eq
  have addr : s.pc = p.code :=
    BitVec.eq_of_toNat_eq (((shard_boundary _ _).1.mp a.enter).1.symm.trans pc)
  rw [show (entry x).shard = 1 from first, empty, addr] at eq
  rw [eq]
  have slot : BitVec.ofNat 32 ((p.code.toNat : F) + 4).val = p.code + 4 := by
    rw [show (p.code.toNat : F) + 4 = ↑(p.code.toNat + 4) by simp,
      ZMod.val_natCast_of_lt fits]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add]
    rfl
  unfold resume
  dsimp only [List.foldl_nil]
  rw [slot]
  rfl

variable {E : Type} [Field E] {q : Trace E (List F) Isa.State MachineRow}
  {step : Isa.State → MachineRow → Isa.State → Prop}

/-- Only an idle shard uses the image of the old interpretation under
`resume`. For a CPU shard the interpretation is unchanged on every row. -/
def boundaryTrace (x : Input) (q : Trace E (List F) Isa.State MachineRow) :=
  {q with rep := if x.cpu then q.rep else fun a m => ∃ b, q.rep b m ∧ resume b = a}

theorem resume_refines (edge : Frontiers boot tape x s t) (checked : Accepted x w)
    (empty : x.cpu = false → q.rows = []) (h : q.Refinement step s t) :
    (boundaryTrace x q).Refinement step (resume s) (resume t) := by
  cases act : x.cpu with
  | true =>
    obtain ⟨left,right⟩ := active_endpoints edge checked act
    simpa only [boundaryTrace, act, ite_true, left, right] using h
  | false =>
    constructor
    · simpa only [boundaryTrace, act, Bool.false_eq_true, ite_false] using
        (show ∃ b, q.rep b q.first ∧ resume b = resume s from ⟨s, h.initial, rfl⟩)
    · intro a ha
      simp only [boundaryTrace, act, Bool.false_eq_true, ite_false] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      exact congrArg resume (h.final b hb)
    · exact h.grows
    · intro r hr
      simp [boundaryTrace, empty act] at hr

#print axioms ZirenDet.Receivers.active_endpoints
#print axioms ZirenDet.Receivers.resume_joint
#print axioms ZirenDet.Receivers.resume_boot
#print axioms ZirenDet.Receivers.resume_refines
end ZirenDet.Receivers
