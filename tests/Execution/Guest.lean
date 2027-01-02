import Halt

/-!
# A nonempty instance of runtime acceptance

The code loads v0 once per phase and sets a0 before each SYSCALL.
The public stream is empty. Both the test digest and the deferred words
are zero. Run this file in the staged Execution replay environment.
-/
namespace ZirenDet.GuestExample
open ZirenDet.Syscall ZirenDet.Step ZirenDet.Receivers
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 4096

/-! ## Program image and concrete ISA states -/
section Code
def addr (i : ℕ) := if i = 37 then 0 else 4194304 + 4*i
def tick (i : ℕ) := 8 + 5*i
def fn (i : ℕ) := if i < 17 then 16 else if i < 34 then 26 else 0
def index (i : ℕ) := (i%17)/2
def isCall (i : ℕ) : Bool := i%17 != 0 && i%17%2 == 0
def dst (i : ℕ) := if i%17 = 0 then 2 else 4
def imm (i : ℕ) := if i%17 = 0 then fn i else index i
def word (i : ℕ) : Isa.W :=
  if isCall i then 12 else BitVec.ofNat 32 (0x24000000 + 65536 * dst i + imm i)

def program : Isa.Program := ⟨4194304, List.ofFn (fun i : Fin 37 => word i)⟩
def v0 (i : ℕ) := if i = 0 then 0 else fn (i - 1)
def a0 (i : ℕ) :=
  if i ≥ 17 ∧ i%17 ≤ 1 then 7 else (i%17 - 2) / 2

def before (i : ℕ) : Isa.State where
  pc := BitVec.ofNat 32 (addr i)
  nextPc := BitVec.ofNat 32 (addr i + 4)
  gpr := fun r => if r = 2 then BitVec.ofNat 32 (v0 i)
                  else if r = 4 then BitVec.ofNat 32 (a0 i) else 0
  hi := 0
  lo := 0
  mem := Isa.Mem.empty
  trapped := false

def fieldsOf (s : Isa.State) :=
  (s.pc, s.nextPc, List.ofFn s.gpr, s.hi, s.lo, s.mem.bytes, s.trapped)

theorem fields_inj : Function.Injective fieldsOf := by
  rintro ⟨_,_,_,_,_,⟨_⟩,_⟩ ⟨_,_,_,_,_,⟨_⟩,_⟩ h
  simp only [fieldsOf, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,g,rfl,rfl,rfl,rfl⟩ := h
  rw [List.ofFn_injective g]

def entry := Isa.initState program.code []
theorem start : entry = before 0 := by
  apply fields_inj
  rfl

def table := (List.range 37).map fun i => encode (addr i) (Decode.expected (word i))

theorem decoded : ∃ is h, Decode.Decoded program.words is ∧ table = generated program is h := by
  obtain ⟨is, success⟩ := Decode.decoded_exists program.words
  refine ⟨is,37,success,?_⟩
  unfold generated
  rw [Decode.preprocessed_rows success]
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have ne : i ≠ 37 := by omega
  simp only [program, List.getElem?_ofFn, lt, dite_true, addr, ite_eq_right ne]
  rfl

theorem regular : ∀ w ∈ program.words, ¬ Decode.Modulo w ∧ ¬ Decode.LinkBranch w := by
  intro w h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  fin_cases i <;> decide

def loc (k : Fin 17) : ℕ := 17 * (k.val / 8) + 2 * (k.val % 8) + 2

def stepCheck (i : ℕ) : Prop :=
  program.fetch (before i).pc = some (word i) ∧
  (Isa.step program (before i)).map fieldsOf =
    (if isCall i then none else some (fieldsOf (before (i+1))))

theorem stepCheck_all (i : Fin 37) : stepCheck i := by fin_cases i <;> exact ⟨rfl,rfl⟩

theorem finish_check (k : Fin 17) :
    fieldsOf (after (before (loc k)) ((before (loc k)).reg 2)) =
    fieldsOf (before (loc k + 1)) := by fin_cases k <;> rfl

theorem last : (before 37).pc = 0 := rfl

#print axioms ZirenDet.GuestExample.stepCheck_all
#print axioms ZirenDet.GuestExample.finish_check
#print axioms ZirenDet.GuestExample.decoded
end Code

/-! ## Instruction rows and public values -/
section Rows
open ZirenDet.Bridge.Alu (encodes_limbs Encodes)
open ZirenDet.Chips.SyscallInstrs.SyscallInstrs
  (constraints constraints_0 constraints_1 constraints_2 constraints_3)

def pv (i : ℕ) : F :=
  if i = 174 then ↑(tick 37) else Formal.Execution.Example.values i

/-- Previous access to a register in this execution. The clock starts
at 8. In the first shard we supply the zero register cells at clock 0. -/
def accessed (i r : ℕ) : Bool :=
  if isCall i then r == 2 || r == 4 || r == 5 else r == 0 || r == dst i

def time (i r : ℕ) := tick i + if r = 5 then 1 else
  if r = 0 ∨ (isCall i ∧ r = 4) then 2 else 3

def prev (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if accessed i r then time i r else prev r i

def indicator (i j : ℕ) : F := if i = 36 then 0 else if a0 i = j then 1 else 0

/-- The position of a commit call on the CommitChain bus: digest words
first, then the deferred-proof words. -/
def chainIndex (i : ℕ) : ℕ := if i < 17 then a0 i else a0 i + 8

def callRow (i : ℕ) : Row :=
  let w := if i = 36 then haltRow else if i < 17 then commitRow else deferredRow
  { w with
    v1 := ↑(tick i), v2 := 0, v15 := ↑(prev 2 i), v16 := ↑(a0 i), v20 := ↑(prev 4 i)
    v21 := 0, v22 := 0, v23 := 0, v24 := 0, v25 := ↑(prev 5 i)
    v26 := ↑(addr i), v27 := ↑(addr (i+1)), v29 := ↑(addr i+4)
    v62 := indicator i 0, v63 := indicator i 1, v64 := indicator i 2, v65 := indicator i 3
    v66 := indicator i 4, v67 := indicator i 5, v68 := indicator i 6, v69 := indicator i 7
    v166 := 0, v167 := 0, v168 := 0, v169 := 0, v191 := 0, v196 := 0
    v403 := ↑(tick (i+1)), v404 := ↑(addr (i+1)+4), v422 := ↑(tick i)
    v421 := if i = 36 then 0 else ↑(chainIndex i + 1)
    v423 := if i = 36 then 16 else ↑(chainIndex i) }

def event (i : ℕ) : Call := (callRow i, before i)
def calls := List.ofFn (fun k => event (loc k))
def chip : Receivers.Shard := ⟨calls, [], [], [], [], []⟩

def old (i : ℕ) := if dst i = 2 then v0 i else a0 i

def alu (i : ℕ) : Chips.AddSubImm.AddSubImm_is_add.W :=
  ⟨↑(addr i), ↑(addr i+4), 1, 0, 1, ↑(tick i), 0, ↑(dst i), 0,
   ↑(imm i), 0, 0, 0, 0, ↑(old i), 0, 0, 0, ↑(imm i), 0, 0, 0, ↑(prev (dst i) i),
   0, 0, 0, 0, ↑(prev 0 i), ↑(tick (i+1)), ↑(addr i+8), ↑(tick i)⟩

def row (i : ℕ) : MachineRow :=
  if isCall i then .inr (callRow i) else .inl (.row_add_imm (alu i))

def rows := List.ofFn (fun i : Fin 37 => row i)

theorem turn (i : Fin 37) : isCall i = true ↔ ∃ k, loc k = i.val := by
  fin_cases i <;> decide

theorem call_reads (k : Fin 17) : Syscall.Reads pv (callRow (loc k)) := by
  unfold Syscall.Reads
  fin_cases k <;> decide

theorem call_air (k : Fin 17) : constraints (callRow (loc k)) := by
  unfold constraints constraints_0 constraints_1 constraints_2 constraints_3
  fin_cases k <;> decide

theorem alu_air (i : Fin 37) : isCall i = false →
    Chips.AddSubImm.AddSubImm_is_add.constraints (alu i) := by
  unfold Chips.AddSubImm.AddSubImm_is_add.constraints Chips.AddSubImm.AddSubImm_is_add.constraints_0
  simp only [alu, zero_add, sub_self, zero_mul, mul_zero, add_zero]
  fin_cases i <;> decide

#print axioms ZirenDet.GuestExample.call_air
#print axioms ZirenDet.GuestExample.call_reads
#print axioms ZirenDet.GuestExample.alu_air
end Rows

/-! ## The 38 State messages, including the two endpoints -/
section Bus
open Formal.Execution Formal.Execution.Example Lib.LogUp

def outgoing := List.ofFn (fun i : Fin 38 => i)
def incoming : List (Fin 38) := 37 :: List.ofFn (fun i : Fin 37 => i.castSucc)

theorem perm : outgoing.Perm incoming := by
  unfold outgoing
  rw [List.ofFn_succ_last]
  exact List.perm_append_singleton _ _

def messages : Bus F (Fin 38) where
  d := 0
  slots := fun i _ => i.val
  distinct := by
    intro i j ne
    exact ⟨0, by decide, fun h => ne (Fin.ext (natCast_inj (by omega) (by omega) h))⟩
  sent := outgoing
  received := incoming
  small := by
    intro i
    constructor
    · exact lt_of_le_of_lt (List.count_le_length) (by decide)
    · exact lt_of_le_of_lt (List.count_le_length) (by decide)

def challenge : messages.Coins := (1, Fin.elim0)

theorem cancelled : ∀ i, weight messages.entries i = 0 := by
  intro i
  apply (weight_counts 2130706433 outgoing incoming i).mpr
  rw [perm.count_eq i]

theorem bus_ok : messages.accepts challenge := by
  apply passes_of_balanced _ _ _ cancelled
  intro x _
  generalize x.2 = i
  simp [fingerprint, eqWeight, challenge, messages]
  fin_cases i <;> decide

def port (i : Fin 38) : List F := [1, ↑(tick i), ↑(addr i), ↑(addr i + 4)]
def observation : Composition.Ziren.Normalize.Input :=
  {input with core := fun i => pv i.val}

def invariant (s : Isa.State) (m : List F) : Prop := s = before ((timestamp m - 8) / 5)

def experiment : Trace F (List F) Isa.State MachineRow where
  test := test
  point := coins
  alphabet := 38
  bus := messages
  decode := port
  seed := challenge
  rows := rows
  first := initial (corePV observation)
  last := final (corePV observation)
  receive := receive
  send := send
  sends := by
    change outgoing.map port = _ :: List.map send (List.ofFn _)
    rw [outgoing, List.ofFn_succ, List.map_cons, List.map_ofFn, List.map_ofFn]
    congr 1
  receives := by
    change incoming.map port = _ :: List.map receive (List.ofFn _)
    rw [incoming, List.map_cons, List.map_ofFn, List.map_ofFn]
    congr 1
  clock := timestamp
  rep := Represents invariant

theorem safe : experiment.outside :=
  ⟨good.1, messages.outside challenge cancelled⟩

#print axioms ZirenDet.GuestExample.safe
#print axioms ZirenDet.GuestExample.bus_ok
end Bus

/-! ## Sources of register values at each timestamp -/
section History
open Lib.Memory
open ZirenDet.Bridge.Alu (Encodes encodes_limbs)

abbrev Entry := Cell F (List F) ℕ
abbrev Touch := Access F (List F) ℕ
def blank (r : ℕ) : Entry := ⟨r,[0,0,0,0],busTime 1 0⟩
def init := [blank 0, blank 2, blank 4, blank 5]

def contents (i r : ℕ) : List F :=
  [if r = 2 then ↑(v0 i) else if r = 4 then ↑(a0 i) else 0, 0, 0, 0]

def touch (i r : ℕ) : Touch :=
  ⟨r, contents i r, busTime 1 (prev r i), contents (i+1) r, busTime 1 (time i r)⟩

def touches (i : ℕ) : List Touch :=
  if isCall i then [touch i 5, touch i 4, touch i 2] else [touch i 0, touch i (dst i)]

def history := (List.range 37).flatMap touches

theorem count_accesses : history.length = 91 := by decide

/-- Every read has a source. No later candidate can displace it. -/
def Prior (x : Touch) : Prop :=
  ((x.prevTime = busTime 1 0 ∧ ∃ c ∈ init, c.addr = x.addr ∧ c.val = x.prev) ∨
    ∃ y ∈ history, y.addr = x.addr ∧ y.time = x.prevTime ∧ y.val = x.prev) ∧
  busTime 1 0 < x.time ∧ x.prevTime < x.time ∧
  (∀ y ∈ history, y.addr = x.addr → y.time < x.time →
    y.time ≤ x.prevTime ∧ (y.time = x.prevTime → y.val = x.prev))

instance (x : Touch) : Decidable (Prior x) := by unfold Prior; infer_instance

theorem checked : ∀ x ∈ history, Prior x := by decide +kernel

theorem supplied : Supplies history init := by
  intro x hx P desc
  obtain ⟨src, _, earlier, bound⟩ := checked x hx
  rcases src with ⟨first, c, hc, same, value⟩ | ⟨y, hy, same, atTime, value⟩
  · rw [← value]
    apply desc.1 _ c hc same
    intro y hy eq
    by_contra! lt
    have lo := (checked y hy).2.1
    have hi := (bound y hy eq lt).1
    omega
  · rw [← value]
    apply desc.2 y hy same (by omega)
    intro w hw eq lt
    rw [atTime]
    exact (bound w hw eq lt).1

theorem value_at {x : Touch} (hx : x ∈ history) :
    Describes history init x.addr x.time (fun v => v = x.prev) := by
  obtain ⟨src, _, earlier, bound⟩ := checked x hx
  constructor
  · intro first c hc eq
    rcases src with ⟨_, d, hd, _, value⟩ | ⟨y, hy, same, atTime, _⟩
    · rw [← value]
      simp [init] at hc hd
      rcases hc with rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl|rfl <;> rfl
    · have := first y hy same
      omega
  · intro y hy eq lt last
    obtain ⟨hi, get⟩ := bound y hy eq lt
    apply get
    rcases src with ⟨zero,_⟩ | ⟨z,hz,same,atTime,_⟩
    · have := (checked y hy).2.1
      omega
    · have := last z hz same (by omega)
      omega

#print axioms ZirenDet.GuestExample.count_accesses
#print axioms ZirenDet.GuestExample.checked
#print axioms ZirenDet.GuestExample.supplied
#print axioms ZirenDet.GuestExample.value_at
end History

/-! ## Syscall receivers and local routing -/
section Network
open ZirenDet.Bridge.Alu (encodes_limbs)

theorem table_ok : Syscall.Table table := by
  intro m mem pc rest eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  refine ⟨addr i, ?_⟩
  have h : (Decode.expected (word i)).opcode = 30 := by
    simp only [encode, List.cons_append, List.nil_append, List.cons.injEq] at eq
    exact natCast_inj (by
      have all : ∀ i : Fin 37, (Decode.expected (word i)).opcode < 2130706433 := by decide
      exact all ⟨i,List.mem_range.mp hi⟩) (by decide) eq.2.1
  have rows : ∀ i : Fin 37, (Decode.expected (word i)).opcode = 30 →
      encode (addr i) (Decode.expected (word i)) = encode (addr i) form := by
    intro j
    fin_cases j <;> decide
  exact rows ⟨i,List.mem_range.mp hi⟩ h

theorem in_table (i : ℕ) (h : i < 37) : encode (addr i) (Decode.expected (word i)) ∈ table :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩

theorem loc_lt (k : Fin 17) : loc k < 37 := by fin_cases k <;> decide

theorem accepted_call (k : Fin 17) :
    Premises table (before (loc k)) (callRow (loc k)) := by
  refine ⟨call_air k, table_ok, ?_, ?_, ?_, ?_, ?_⟩
  · have h := in_table (loc k) (loc_lt k)
    have eq : fetch (callRow (loc k)) = encode (addr (loc k)) (Decode.expected (word (loc k))) := by
      fin_cases k <;> decide
    exact eq.symm ▸ h
  · refine ⟨_, _, _, _, rfl, ?_, ?_⟩ <;> fin_cases k <;> decide
  · apply holds_of
    all_goals try apply encodes_limbs
    all_goals fin_cases k <;> decide
  · intro _
    fin_cases k <;> decide
  · fin_cases k <;> decide

def pool := gather [chip]

theorem pool_mem {c : Call} : c ∈ pool.calls ↔ ∃ k, event (loc k) = c := by
  simp only [pool, gather, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.mem_ofFn

theorem network : Network table Sample.regs [chip] := by
  have empty : Ziren.Lookup.Balanced ([] : List (List F)) [] := by intro key; simp
  constructor
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    refine ⟨?_, by simp [chip], by simp [chip], by simp [chip], by simp [chip], by simp [chip]⟩
    intro c hc
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hc
    exact accepted_call k
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact ⟨empty, empty, empty⟩
  · exact ⟨empty, empty⟩
  · decide

#print axioms ZirenDet.GuestExample.accepted_call
#print axioms ZirenDet.GuestExample.network
end Network

/-! ## Memory and fetch inputs of each instruction -/
section Inputs
open Lib.Memory
open ZirenDet.Bridge.Alu (Encodes encodes_limbs)

theorem src {i r : ℕ} (mem : touch i r ∈ history) (small : r < 34)
    (enc : Encodes (contents i r) (register (before i) r)) :
    Origin history init busTime (1 :: (prev r i : F) :: (r : F) :: contents i r)
      (fun a v => ∀ n : ℕ, n < 34 → a = (n : F) → Encodes v (register (before i) n)) := by
  refine ⟨_, mem, 1, ↑(prev r i), rfl, rfl, ?_⟩
  obtain ⟨first, rest⟩ := value_at mem
  have act : ∀ v, v = (touch i r).prev → ∀ n : ℕ, n < 34 →
      (touch i r).addr = (n : F) → Encodes v (register (before i) n) := by
    intro v eq n hn addr
    have same : r = n := natCast_inj (by omega) (by omega) addr
    subst n v
    exact enc
  exact ⟨fun h c hc e => act _ (first h c hc e),
    fun y hy e lt top => act _ (rest y hy e lt top)⟩

theorem tuple_regs (i : Fin 37) (cpu : isCall i = false) :
    ∀ m ∈ AddSubImm_is_add_memory_sends (alu i), m.1 = 1 →
      Origin history init busTime m.2 (fun a v =>
        ∀ n : ℕ, n < 34 → a = (n : F) → Encodes v (register (before i) n)) := by
  intro m hm _
  simp only [AddSubImm_is_add_memory_sends, List.mem_cons, List.not_mem_nil, or_false] at hm
  have inside (r : ℕ) (hr : r = 0 ∨ r = dst i) : touch i r ∈ history := by
    apply List.mem_flatMap.mpr
    exact ⟨i, List.mem_range.mpr i.isLt, by rcases hr with rfl|rfl <;> simp [touches, cpu]⟩
  have enc (r : ℕ) (hr : r = 0 ∨ r = dst i) :
      Encodes (contents i r) (register (before i) r) := by
    rcases hr with rfl|rfl <;> unfold contents <;> apply encodes_limbs
    all_goals fin_cases i <;> decide
  rcases hm with rfl|rfl
  · exact src (inside 0 (.inl rfl)) (by decide) (enc 0 (.inl rfl))
  · have p := src (inside (dst i) (.inr rfl)) (by unfold dst; split <;> decide) (enc _ (.inr rfl))
    have same : contents i (dst i) = [(old i : F),0,0,0] := by fin_cases i <;> decide
    rw [same] at p
    exact p

theorem instruction (i : Fin 37) (cpu : isCall i = false) :
    RowInputs table history init (before i) (.row_add_imm (alu i)) := by
  apply RowInputs.row_add_imm _ (alu_air i cpu) _ (tuple_regs i cpu)
  have eq : ∀ j : Fin 37, isCall j = false →
      AddSubImm_is_add_fetch (alu j) = encode (addr j) (Decode.expected (word j)) := by
    intro j
    fin_cases j <;> decide
  rw [eq i cpu]
  exact in_table _ i.isLt

theorem inputs (i : Fin 37) : Inputs program table history init pool (before i) (row i) := by
  unfold row
  cases act : isCall i with
  | true =>
    obtain ⟨k,idx⟩ := (turn i).mp act
    have fetch := (stepCheck_all i).1
    rw [word, ite_eq_left act] at fetch
    refine ⟨rfl, pool_mem.mpr ⟨k, ?_⟩, 12, fetch, by decide⟩
    rw [idx]
    rfl
  | false =>
    refine ⟨⟨decoded, regular, by decide, ?_, ?_, rfl⟩, instruction i act⟩
    all_goals fin_cases i <;> decide

#print axioms ZirenDet.GuestExample.inputs
end Inputs

/-! ## The unique call sequence of a terminating execution -/
section Path
abbrev legal := Legal program Sample.env pool Sample.regs

theorem pc_val (i : ℕ) (h : i < 37) :
    (before i).pc.toNat = 4194304 + 4*i := by
  simp only [before, addr, ite_eq_right (show i ≠ 37 by omega), BitVec.toNat_ofNat]
  omega

theorem cpu_next {s : Isa.State} {r : InstructionRow} {i : ℕ} (le : i ≤ 37)
    (h : legal (before i) (.inl r) s) :
    i < 37 ∧ isCall i = false ∧ s = before (i+1) := by
  have step := h.2.2.1
  have done : i ≠ 37 := by
    intro eq
    subst i
    have nope : none = some s := step
    cases nope
  have lt : i < 37 := by omega
  have fact := (stepCheck_all ⟨i,lt⟩).2
  change (Isa.step program (before i)).map fieldsOf =
    if isCall i then none else some (fieldsOf (before (i+1))) at fact
  rw [step, Option.map_some] at fact
  split at fact
  · contradiction
  · exact ⟨lt, by simp_all, fields_inj (Option.some.inj fact)⟩

theorem call_next {s : Isa.State} {r : Row} {i : ℕ} (le : i ≤ 37)
    (h : legal (before i) (.inr r) s) :
    i < 37 ∧ isCall i = true ∧ r = callRow i ∧ s = before (i+1) := by
  have done : i ≠ 37 := by
    intro eq
    subst i
    obtain ⟨w, fetched,_⟩ := h.1.2.2
    have nope : none = some w := fetched
    cases nope
  have lt : i < 37 := by omega
  obtain ⟨k,member⟩ := pool_mem.mp h.1.2.1
  have pc : (before (loc k)).pc.toNat = (before i).pc.toNat :=
    congrArg (fun c => c.2.pc.toNat) member
  rw [pc_val _ (loc_lt k), pc_val _ lt] at pc
  have at_k : i = loc k := by omega
  subst i
  have head : callRow (loc k) = r := congrArg Prod.fst member
  have flag : isCall (loc k) = true := (turn ⟨_,lt⟩).mpr ⟨k,rfl⟩
  refine ⟨lt,flag,head.symm,?_⟩
  have plain : ¬ Linux ((before (loc k)).reg 2) ∧
      tableByte ((before (loc k)).reg 2) ≠ 1 ∧ ident ((before (loc k)).reg 2) ≠ 3 ∧
      ident ((before (loc k)).reg 2) ≠ 240 := by fin_cases k <;> decide
  obtain ⟨_, a, ⟨route, _⟩, _, rfl⟩ := h
  cases a with
  | linux => exact absurd route.1 plain.1
  | table => exact absurd route.2.1 plain.2.1
  | localCall result =>
    have eq : result = (before (loc k)).reg 2 :=
      route.2.2.2 plain.2.2.1 plain.2.2.2 plain.1
    subst result
    exact fields_inj (finish_check k)

def later (i : ℕ) : List Call :=
  ((List.range 37).drop i).flatMap fun j => if isCall j then [event j] else []

theorem later_step (i : ℕ) (lt : i < 37) :
    later i = (if isCall i then [event i] else []) ++ later (i+1) := by
  unfold later
  rw [List.drop_eq_getElem_cons (l := List.range 37) (i := i) (by simpa using lt),
      List.getElem_range, List.flatMap_cons]

/-- This is a universal property of the example program. It does not
assume that the instruction path supplied by acceptance follows a fixture. -/
theorem determined {s t : Isa.State} {rs : List MachineRow} {cs : List Call}
    (log : Events legal s rs t cs) (endPC : t.pc = 0) :
    ∀ i ≤ 37, s = before i → cs = later i ∧ t = before 37 ∧ rs.length + i = 37 := by
  induction log with
  | done =>
    rintro i le rfl
    by_cases eq : i = 37
    · subst i; exact ⟨rfl,rfl,rfl⟩
    · have pc := pc_val i (by omega)
      rw [endPC] at pc
      change 0 = _ at pc
      omega
  | cpu h _ ih =>
    rintro i le eq
    rw [eq] at h
    obtain ⟨lt, flag, next⟩ := cpu_next le h
    rw [later_step i lt, flag]
    obtain ⟨rest, done, size⟩ := ih endPC (i+1) lt next
    exact ⟨rest, done, by rw [List.length_cons]; omega⟩
  | syscall h _ ih =>
    rintro i le eq
    subst_vars
    obtain ⟨lt, flag, rfl, next⟩ := call_next le h
    obtain ⟨rest, done, size⟩ := ih endPC (i+1) lt next
    rw [later_step i lt, flag, rest]
    exact ⟨rfl, done, by rw [List.length_cons]; omega⟩

#print axioms ZirenDet.GuestExample.determined
end Path

/-! ## Architectural effects, shard boundaries and Normalize -/
section Shard
open Composition.Ziren.Normalize Formal.Execution.Example

/-- The architectural register written by each instruction, in program
order. A local syscall returns its code in v0. -/
def change (i : ℕ) : Update :=
  let r : Fin 32 := if isCall i ∨ dst i = 2 then 2 else 4
  .reg r ((before (i+1)).reg r)

/-- Each recorded effect reproduces the next architectural state away
from the two PC fields, which are checked by the step relation. -/
theorem change_ok (i : Fin 37) :
    frame (before i) [change i] (before (i.val + 1)) := by
  unfold frame
  apply fields_inj
  fin_cases i <;> rfl

def tape (cut : F) : List Update :=
  if cut = 1 then [] else (List.range 37).map change

theorem front : Frontiers entry tape observation (before 0) (before 37) := by
  refine ⟨(shard_boundary _ _).1.mpr ⟨rfl,rfl⟩, (shard_boundary _ _).2.mpr ⟨rfl,rfl⟩, ?_, ?_⟩
  all_goals unfold frame; apply fields_inj; rfl

theorem starts (i : Fin 37) : (timestamp (receive (row i)) - 8) / 5 = i.val := by
  fin_cases i <;> decide
theorem ends (i : Fin 37) : (timestamp (send (row i)) - 8) / 5 = i.val+1 := by
  fin_cases i <;> decide

def hardware : Plain program Sample.env [chip] table Sample.regs observation
    experiment (before 0) (before 37) := by
  refine {
    inv := invariant
    xs := history
    init := init
    history := supplied
    effects := by intros; trivial
    representation := rfl
    reads := rfl
    writes := rfl
    first := rfl
    last := rfl
    time := rfl
    grows := ?_
    boot := rfl
    extract := fun _ h => h.2
    inputs := ?_
    preserve := ?_ }
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    fin_cases i <;> decide
  · intro r hr s h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have eq := h.2
    rw [invariant, starts] at eq
    subst s
    exact inputs i
  · intro r hr s t h step
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have eq := h.2
    rw [invariant, starts] at eq
    subst s
    rw [invariant, ends]
    unfold row at step
    split at step
    · exact (call_next (Nat.le_of_lt i.isLt) step).2.2.2
    · exact (cpu_next (Nat.le_of_lt i.isLt) step).2.2

theorem norm : Normalized hash observation wit 0 := by
  refine ⟨(assertions_iff _ _).mpr ?_, rfl⟩
  refine ⟨.inr rfl, iff_of_true rfl rfl, fun _ => ⟨rfl, ?_⟩,
    by simp [wit], by simp [observation, input], fun _ => ⟨by decide, by decide, by decide⟩,
    rfl, by simp [wit], by simp [wit], ⟨1, by decide, by decide⟩⟩
  intro i
  fin_cases i <;> exact ⟨rfl, rfl⟩

theorem projection : Projects observation Formal.Execution.Example.row := by
  have same : projected observation = projected input := by
    simp only [projected, Spec.Ziren.Summary.mk.injEq]
    repeat' first | rfl | exact True.intro | apply And.intro | (funext i; fin_cases i <;> rfl)
  unfold Projects
  rw [same]
  exact projects

#print axioms ZirenDet.GuestExample.change_ok
#print axioms ZirenDet.GuestExample.front
#print axioms ZirenDet.GuestExample.norm
#print axioms ZirenDet.GuestExample.projection
end Shard

/-! ## Instantiation and negative controls -/
section Acceptance
open Composition.Ziren.Normalize Formal.Execution Formal.Execution.Example

/-- A test double distinguishing the empty public stream. -/
def emptyHash : HashBytes := fun bs _ => if bs = [] then 0 else 1

def suffix : Suffix emptyHash calls where
  prior := []
  words := fun j => event (loc ⟨j.val, by omega⟩)
  deferred := fun j => event (loc ⟨8+j.val, by omega⟩)
  halt := event 36
  order := rfl
  commit := by intro j; fin_cases j <;> decide
  defer := by intro j; fin_cases j <;> decide
  finish := rfl

theorem reads : suffix.ReadsFinal observation := by
  constructor
  · intro j
    exact call_reads ⟨j.val, by omega⟩
  · exact call_reads 16

theorem identified {rs actual} (log : Events legal entry rs (resume (before 37)) actual) :
    actual = calls :=
  (determined log rfl 0 (by decide) start).1

/-- Swapping the first two calls or omitting one is impossible even
with a different candidate row order. A changed public word fails routing. -/
theorem reject_changes :
    (∀ rs, ¬ Events legal entry rs (resume (before 37)) (event 4 :: event 2 :: calls.drop 2)) ∧
    (∀ rs, ¬ Events legal entry rs (resume (before 37)) (calls.drop 1)) ∧
    ¬ Syscall.Reads (fun i => if i = 0 then 1 else pv i) (callRow 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rs h
    have v := congrArg (fun xs : List Call => xs.head?.map (fun c => c.2.pc)) (identified h)
    exact absurd v (by decide)
  · intro rs h
    have v := congrArg List.length (identified h)
    exact absurd v (by decide)
  · intro h
    exact one_ne_zero h.1

theorem binding (a : Bytes) (eq : fields emptyHash a = fields emptyHash []) : a = [] := by
  by_contra different
  have h := congrFun eq 0
  have nat := congrArg ZMod.val h
  simp only [fields, Bridge.Alu.cast_val, emptyHash, ite_eq_right different, ite_true] at nat
  exact absurd nat (by decide)

/-- One instance of the *runtime* theorem, including the argument of HALT.
The 37 instruction witnesses also fix all 17 actual syscall pre-states. -/
theorem acceptance :
    experiment.rows.length = 37 ∧
    (verifier Example.row).accepted ∧ (verifier Example.row).native ∧
    (zkm_recursion_circuit.machine.summary Example.row).exitCode = 0 ∧
    fields emptyHash [] = (zkm_recursion_circuit.machine.summary Example.row).committed ∧
    ∃ (order : List MachineRow) (last : Call), Lib.StateMachine.Run legal entry order (before 37) ∧
      Events legal entry order (before 37) calls ∧
      order.length = 37 ∧ calls.length = 17 ∧ order.getLast? = some (.inr last.1) ∧
      calls.getLast? = some last ∧ last.2.reg 2 = 0 ∧ last.2.reg 4 = 0 ∧
      Written legal publicWrite entry order (before 37) [] := by
  have full := accepted_runtime
    (valid := fun _ : Unit => True) (observe := fun _ => observation)
    (witness := fun _ => wit) (commitment := fun _ => 0)
    (start := fun _ => before 0) (stop := fun _ => before 37)
    program [] (fun _ _ => 0) Sample.env [chip] Sample.regs table (verifier Example.row)
    (fun _ => verifier Example.row) (fun _ => experiment)
    Example.hash pair verify 0 0 auth verify 0 auth .native
    [child] 1 Example.row child rfl rfl 0 [[()]]
    (fun _ _ => shrunk)
    (fun _ => ⟨compressed, .cons (fun _ => ⟨(), rfl, ⟨trivial, accepts Example.row⟩, projection⟩) .nil⟩)
    (fun _ _ => norm) tape rfl (fun _ => front)
    (fun _ _ _ inactive => absurd inactive (by decide)) rfl (by decide)
    (by funext i; fin_cases i <;> rfl)
    network emptyHash []
    (by
      intro _ _ _ _ actual log
      obtain rfl : actual = calls := identified log
      exact ⟨suffix, reads⟩)
    (by funext i; fin_cases i <;> rfl)
    (fun _ => evaluated Example.row) (fun _ _ _ => evaluated Example.row)
    (fun _ _ _ _ => passed) (fun _ _ _ _ => bus_ok)
    (fun _ _ _ => hardware) (fun _ _ => safe) (accepts Example.row)
  rcases full with ⟨_, _, _, ne⟩ | ⟨leaves, native, _, _, zero, digest, order, t, actual, last, w,
    run, done, log, endRow, endCall, id, arg, writes, same⟩
  · exact (ne rfl).elim
  obtain rfl := binding w same
  have leaf := leaves () (by simp)
  obtain ⟨eq, finalState, count⟩ : actual = calls ∧ t = before 37 ∧ order.length + 0 = 37 :=
    determined log done 0 (by decide) start
  subst actual
  subst t
  exact ⟨rfl, leaf.1, leaf.2.1, zero, digest, order, last, run, log,
    count, rfl, endRow, endCall, id, arg, writes⟩

#print axioms ZirenDet.GuestExample.identified
#print axioms ZirenDet.GuestExample.reads
#print axioms ZirenDet.GuestExample.reject_changes
#print axioms ZirenDet.GuestExample.binding
#print axioms ZirenDet.GuestExample.acceptance
end Acceptance

end
end ZirenDet.GuestExample
