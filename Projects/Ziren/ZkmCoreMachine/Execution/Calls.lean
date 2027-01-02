import Projects.Ziren.ZkmCoreMachine.Receivers.Compose

namespace ZirenDet.Receivers
open ZirenDet ZirenDet.Syscall
open ZirenDet.Step (At Represents Ready RowInputs InstructionRow InstructionStep row_successor)
open Lib.Memory

open ZirenDet.Bridge.Alu (Encodes)

/-- Use the same history as the instruction rows for all active Linux inputs. -/
theorem receiver_sound {xs : List (Access F (List F) ℕ)} {init : List (Cell F (List F) ℕ)}
    (history : Supplies xs init) (s : Shard) (T : List (List F)) (regs : LinuxRow → ℕ → Isa.W)
    (calls : ∀ c ∈ s.calls, Premises T c.2 c.1)
    (core : ∀ q ∈ s.core, Chips.SyscallCore.SyscallCore.constraints q)
    (tables : ∀ p ∈ s.tables, Chips.SyscallPrecompile.SyscallPrecompile.constraints p)
    (linux : ∀ l ∈ s.linux, Chips.SysLinux.SysLinux.constraints l)
    (reads : ∀ l ∈ s.linux, ∀ m ∈ active (linuxSends l), Origin xs init Step.busTime m.2
      (fun a v => ∀ n ∈ [6, 7, 34, 35], a = ((n : ℕ) : F) → Encodes v (regs l n)))
    (words : ∀ m ∈ s.words, m.length = 8 ∧ m.getD 7 0 = 0)
    (chips : ∀ m ∈ s.chips, m.length = 5 ∧ (m.getD 2 0).val % 65536 < 256) :
    s.Sound T regs :=
  ⟨calls, core, tables, fun l hl => ⟨linux l hl, linux_reads history (reads l hl)⟩, words, chips⟩

#print axioms ZirenDet.Receivers.receiver_sound

/-- Evidence checked independently of how a receiver changes memory. -/
structure Network (T : List (List F)) (regs : LinuxRow → ℕ → Isa.W)
    (shards : List Shard) : Prop where
  sound : ∀ s ∈ shards, s.Sound T regs
  locals : ∀ s ∈ shards, s.Local
  between : Global shards
  distinct : ((gather shards).calls.map moment).Nodup

inductive Answer where
  | linux (l : LinuxRow) (out : Outcome)
  | table (result : Isa.W)
  | localCall (result : Isa.W)

def Answer.value : Answer → Isa.W
  | .linux _ out => out.v0
  | .table r | .localCall r => r

def Routed (u : Shard) (regs : LinuxRow → ℕ → Isa.W) (c : Call) : Answer → Prop
  | .linux l e =>
    Linux (c.2.reg 2) ∧ l ∈ u.linux ∧
    call (ident (c.2.reg 2)) (c.2.reg 4) (c.2.reg 5) (regs l) = some e ∧
    linuxCall l = (1, asked c) ∧
    Accesses (moment c) (regs l) e.accesses (linuxSends l) (linuxReceives l) ∧
    List.count (moment c) (u.linux.map fun row => (linuxCall row).2.take 2) = 1 ∧
    ∀ l' ∈ u.linux, (linuxCall l').2.take 2 = moment c → l' = l
  | .table r =>
    ¬ Linux (c.2.reg 2) ∧ tableByte (c.2.reg 2) = 1 ∧ Returns (c.2.reg 2) r ∧
    List.count (asked c) (u.words.map join ++ u.chips) = 1 ∧
    (∀ m ∈ u.words.map join ++ u.chips, m.take 2 = moment c → m = asked c) ∧
    ∀ l ∈ u.linux, (linuxCall l).2.take 2 ≠ moment c
  | .localCall r =>
    ¬ Linux (c.2.reg 2) ∧ tableByte (c.2.reg 2) ≠ 1 ∧ Returns (c.2.reg 2) r

def Responds (u : Shard) (regs : LinuxRow → ℕ → Isa.W) (c : Call) (a : Answer) : Prop :=
  Routed u regs c a ∧ Performs c.2 (after c.2 a.value)
    (stateSend c.1) (memorySends c.1) (memoryReceives c.1)

variable {T : List (List F)} {regs : LinuxRow → ℕ → Isa.W} {shards : List Shard}

theorem response (net : Network T regs shards) {c : Call}
    (member : c ∈ (gather shards).calls) : ∃ a, Responds (gather shards) regs c a := by
  by_cases linux : Linux (c.2.reg 2)
  · obtain ⟨l, hl, e, ok, perf, req, acc, count, unique⟩ :=
      linux_call net.sound net.locals net.between net.distinct member linux
    exact ⟨.linux l e, ⟨linux, hl, ok, req, acc, count, unique⟩, perf⟩
  obtain ⟨r, perf, ret, _⟩ := syscall_row ((gather_sound net.sound).calls c member)
  by_cases table : tableByte (c.2.reg 2) = 1
  · exact ⟨.table r, ⟨linux, table, ret,
      table_call net.sound net.locals net.between net.distinct member table linux⟩, perf⟩
  exact ⟨.localCall r, ⟨linux, table, ret⟩, perf⟩

/-- The receiver supplies memory, including precompile writes. Linux also
updates register 7. The two auxiliary registers live in the bus history. -/
def finish (memory : Call → Answer → Isa.Mem) (c : Call) (a : Answer) : Isa.State :=
  let base := { after c.2 a.value with mem := memory c a }
  match a with
  | .linux _ e => base.setReg 7 e.a3
  | _ => base

theorem finish_at {u : Shard} {c : Call} {a : Answer}
    (h : Responds u regs c a) (memory : Call → Answer → Isa.Mem) :
    At (finish memory c a) (stateSend c.1) := by
  obtain ⟨sh, clk, pc, next, eq, atPc, atNext⟩ := h.2.1
  cases a <;> exact ⟨sh, clk, pc, next, eq, atPc, atNext⟩

abbrev MachineRow := Sum InstructionRow Row
def receive : MachineRow → List F := Sum.elim InstructionRow.receive stateReceive
def send : MachineRow → List F := Sum.elim InstructionRow.send stateSend

structure Environment where
  memory : Call → Answer → Isa.Mem
  permits : Call → Answer → Prop

def Enabled (p : Isa.Program) (u : Shard) (s : Isa.State) (w : Row) : Prop :=
  s.trapped = false ∧ (w, s) ∈ u.calls ∧
    ∃ word, p.fetch s.pc = some word ∧ Decode.Syscall word

def Legal (p : Isa.Program) (env : Environment) (u : Shard) (reg : LinuxRow → ℕ → Isa.W)
    (s : Isa.State) : MachineRow → Isa.State → Prop
  | .inl r, t => InstructionStep p s r t
  | .inr w, t => Enabled p u s w ∧ ∃ a, Responds u reg (w, s) a ∧
    env.permits (w, s) a ∧ t = finish env.memory (w, s) a

def Inputs (p : Isa.Program) (tab : List (List F)) (xs : List (Access F (List F) ℕ))
    (init : List (Cell F (List F) ℕ)) (u : Shard) (s : Isa.State) : MachineRow → Prop
  | .inl r => Ready p tab s ∧ RowInputs tab xs init s r
  | .inr w => Enabled p u s w

theorem mixed_next {p : Isa.Program} {xs : List (Access F (List F) ℕ)}
    {init : List (Cell F (List F) ℕ)} (history : Supplies xs init)
    (net : Network T regs shards) (env : Environment)
    (effects : ∀ c ∈ (gather shards).calls, ∀ a, Responds (gather shards) regs c a → env.permits c a)
    (rows : List MachineRow) (inv : Isa.State → List F → Prop)
    (inputs : ∀ r ∈ rows, ∀ s, Represents inv s (receive r) → Inputs p T xs init (gather shards) s r)
    (preserve : ∀ r ∈ rows, ∀ s t, Represents inv s (receive r) →
      Legal p env (gather shards) regs s r t → inv t (send r)) :
    ∀ r ∈ rows, ∀ s, Represents inv s (receive r) →
      ∃ t, Legal p env (gather shards) regs s r t ∧ Represents inv t (send r) := by
  intro r hr s rep
  have ready := inputs r hr s rep
  have next : ∃ t, Legal p env (gather shards) regs s r t ∧ At t (send r) := by
    cases r with
    | inl row =>
      obtain ⟨pre, h⟩ := ready
      obtain ⟨t, step, out⟩ := row_successor pre history h rep.1
      exact ⟨t, ⟨pre.live, rep.1, step, out⟩, out⟩
    | inr w =>
      obtain ⟨a, proof⟩ := response net ready.2.1
      exact ⟨_, ⟨ready, a, proof, effects _ ready.2.1 a proof, rfl⟩, finish_at proof env.memory⟩
  obtain ⟨t, legal, out⟩ := next
  exact ⟨t, legal, out, preserve r hr s t rep legal⟩

theorem mixed_shard {p : Isa.Program} {xs : List (Access F (List F) ℕ)}
    {init : List (Cell F (List F) ℕ)} (history : Supplies xs init)
    (net : Network T regs shards) (env : Environment)
    (effects : ∀ c ∈ (gather shards).calls, ∀ a, Responds (gather shards) regs c a → env.permits c a)
    (pv : ℕ → F) (rows : List MachineRow) (inv : Isa.State → List F → Prop)
    (balance : Ziren.Lookup.Balanced (initial pv :: rows.map send) (final pv :: rows.map receive))
    (grows : ∀ r ∈ rows, timestamp (receive r) < timestamp (send r))
    (inputs : ∀ r ∈ rows, ∀ s, Represents inv s (receive r) → Inputs p T xs init (gather shards) s r)
    (preserve : ∀ r ∈ rows, ∀ s t, Represents inv s (receive r) →
      Legal p env (gather shards) regs s r t → inv t (send r)) :
    ∃ order, order.Perm rows ∧ Lib.Chain.Linked receive send (initial pv) order (final pv) ∧
      ∀ s, Represents inv s (initial pv) →
        ∃ t, Lib.StateMachine.Run (Legal p env (gather shards) regs) s order t ∧
          Represents inv t (final pv) := by
  apply shard_run pv _ _ rows (Represents inv) _ balance grows
  exact mixed_next history net env effects rows inv inputs preserve

#print axioms ZirenDet.Receivers.mixed_next
#print axioms ZirenDet.Receivers.response
#print axioms ZirenDet.Receivers.finish_at
#print axioms ZirenDet.Receivers.mixed_shard
end ZirenDet.Receivers
