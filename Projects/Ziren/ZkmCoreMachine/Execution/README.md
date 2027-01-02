# Execution adapters

From a prepared checkout with the pinned VM sources, run

```sh
lake build +Claims.Execution.Acceptance +Claims.Memory +Lib.ReadView +Projects.Ziren.ZkmCoreMachine.Balance.Proofs +Lib.Chain +Lib.StateMachine
lake env python3 Projects/Ziren/ZkmCoreMachine/Execution/replay.py
```

Each component regenerates its own relations. The adapters share the typed
`Lib.Memory.Supplies` interface across these separate Lean environments.
The audit checks the exact declarations expected in each environment.

* `History` derives the interface from the public initial and latest read theorems.
  `Bus` proves it for a checked machine bus and provides provenance for a sent tuple.
* `Operands` derives `Holds` for registers below 34 and `Stores` for aligned data
  words. `Linux` derives `Registers` for slots 6, 7, 34 and 35.

The caller must match active sends to actual touches and relate **initial**
cells and **produced** words at the latest preceding write to the ISA state
at the read. These hypotheses do not assert the value of a consumed word.
Time uses the shard and clock of the memory bus. A single read theorem does
not establish preservation of the state interpretation over a whole run.

## ISA successor

The same command also checks `Successor.lean` and the 63 row specializations.
`ZirenDet.Step.successor` uses the generated program trace to recover the
actual word at the PC. The nonzero PC excludes padding. The fetched opcode
excludes both SYSCALL (30) and the decoder fallback (255). This gives a
successful ISA decode. The witness is the ISA interpreter's `exec` result.
Neither an execution witness nor a successful decode at this PC is an input.

For each existing `*_step` statement, `wrappers.py` retains its postcondition
and specializes the proof to that witness. The generated `*_exists` statement
also requires the row constraints, active tuple origins, program lookup,
state link, and the following conditions.

* The program fits in the field, excludes the Modulo and LinkBranch classes,
  and has the generated table for its decoded words. The input is live,
  the PC is nonzero and next PC has room for four more bytes.
* Branches and jumps require sequential incoming PCs. Jumpi retains its
  high-region bound. The 14 memory forms use both register and word origins.

| Row group | Checked specializations |
| --- | --- |
| Register | add, sub, and, or, xor, nor, slt, sltu, sll, srl, sra, ror |
| Immediate | add, and, or, xor, slt, sltu, sll, srl, sra, ror |
| Control | beq, bne, bltz, bgez, blez, bgtz, jump, jumpi, jumpdirect |
| Memory | lw, ll, lb, lbu, lh, lhu, lwl, lwr, sw, sc, sb, sh, swl, swr |
| Other | mul, mult, multu, div, divu, movn, movz, wsbh, clz, clo, sext, ext, ins, madd, maddu, msub, msubu, teq |

The generator only assembles statements and applications in the temporary
Step directory. Lean checks every application and the audit requires the
exact row inventory. Source-to-statement selection remains reviewed Python.
The memory interpretation after a write and the readiness of the next row
remain separate obligations.

## Instruction shards

The Step and receiver checkers generate different subsets of the machine.
The execution check keeps their temporary directories alive, checks the common
sources in the required import closure for equality, then compiles the missing
Syscall dependencies in Step. All 63 row constructors use the actual staged
row types. Each `RowInputs` constructor carries its constraints, lookup and
operand provenance. The proof of `row_successor` dispatches by cases on this
evidence and projects the outgoing PC pair from that row's postcondition.

`instruction_shard` applies `ZirenDet.Syscall.shard_run` to balanced, growing
State interactions. The ordering is a permutation of the given rows. The
intermediate witness in each `Run.cons` is a single `Isa.State`, including
the register file, HI, LO, byte memory, trap flag and both PCs. `run_executes`
equates the final state with iteration of the interpreter for exactly the
length of the order, stopping on a previously trapped state.

This result covers ordinary instruction shards. The initial interpretation,
availability of row inputs at represented states and preservation of the
interpretation after writes are explicit. No step existence premise remains.

## Mixed shards

The execution audit also compiles the receiver closure with the instruction
proofs. `receiver_sound` uses the memory interpretation for SysLinux slots.
`response` distinguishes Linux, non-Linux table calls and other local calls.
It keeps the unique receiver and modeled result for Linux and the exact
routing facts for table calls. `mixed_shard` combines these with the ordinary
instruction cases, retaining a single ISA state between rows.

A syscall input must be a live state at a fetched SYSCALL word and match an
actual call in the checked network. Local and global bus balance and unique
call times remain explicit. The instruction sets the PCs and register 2.
The receiver supplies memory and, on Linux, register 7. The interpretation
must track BRK and HEAP separately. `Environment.permits` is the caller's
policy for receiver effects and host results. Proving it for every routed
response, including memory writes, remains necessary for a concrete host.

## Normalize, Compress and Shrink

`tests/Execution/Join.lean` instantiates the fragment lemma with the staged
mixed-shard theorem. For the selected start, the final interpretation must
identify the *whole* stop state. Two equal PC fields are insufficient.
CPU-free fragments need a run as well, possibly the empty run.

`Composition.Ziren.Execution.execution_root` uses the proof behind
`Formal.normalized_chain_root` (and hence `Formal.normalized_tree`) at arbitrary
tree depth. Its machine concatenates row lists through equal states.
The first-shard and leaf-membership facts come from the tree. The application
key, 32 committed fields and zero exit code survive Shrink by list cancellation.
The terminal Core observation belongs to the last fragment of that run.

## Verifier acceptance

[accepted_execution](../../../../Claims/Execution/Acceptance.lean) is conditional on
**recursive soundness**. [Descent](../../../../Claims/Execution/Descent.lean) consumes
the check of each exact child, including its transcript. It pairs children and
leaf groups in order. Shrink verifies the same row produced by the outer Compress.
The theorem derives acceptance and native LogUp for every Core leaf in the
flattened list. No assumption transfers the root's fractions to a Core shard.

| Interface | Derived result | Remaining obligation |
| --- | --- | --- |
| Root | The accepted final child satisfies native LogUp. | Bind the actual outer verifier, trusted keys, transcript, evaluated lookups and openings to this child. |
| Recursion | Use the Shrink child check, then each Compress child check down to the Normalize leaves. | Recursive soundness at each call. The verified child must justify the corresponding program constraints. A verified Normalize call must justify its projection and its own Core proof. Supply Normalize assertions and key correspondence. |
| Shard | Each accepted Core proof gives its own native LogUp. Its fixed experiment has the shard bound. | Leaf evaluation, WHIR and PCS soundness, jagged openings, AIR correspondence, reconstruction, degree and sum identities. |
| State bus | Each leaf's native fractions feed its own signed bus. The bus bound gives a permutation outside the bad set. Mapping the finite wire alphabet back to State tuples preserves this permutation. | Fraction and challenge linkage, distinct wire encodings, counts below the characteristic and other buses. |
| Machine | The staged theorem starts at `Isa.initState p.code memory` with both PCs, zero GPRs, HI and LO, the loaded memory and a clear trap flag. It constructs instruction and syscall successors. | Authentication of `programCommitment p memory`, instruction lowering, memory history, receiver effects, Layered Keccak, invariant preservation, CPU-free fragments and full-state seam agreement. |
| Output | The journal starts empty. `recorded` projects the ordered run and concatenates actual writes. `seal_eq` uses `commit_row` and canonical byte limbs to recover all 32 digest fields. The public exit code is zero. | Local journal updates, successful in-range buffers, guest hashing of those bytes, provenance of the eight COMMIT arguments and binding at the published digest. The uninitialised case requires an empty stream and zero digests. |

### Premises of `accepted_execution`

Each premise of the theorem, with the claim on this base that removes it, or "open".

| Premise | Meaning | Removed by |
| --- | --- | --- |
| `shrinkSound` | Recursive soundness of Shrink: an accepted, native final child satisfies the Shrink program. | open |
| `compressSound` | Recursive soundness of the outer Compress, and `Descent` for each of its children down to the Normalize leaves. | open |
| `normalize` | Each valid leaf is a correct Normalize invocation. | open |
| `count`, `single` | Admission path counts of Compress and Shrink. | open (fixed by the program shape) |
| `glued`, `seam` | Consecutive leaves meet at equal full states. | open |
| `interp` | The first Core shard starts at `boot` with commitment `image` and entry `pc`; a shard with exit flag zero halts and its state encodes the committed words. | open; `image` is not yet proved to be `programCommitment p memory` |
| `values` | The published bytes encode to the committed words. | open |
| `evaluated` | The lookup leaves of the final child are evaluated correctly. | open; `Formal.child_evaluated` (PR #241) gives it when the final child's proof is the witness of a compiled recursion program, which is not wired here |
| `lowering.evaluated` | The same for each Core leaf `check x`. | open |
| `lowering.openings` | PCS, WHIR and jagged openings of each leaf give an accepting shard experiment. | open |
| `lowering.fractions` | Correct shard fractions feed the leaf's State bus. | open |
| `lowering.instructions` | Each row of a correct leaf refines one machine step from its represented pre-state. | open; the staged specialization in [Join.lean](../../../../tests/Execution/Join.lean) proves it for the checked rows from named memory and receiver premises |
| `outside` | Each leaf's challenges avoid both exceptional sets. | open (probabilistic; the set sizes are bounded by `Test.guarantee` and `Bus.guarantee`) |
| `accepted` | The final child is accepted. | hypothesis of the statement |

Derived, not assumed: native LogUp of the final child and of every leaf
(`Check.native_check` on each `check x`), acceptance of every leaf, the
program key `H (keyWords image pc)`, zero exit code, and a run from `boot`
to a halting state that writes bytes with the same encoding as the published
bytes. No premise makes `encode` injective, so the conclusion leaves the
alternative visible: the written bytes are the published bytes, or the two
collide under `encode`.

Answers to the review of #212:

1. Recursive soundness is the pair of premises `shrinkSound` and `compressSound`, named in the doc comment of `accepted_execution`, in its entry in `claims.toml` and in the table above.
2. Every leaf has its own check `check x : Check E`; the theorem applies `Check.native_check` to each leaf, so native LogUp of the root is never transferred, and "acceptance of the root gives acceptance of each `check x`" is exactly `compressSound` with `Descent`.
3. `boot` and `image` are parameters tied to the first shard by the premise `interp.initial`; the staged instance sets `boot` to `Isa.initState p.code memory` (both PCs, zero registers, HI and LO, the loaded memory, clear trap flag), and that `image` is the commitment of `p` remains a named open premise.
4. [Halt.lean](../../../../tests/Execution/Halt.lean) instantiates all premises at once with one real HALT row (see below); a nonempty program follows in a later step.
5. There is no premise that `encode` is injective; the theorem concludes that the run writes bytes whose encoding equals that of the published bytes, which leaves a collision of `encode` as the visible alternative.

`Sealed` and the HALT fixture still describe a halt without the sixteen
COMMIT and COMMIT_DEFERRED_PROOFS calls that the guest library makes before HALT;
the executor and the SyscallInstrs chip only refuse a halt without them.
The following runtime step (`accepted_runtime` in `tests/Execution/Runtime.lean`)
requires that suffix of 17 calls; using `ZirenDet.Syscall.halt_commits` and
`halt_digests` for it is open.


The staged [specialization](../../../../tests/Execution/Join.lean) reads the pre-state
registers and memory for WRITE (2) and SYS_WRITE (4004), restricted to file
descriptor 3. See the pinned executor's [write.rs](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/write.rs)
and [syswrite.rs](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/precompiles/sys_linux/syswrite.rs).
The guest hasher must cover the specific write paths used by the program.

Both exceptional sets must be avoided on each leaf. Their cardinalities
apply separately to fixed experiments. No independence, tree-wide probability,
Fiat–Shamir or production security claim follows from these bounds.

## Non-vacuity regression

The replay command above instantiates the complete theorem in
[Halt.lean](../../../../tests/Execution/Halt.lean). One real HALT row with
zero exit code, fetched at 4194304, runs from a boot image with empty data.
The proof checks the generated row, receiver network, two-element bus,
GKR and zerocheck experiments, ordinary child equations, Normalize, Compress
and Shrink together. The instruction order is provably nonempty. Separate
controls exercise byte order, both write calls and the descriptor filter.
The example uses neutral interactions and zero residuals. Hash, transcript,
PCS and lowering interfaces are test doubles. Its purpose is joint
satisfiability. Use `make proof` for the registry audit and run the staged
command separately. Finite Trace comparisons are independent evidence.

## Reconstructing the public stream

The staged theorem [accepted_program](../../../../tests/Execution/Journal.lean)
uses a plain ISA trace. The original `accepted_ziren` specialization remains
available for applications that supply an explicit journal.

1. [execution_path](../../../../Composition/Ziren/Execution/Root.lean) retains
   the terminal leaf and its committed fields. [accepted_path](../../../../Claims/Execution/Acceptance.lean)
   connects it to the verified Core leaves. The public application key is
   checked against the requested program and ordered memory image. No premise
   makes the key hash injective: `accepted_program` concludes either that some
   valid leaf has a key preimage that differs from the program's and collides
   with it under `H`, or the execution below, where the equal preimage yields
   both the commitment and the entry PC.
2. [Frontiers](../../../../tests/Execution/Boundary.lean) reconstructs the
   non-PC state at each cut by folding architectural writes over the loaded
   image. The first cut has an empty history. The Normalize edge identifies
   the shard index and current PC. The delay slot needs a separate equality
   of Core fields 176 and 175. These facts imply equality of the entire states.
   The converse lemma `delay_required` checks the necessity of this extra link.
3. `events_of_run` collects the syscall rows and their pre-states in order.
   `writes_of_events` recovers the public stream without a journal transition
   premise. `called` places each actual call in the checked receiver network.
   For an initialized digest, `Commits` requires each of the eight arguments
   to occur in this sequence and hash its preceding public bytes. Subsequent
   calls must leave the stream unchanged. `events_sealed` combines these
   witnesses with operand provenance and public-value routing.
4. [plain_acceptance](../../../../tests/Execution/Halt.lean) instantiates this
   path on the one-row HALT fixture. The guest controls reject a public write
   with no COMMIT and a COMMIT followed by a public write.

The effect history at each cut and its correspondence to concrete memory and
register accesses remain external. So do correct image loading and commitment,
the two delay-slot checks, local instruction inputs, receiver effects, guest
hashing and COMMIT read routing. As in `accepted_execution`, the written
stream is only shown to have the encoding of the published bytes. The guest contract is a
condition on the actual call sequence. The proof does not derive the behavior
of the guest runtime from its source. The cryptographic and recursive
assumptions above apply unchanged. The pin retains the HALT and COMMIT
conventions of Ziren `0d7c47d` at `bf38a7e`.

## Runtime-specific execution

[accepted_runtime](../../../../tests/Execution/Runtime.lean) specializes
`accepted_path` to the reviewed calling convention of
[syscall_halt](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/zkvm/entrypoint/src/syscalls/halt.rs).
It retains the two previous statements. Its additional conclusions identify
the last syscall, prove that it is the last ISA row, and show that its first
argument is zero.

* [Idle](../../../../tests/Execution/Idle.lean) uses the two Normalize
  assertions for active CPU boundaries. The field sum PC + 4 determines
  the second PC. On idle shards the lowering must show that the machine row
  list is empty. Only their state interpretation changes. The original
  constraints, messages and verifier challenges are preserved. This removes
  the separate initial and adjacent delay-slot equalities. The entry PC
  plus four must fit in the field. The shared effect history still supplies
  the registers, memory, HI, LO and trap flag at each cut.
* The last 17 syscall events must follow the guest ABI (the named premise
  `runtime`, with `Suffix`). The guest library makes the sixteen commit calls
  before HALT; the executor and the SyscallInstrs chip only refuse a halt
  without them. `ZirenDet.Syscall.halt_digests` gives, in the halting shard,
  one COMMIT per digest word with the public word as argument, but neither
  their order after the last public write nor their link to the guest hash,
  so it does not replace `Suffix`. They comprise eight
  indexed COMMITs containing little-endian words, eight indexed deferred
  commits and HALT. The proof reads the actual syscall pre-states, proves
  that the suffix adds no public bytes, applies the checked COMMIT and HALT
  row theorems, and uses Normalize field 42. Instruction fetch at address
  zero must fail. This excludes extra CPU instructions after HALT.
* The guest still has to establish that suffix and hash its actual stream.
  The eight COMMIT rows and the HALT row must read the final public values.
  The proof leaves deferred payloads unconstrained. Neither the key hash nor
  `fields hash` is assumed injective: `accepted_runtime` concludes a
  key-preimage collision, or the execution whose written bytes have the
  encoding of the published bytes. Image authentication, local instruction and host effects, recursive
  soundness and the protocol assumptions above remain external.

The replay checks the reviewed guest files against the pinned Step archive.
This detects unreviewed source changes. It gives no Rust compiler or hashing
correctness result. The ABI fixture checks both endpoint words, public bytes,
a missing sequence and a late write. It uses synthetic pre-states. The
one-instruction HALT fixture instantiates the two earlier statements only.

### A nonempty runtime instance

[GuestExample.acceptance](../../../../tests/Execution/Guest.lean) applies
`accepted_runtime` to a hand-assembled MIPS program. It has no hypotheses.
The run starts at `Isa.initState` with an empty memory image. Twenty ADDIU
instructions set the call number and index for eight COMMITs, eight deferred
commits and a final HALT. The proof checks the decoded program, the generated
instruction constraints, 91 register accesses, the State bus and the
receiver network. It reconstructs the register updates at the shard
boundaries. No instruction in this program writes RAM. The SYSCALL rows fill the
CommitChain columns of the chip at `bf38a7e`, with the sixteen commits at
positions 0 to 15 and the HALT row as in the checked HALT example.

`determined` identifies the 37 steps, 17 call pre-states and terminal state
of every execution of this program that reaches PC zero under the example
environment. This gives the required suffix and public reads for the same
execution returned by the theorem. The HALT argument and exit code are zero.
The public write history is empty. `reject_changes` excludes swapped and
missing calls and rejects a changed public word. The staged replay audits
these results alongside both earlier examples.

This establishes joint satisfiability in the model. The example reuses
the test verifier, commitments and host interfaces. Its digest distinguishes
the empty stream from nonempty streams and its deferred payloads are zero.
It supplies a concrete register history for one shard. For arbitrary
programs the guest suffix, actual hash, authenticated image, history at
each cut and its correspondence to the machine, receiver effects and final
public value routing still require independent evidence. The example gives
no production proof or cryptographic guarantee.
