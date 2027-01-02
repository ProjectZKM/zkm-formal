# Ziren Formal

Ziren Formal uses Lean 4 and [Plonky3-lean](https://github.com/Plonky3/Plonky3-lean) to verify Rust implementations against mathematical specifications. The long-term goal is to relate verifier acceptance to a valid execution of the specified program with the claimed public values.

[Ziren execution](Projects/Ziren/ZkmCoreMachine/Execution/README.md) connects a verified
root to an ordered ISA and syscall execution with a zero public exit code, which writes
bytes whose encoding equals that of the published bytes: they are the published bytes,
or the two collide under the encoding. The [theorem](Claims/Execution/Acceptance.lean)
assumes recursive soundness at Shrink, Compress and Normalize, per-leaf verifier and AIR
correspondence, challenge exclusions, state and journal consistency, and program
authentication. The staged replay checks a nonempty HALT instance.

[Roadmap](#module-boundaries-and-roadmap) · [Verified claims](STATUS.md) · [Trust assumptions](TRUST.md) · [Reproduction](#reproduction)

## End-to-end bridge verification

| Project | Verified components | End-to-end objective |
|---|---|---|
| [GOAT Native Bridge](docs/bridges.md#goat-native-bridge) | [Withdrawal 5030](Composition/GOATNative/README.md), Bitcoin and GOAT accounting. | Reconcile principal and fees for independently identified withdrawals. |
| [GOAT BitVM Bridge](docs/bridges.md#goat-bitvm-bridge) | [Bitcoin transaction graph](Claims/BitVM.lean), [Gateway](Claims/Gateway.lean), [operator settlement](Claims/OperatorSettlement.lean) and stake accounting under explicit premises. | Connect peg-in, withdrawal, settlement or dispute and principal conservation. |
| [Metis Bridge](docs/bridges.md#metis-bridge) | [Range encoding and verification-key agreement](Claims/Encoding.lean). | Connect authenticated checkpoints to standard ERC20 delivery or refund in both directions. |

The [bridge roadmap](docs/bridges.md) gives the acceptance criteria and reproduction commands. BitVM and Metis use the [shared library](Lib/Bridge.lean). Full end-to-end safety and conditional progress remain open under the [documented assumptions](TRUST.md#bridge-composition).

## Perpetual futures

[Hyperliquid](Projects/Hyperliquid) is an independent verification project for isolated BTC perpetuals.
Its roadmap covers margin tiers, hourly funding, liquidation eligibility and historical mainnet replay.
Each stage distinguishes mathematical rules from observed account effects.

## Verification architecture

Hax translates Rust functions into Lean through Charon and Aeneas. For recursion programs, a separate extractor records instructions emitted by the Ziren builder. The [Builder IR](Lib/BuilderIR.lean) defines register execution and the resulting checks. Lean checks both kinds of models against explicit specifications.

Solid arrows show current dependencies. Dashed arrows show planned extensions.

```mermaid
flowchart TD
    R["Pinned Rust crates"] --> E["Extraction by project and crate"]
    E --> P["Implementation proofs"]
    S["Specifications"] --> P
    L["Shared lemmas"] --> P
    P --> C["Audited claims"]
    P --> M["Composition"]
    M --> C
    R --> B["Recursion builder"]
    B --> D["Field assertions"]
    D --> P
    B -.-> T["Trace and program semantics"]
    R -.-> T
    S -.-> T
    P -.-> T
    T -.-> V["End-to-end execution theorem"]
    A["Proof-system assumptions"] -.-> V
    V -.-> C
```

### Module boundaries and roadmap

[Projects](Projects) groups each verification by upstream repository and crate or component.
A component keeps its specification, model, proofs and extraction code together.
[Shared tools](tools) manage source pins, extraction and audits. [Lib](Lib) provides
project-independent definitions. [Composition](Composition) connects project results
and [Claims](Claims.lean) exports the audited statements.

The [recursion inventory](Projects/Ziren/ZkmRecursionCircuit/modules.toml) distinguishes
ten regenerated modules from eighteen reviewed models. Each reviewed model has a
source check and a digest. Regeneration cannot overwrite it.
The [Bitcoin tape inventory](Projects/BitcoinStarkVerifier/WhirGc/modules.toml) lists eight
generated modules and five reviewed models, and also fixes the Rust ranges of each model.

| Module | Current implementation | Next milestone |
|---|---|---|
| [Generated](Projects/Ziren/ZkmRecursionCircuit/Generated) | Translate Rust functions, the [Compose fold](Projects/Ziren/ZkmRecursionCircuit/Generated/Compose.lean) and [Shrink checks](Projects/Ziren/ZkmRecursionCircuit/Generated/Shrink.lean). | Extract the remaining child verifier instructions. |
| [Spec](Projects/Ziren/ZkmRecursionCircuit/Spec) | Specify [field operations](Lib/Arithmetic.lean), [encodings](Lib/Encoding.lean) and [segment composition](Projects/Ziren/ZkmRecursionCircuit/Spec/Compose.lean). | Specify VM transitions and shard verification. |
| [Lib](Lib) | Provide [byte lemmas](Lib/ByteWrites.lean) and [field assertion semantics](Lib/FeltAssertion.lean). | Prove that the original Metis iterator and its eight fixed writes are equivalent. |
| [Proofs](Projects/Ziren/ZkmRecursionCircuit/Proofs) | Prove each implementation correct against its specification. | Verify Ziren shard checks, add/subtract constraints and Bitcoin Boolean arithmetic gadgets. |
| [Composition](Composition/README.md) | Connect ordered Compress trees to Shrink and [Take1, Take2 and disputes](Composition/BitVM/README.md) to Gateway settlement. | Refine Core and Normalize, posting authorization and chain inclusion. |
| [Claims](Claims.lean) | Audit [arithmetic](Claims/Arithmetic.lean), [encoding](Claims/Encoding.lean), [recursion](Claims/Recursion.lean) and [program](Claims/Programs.lean) results. | Compose segment proofs into an execution theorem under explicit protocol assumptions. |

### BitVM execution roadmap

Use the [offline evidence CLI](tools/reports/EVIDENCE.md) to trace a property to its source, assumptions, Lean declarations and solver evidence. Run `./zf projects` or `./zf property goat.principal_conservation` from the repository root. Generate a fresh report with `make check-generated-evidence`. Properties without a complete audit remain unverified. Use `./zf impact --commit <sha>` to identify affected properties and suggested checks from local Git history. [Incremental verification](docs/property-verification.md) runs the registered checks with a fresh Lean audit.

The [project registry and report format](tools/reports/README.md) distinguish evidence inventories from test verdicts. Run `make dashboard` for the [offline dashboard](tools/dashboard/README.md) or render an existing bundle with `make dashboard REPORT=path/to/report.json`. The overview lists registered projects, shared components and missing or stale results. Project views expose source revisions, proof scope and available execution evidence.

The [executable model](Composition/BitVM/Execution/README.md) combines Gateway and StakeManagement calls with atomic rollback. Independent workstreams use the same projected semantics.

| Workstream | Milestone |
|---|---|
| Coverage Analysis | Record both outcomes at each Gateway guard site, including the successful prefix and the state after rejection. |
| Region Decomposition | Partition calls by their first failing guard or success. Prove disjointness and coverage, and report representative inputs and unresolved regions. |
| Semantic Diff | Replay identical inputs and environments across revisions. Report changes to observable results with a reproducer. |
| Test generation | Generate amount boundaries and multistep traces in Lean and compare each step with the pinned Solidity contracts. |
| Historical replay | Check ordered traces against independent observations. Require deployment identity, initial state and external evidence before reporting agreement. |

### Projects and crates

| Pinned source | Lean model | Verification scope |
|---|---|---|
| Ziren [`zkm-prover`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/utils.rs#L170-L177) | [Ziren.ZkmProver](Projects/Ziren/ZkmProver/Generated.lean) | [`words_to_bytes_be`](Projects/Ziren/ZkmProver/Proofs.lean) writes eight 32-bit words in big-endian order. |
| Ziren [`zkm-recursion-circuit`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/complete.rs#L19-L73) | [Ziren.ZkmRecursionCircuit](Projects/Ziren/ZkmRecursionCircuit/Generated/AssertComplete.lean) | [`assert_complete`](Projects/Ziren/ZkmRecursionCircuit/Proofs/AssertComplete.lean) enforces the specified boundary conditions when the completion flag is set. |
| Metis [`metis-da`](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/da/src/lib.rs#L85-L119) | [ZirenMetis.MetisDa](Projects/ZirenMetis/MetisDa/Generated.lean) | The projected `DaPublicValues` supplies the four 64-bit fields read by the range encoder. |
| Metis [`metis-aggregation`](https://github.com/ProjectZKM/ziren-metis/blob/c81d3a277b15b63262e8b3759a43791074123791/crates/aggregation/src/lib.rs#L300-L323) | [ZirenMetis.MetisAggregation](Projects/ZirenMetis/MetisAggregation/Generated.lean) | [`range_word` and `vkey_commitment`](Projects/ZirenMetis/MetisAggregation/Proofs.lean) implement the specified field order and key encoding in the adapted model. |
| Bitcoin STARK verifier [`whir-gc`](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L84-L103) | [BitcoinStarkVerifier.WhirGc](Projects/BitcoinStarkVerifier/WhirGc/Generated.lean) | [`KbOp::apply`](Projects/BitcoinStarkVerifier/WhirGc/Proofs.lean) agrees with [Plonky3 Montgomery arithmetic](Projects/Plonky3/P3Monty31/Proofs.lean) on canonical KoalaBear inputs. |
| Bitcoin [`TOp::Kb`](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L771-L806) | [WhirGc.Tape](Projects/BitcoinStarkVerifier/WhirGc/Generated/Tape.lean) | [Accepted traces](Claims/Bitcoin.lean) preserve canonical results and agree with Plonky3 under the [gadget contract](docs/bitcoin-tape.md). |
| Bitcoin [KoalaBear gadgets](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/koala.rs#L280-L358) | [Recorded gates](Projects/BitcoinStarkVerifier/WhirGc/Generated/Gates.lean) | [The gates](Claims/Gates.lean) for the zero test, canonicality test, Add, Sub and Mul are correct for all canonical operands and discharge the [gadget contract](docs/bitcoin-tape.md#gate-level-results). |
| Bitcoin [`translate`](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L559-L846) | [Tape translator](Projects/BitcoinStarkVerifier/WhirGc/Model/Translate.lean) | [The circuit](Claims/Tape.lean) of every well-formed tape accepts exactly the input values on which the [tape](docs/bitcoin-tape.md#complete-tapes) succeeds. Covers all operations, including binary-tower arithmetic and Blake3. |
| BitVM [`bitvm-gc`](https://github.com/GOATNetwork/bitvm-node/blob/06a5c0159df2d94c66c72f1e8696365521c96aee/crates/bitvm-gc/src/timelocks.rs#L191-L304) | [Graph and timelocks](Projects/BitVMNode/BitvmGc/README.md) | [Competing spends and confirmation windows](Claims/BitVM.lean) under single spending and bounded responses. |
| Ziren core machine | [AIR and ISA](Projects/Ziren/ZkmCoreMachine/README.md) | AddSub, comparison, bitwise, shift, count, move, branch, product, division, CPU, memory and lookup obligations. One row of each instruction that the ISA model decodes agrees with [one step of the ISA model](Projects/Ziren/ZkmCoreMachine/Step/README.md) under explicit bus premises. System calls and the step of a trapping TEQ are outside the ISA step theorems. One [SYSCALL row](Projects/Ziren/ZkmCoreMachine/Syscall/README.md) agrees with a reviewed model of the executor and fixes the exit code and the committed digests. A shard that halts has committed every word of both digests. The State bus orders the rows of a shard into one run, under the same kind of premises. When the Syscall buses balance, [each call reaches exactly one row](Projects/Ziren/ZkmCoreMachine/Receivers/README.md) with its arguments, every call has a code that the executor accepts, and a Linux call returns the value of a reviewed model of the executor. |
| Ziren core chips, two exports | [Agreement](Projects/Ziren/ZkmCoreMachine/Agreement/README.md) | [`extracted_relation`](Claims/Agreement.lean) derives the relation that the row theorems start from out of the constraints and lookups that the verifiers evaluate, for each module that passes a kernel check. All 163 modules of the 69 chips with constraints pass. The [facts of the buses](TRUST.md#constraints-of-the-row-theorems) about the lookups of a row are premises. |
| Ziren core memory | [Memory bus](Projects/Ziren/ZkmCoreMachine/Memory/README.md#memory-consistency) | [`memory_consistent`](Claims/Memory.lean) proves offline memory checking for any balanced and ordered list of accesses. On the Memory bus of the core machine each access then finds the tuple of the latest earlier access to its address, within a shard and across shards. The [balance of both buses](TRUST.md#ziren-memory-bus) is a premise. |
| Ziren Poseidon2 precompile | [Chip](Projects/Ziren/ZkmCoreMachine/Poseidon2/README.md) | [`poseidon2_precompile_row`](Claims/Poseidon2.lean) states that a real satisfying row of the core machine's Poseidon2 chip writes the permutation of the sixteen words it reads. The byte table, the memory argument and the syscall dispatch are premises or out of scope. |
| Ziren hash precompiles | [Chips and chains](Projects/Ziren/ZkmCoreMachine/Hash/README.md) | [`sha_extend_call`](Claims/Hash.lean), [`sha_compress_call`](Claims/Hash.lean) and [`keccak_sponge_call`](Claims/Hash.lean) state that a complete call of the SHA-256 and Keccak chips leaves the message schedule, the compressed state and the sponge output in memory. The byte table and the balance of two buses are premises. So are the four Keccak rounds of a worker row, which [layered sumchecks](TRUST.md#hash-precompiles) and not the constraints prove. [`keccak_sponge_call_layers`](Claims/KeccakLayers.lean) derives them from a model of those sumchecks off an explicit bad set, assuming the openings and Fiat–Shamir. |
| Ziren [`zkm-core-executor`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/instruction.rs#L312-L515) | [Decoder and Program table](Projects/Ziren/ZkmCoreMachine/Decode/README.md) | [`decoder_total`](Claims/Decode.lean) gives the result of the Hax-extracted `Instruction::decode_from` on all 2^32 words, and [`decoder_exact`](Claims/Decode.lean) the words on which it agrees with the MIPS model. [`program_table`](Claims/Decode.lean) derives the table premise of the step theorems from a [model of the trace generator](TRUST.md#ziren-instruction-decoder). |
| Ziren recursion machine | [Chips and memory](Projects/Ziren/ZkmRecursionCore/Proofs) | [`machine_exact`](Claims/Machine.lean) characterizes satisfying, balanced rows of all nine chips as executions on one memory. The [fixed columns](TRUST.md#recursion-machine-rows) are a premise. [`machine_checked`](Claims/Machine.lean) replaces balance by the [lookup check](docs/lookup-balance.md) on the row fractions. [`machine_hash`](Claims/Machine.lean) and [`machine_permute`](Claims/Machine.lean) state that the hash chip computes an explicit width-16 Poseidon2 round function, which is [compared with the host permutation](TRUST.md#recursion-machine-rows) on seven inputs, and [`machine_wrap`](Claims/Machine.lean) carries the chip results to the degree-9 hash chip of the wrap machine. |
| Ziren native verifier | [Constraint folding](Composition/Ziren/Constraints.lean), [lookup fractions](Composition/Ziren/Lookups.lean), [chip heights](Projects/Ziren/ZkmRecursionCircuit/Proofs/ChipHeight.lean) and [transcript order](Projects/Ziren/ZkmRecursionCircuit/Proofs/NativeTape.lean) | The recursive verifier folds the constraints of a chip as the native verifier does: [`folded_air`](Claims/Conformance.lean) for the nine recursion chips, [`wrap_folders`](Claims/Conformance.lean) for the wrap machine, and [`folder_conforms`](Claims/Conformance.lean) for the [72 chips of the core machine](TRUST.md#chips-of-the-core-and-wrap-machines), whose tables are regenerated and checked outside this library. [`lookup_fraction`](Claims/Conformance.lean) states the same for the fraction of every lookup, and [`native_transcript`](Claims/Conformance.lean) that both call the challenger in the same extracted order before WHIR. [`program_checks`](Claims/Equations.lean) states that Normalize, Compress and Shrink programs with a [certificate](docs/recursion-equations.md) assert the native LogUp, zerocheck and reduction equations on the values they read, and [`native_values`](Claims/Equations.lean) that the observed heights and coefficients are those of a native proof. The [premises on the challenges, the openings and the program](docs/recursion-equations.md#what-remains-a-premise) remain. |
| Lookup argument | [LogUp](Lib/LogUp.lean) | [`balance_sound`](Claims/Balance.lean) bounds the challenges on which an unbalanced bus passes the sum-of-fractions check with the multilinear fingerprint, over any finite field. The [reduction of the sum](TRUST.md#lookup-balance) is proved for a hand model of LogUp-GKR, with the openings assumed. |
| Ziren core machine lookups | [Shapes and checks](Projects/Ziren/ZkmCoreMachine/Balance/README.md) | [`core_local`](Claims/CoreBalance.lean) and [`core_global`](Claims/CoreBalance.lean) apply the bound to the local check of a shard and to the cross-shard check of all global proofs, for every kind of lookup that has one number of values in the extracted shapes. The other kinds balance as padded messages. |
| Ziren shard verifier | [LogUp-GKR and zerocheck](docs/shard-verifier.md) | [`shard_sound`](Claims/ShardLevel.lean) bounds the challenges on which the verifier above the PCS accepts while the root fractions are not the sums of the row fractions or a constraint fails on a row. The openings, the leaf reconstruction and the zerocheck summand are premises. |
| Ziren shard openings | [jagged, stacked and WHIR layers](docs/pcs-link.md) | [`shard_pcs_sound`](Claims/OpeningLink.lean) adds the openings chosen by the prover to `shard_sound`, with the jagged, stacked and WHIR bad challenges counted. WHIR is the premise `PcsSound`; the summand from the column evaluations is a premise. |
| Ziren recursion compiler | [Lowering](docs/recursion-lowering.md) | [`lowering_memory`](Claims/Lowering.lean) executes the builder operations of a compiled program on the register values, with exact read counts and single writers proved. The [compiler model](TRUST.md#recursion-lowering) is compared with the pinned compiler on two programs in the kernel. A [replay](docs/recursion-lowering.md#whole-programs) outside the kernel compares it on the whole Shrink program and on Compress for one to three proofs, and [`lowering_compose_member`](Claims/Lowering.lean) and [`lowering_shrink_member`](Claims/Lowering.lean) place the membership check of the verifying key, the hash of the public values and the end of each program [inside Compress and Shrink](docs/recursion-lowering.md#linked-components). [`lowering_compose_tree`](Claims/Lowering.lean) and [`lowering_shrink_tree`](Claims/Lowering.lean) state that membership check as a path with Boolean bits in a tree of compressions. |
| Ziren outer circuit | [Wrap and outer circuit](docs/wrap-outer.md) | [`outer_emit_sound`](Claims/WrapOuter.lean) runs the builder operations on every assignment that satisfies the opcodes of the [backend model](TRUST.md#wrap-and-outer-circuit), which is compared with the pinned backend on two programs in the kernel. Further claims cover the base-field gadgets of the Go chip, the packing of the public inputs and the equation of the Rust Groth16 verifier. The verifier of the wrap proof inside the circuit is not proved. |
| BitVM L2 contracts | [Stake management](Projects/BitVML2Contracts/README.md) | Deposits, withdrawals, locks and slashes, with lock bounds, operator isolation and token accounting. |
| Fleet [`fleet-bridge`](https://github.com/ProjectZKM/zkm-fleet/blob/479bc4b96d8ff646265ea874faf026bc45c6baa0/bridge/fleet_bridge/ledger.py#L165-L199) | [GPU and lease traces](Projects/ZkmFleet/README.md) | [Exclusive ownership and release evidence](Claims/Fleet.lean) for serialized admissions and individual execution leases. |

Import `Claims` for the audited `Formal.*` theorems. Individual proofs can be built separately, for example with `lake build +Projects.Ziren.ZkmProver.Proofs`.

## Proof obligations

### Functional refinement

For an extracted function $M$, input condition $D$ and specification $R$, successful execution requires

```math
\forall x,\quad D(x) \Longrightarrow
\exists y,\quad M(x)=\mathrm{ok}(y) \land R(x,y).
```

[`canonical_agreement`](Claims/Arithmetic.lean#L39-L52) compares the Bitcoin tape result with the decoded Montgomery result. [`key_agrees`](Claims/Encoding.lean#L16-L21) derives equality of the Ziren and Metis outputs from two independent proofs of the same byte specification.

### VM constraints

An algebraic intermediate representation (AIR) defines constraints $C(u,w)$ over visible state transitions $u$ and auxiliary data $w$. Let $S(u)$ denote the intended transition and $H(u)$ its interface assumptions. The target obligations are

```math
\begin{aligned}
\text{Soundness}\quad
  &\forall u,w,\quad H(u) \land C(u,w) \Longrightarrow S(u),\\
\text{Completeness}\quad
  &\forall u,\quad H(u) \land S(u) \Longrightarrow \exists w,\ C(u,w).
\end{aligned}
```

For [`AddSubChip::eval`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/alu/add_sub/mod.rs#L196-L239), the local proof must relate byte constraints to arithmetic modulo $2^{32}$ under the appropriate range and selector assumptions. The machine proof must discharge those assumptions. A separate proof must show that the [trace generator](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/alu/add_sub/mod.rs#L94-L133) produces a satisfying witness.

### Recursive compression

The [program theorems](Claims/Programs.lean) characterize Compress, native Shrink, compact Shrink, ZK compression and fixed-key ZK Shrink at the child verifier interface. The [ordinary shard model](Projects/Ziren/ZkmRecursionCircuit/Spec/Shard.lean) instantiates this interface for the arithmetic checks.

The [shard theorems](Claims/Shard.lean) cover the following components.

- The scalar challenger agrees with the host model under a shared permutation.
- Partial sumcheck checks the round equations, challenge order and zerocheck subgroup sum.
- Ordinary LogUp relates the table balances and GKR reduction to leaf evaluations.
- Ordinary zerocheck checks chip shapes, skip interpolation and both batched equations for supplied AIR evaluations.
- The [jagged PCS height checks](Projects/Ziren/ZkmRecursionCircuit/Proofs/Heights.lean) enforce the inclusive row bound and the padding distribution. The [column reduction](Projects/Ziren/ZkmRecursionCircuit/Proofs/Reduction.lean) verifies padding order and the two sumchecks. The [geometry proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Binding.lean) relates column offsets, round areas and commitment inputs.
- The [prefix proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Prefix.lean) derives the equality polynomial and current column offset in Compress. It proves the shared scale factorization in Shrink under nonzero denominator conditions.
- The [branching program](Projects/Ziren/ZkmRecursionCircuit/Proofs/Branch.lean) implements the carry and comparison recurrence and combines the 16 low-digit paths with subgroup interpolation.
- The [inner evaluation](Projects/Ziren/ZkmRecursionCircuit/Proofs/Inner.lean) closes the second sumcheck with the product of the prefix polynomial and the branching program. Both paths use the same column order.
- The [stacked PCS verifier](Projects/Ziren/ZkmRecursionCircuit/Proofs/Stack.lean) extends the point, adjusts the claim for new stack coordinates and checks the padded batch evaluation before the WHIR opening.
- The [WHIR arithmetic](Projects/Ziren/ZkmRecursionCircuit/Proofs/Whir.lean) covers power batching, quadratic sumcheck messages and the final sum of Lagrange and monomial terms.
- The [WHIR query proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Query.lean) relates flat leaf positions, authenticated paths, folded answers and final polynomial comparisons to the same sampled indices.

[`jagged_programs`](Claims/Programs.lean) connects the ordinary shard checks to both recursive callers. Within each shard, the [opening witness](Projects/Ziren/ZkmRecursionCircuit/Spec/Opening.lean) shares the zerocheck point, column data, commitment geometry and raw roots. [WHIR composition](Composition/Ziren/Whir.lean) connects the same roots, point and ordered batches to the round equations and terminal check. The [transcript proof](Claims/Transcript.lean) relates the extracted order of WHIR events to a host duplex execution on the same schedule. The [witness proof](Composition/Ziren/Transcript.lean) checks the order and number of reads from the flat folding array. The [caller proof](Composition/Ziren/Caller.lean) reads each schedule from the verifier configuration and one proof, derives its dimensions and starts from the state left by the preceding requests. The [encoding proof](Composition/Ziren/Encoded.lean) replays the challenger helpers with hinted limbs and bits over the quintic extension. The [child transcript](Composition/Ziren/Child.lean) derives those preceding requests from the same child, from its key to the samples before WHIR. The [stream proof](Composition/Ziren/Stream.lean) relates the proof read by the circuit to the host proof for an honest writer. A dishonest writer can supply other words, which only the later checks constrain. AIR and interaction evaluation remain open.

- [Key checks](Projects/Ziren/ZkmRecursionCircuit/Proofs/KeyPaths.lean) establish openings to the supplied root for aligned batches with Boolean directions and key comparisons enabled.
- [Compose](Projects/Ziren/ZkmRecursionCircuit/Proofs/Compose.lean) implements ordered segment composition for every list of child rows. It checks continuity, execution shard selection, digest updates and global accumulation. [Range proofs](Projects/Ziren/ZkmRecursionCircuit/Proofs/Bounds.lean) show that bounded child counts add exactly as natural numbers.
- [Completion](Projects/Ziren/ZkmRecursionCircuit/Proofs/AssertComplete.lean) holds exactly when the flag is zero or the flag is one and the checked row satisfies [`Complete`](Projects/Ziren/ZkmRecursionCircuit/Spec/Complete.lean). [All commit modes](Projects/Ziren/ZkmRecursionCircuit/Proofs/Callers.lean) preserve the flag.
- [Shrink](Projects/Ziren/ZkmRecursionCircuit/Proofs/Shrink.lean) requires the flag to be one and checks the child digest and optional key root. Statement mode retains 59 of the 248 slots and zeros the rest.

[`linked_programs`](Projects/Ziren/ZkmRecursionCircuit/Proofs/Programs.lean) relates a [Compose output](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/compress_jagged.rs#L675-L748) to a [Shrink input](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/wrap.rs#L539-L594). With aligned batches, key comparisons enabled, digest transport and binding of the two reduce encodings, it derives equality of the rows, completion of the segment and preservation of the statement. A root digest alone covers only 49 fields.

[Composition](Composition/Ziren/Tree.lean) proves that a certified tree of any finite depth preserves the ordered walk of its normalized fragments. The [root theorem](Composition/Ziren/Root.lean) carries the walk to the final public statement under the stated frontend and digest assumptions.

For a fixed program $P$, let $V_P(s)$ mean that a valid execution segment has public summary $s$. Let $J_P(\vec{s},t)$ describe the checks relating ordered child summaries to a parent summary. The target composition theorem is

```math
\left(\bigwedge_{i=1}^{n} V_P(s_i)\right) \land J_P(\vec{s},t)
\Longrightarrow V_P(t).
```

The base case requires VM and normalization proofs. The inductive step requires child verification under authorized keys, a semantic interpretation of segment summaries and preservation of the [builder constraints](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/programs.rs#L110-L140) through compilation.

Relating acceptance to a satisfying witness additionally requires a protocol soundness argument with explicit assumptions and an error bound.

## Reproduction

### Lean proofs

Install Git, Make, Python 3.12 or later and [elan](https://github.com/leanprover/elan). Run from the repository root. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and its dependencies.

```sh
make deps
make proof
```

`make deps` fetches the pinned packages, applies the [recorded patches](tools/lean437) that let aeneas and Plonky3-lean build on Lean v4.37.0, and downloads the Mathlib cache. Lean, Mathlib and CompPoly are the versions [ArkLib](https://github.com/Verified-zkEVM/ArkLib/tree/eb55e2540636e1741669f2ddd569c39522d15f03) pins, so both libraries can be imported together.

### Source and model checks

On Linux, install curl, rustup and the native build prerequisites for Ziren, including a C++20 compiler. The default settlement replay also requires [the pinned Forge build](Projects/BitVML2Contracts/README.md). The Rust tool versions follow the pinned [Plonky3-lean configuration](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/toolchain.toml).

```sh
rustup toolchain install nightly-2026-09-17 --profile minimal \
  --component rustc-dev --component llvm-tools --component rust-src \
  --target thumbv7em-none-eabi
export RUSTUP_TOOLCHAIN=nightly-2026-09-17
export PATH="$PWD/.work/tools/bin:$PATH"
cargo install --locked --root "$PWD/.work/tools" --git https://github.com/cryspen/hax \
  --rev 721d1a2710b1d7020a0b32de7291fe791885d215 cargo-hax
python3 tools/sources.py
(cd .work/projects/Ziren/zkm-prover && cargo hax tools install)
make check
make negative
```

- `make check-generated` checks the producers and review pins of the [generated files](tools/generated/README.md). Core Lean models remain in Git. The proof build needs no extraction toolchain.
- `make proof` builds the Lean libraries and checks the [claim registry](claims.toml), [axioms](tests/Audit.lean) and [status report](STATUS.md).
- `make check-composition` builds the [composition theorems](Claims/Composition.lean) and checks changes to child order and the final digest mode.
- `make check-ir` reproduces completion, Compose, the caller projections and the Shrink tail from [Builder traces](docs/recursion-ir.md). It also checks WHIR loop translation, challenger event order and the sizes and proof entries of each round, and the order of the shard transcript. It compares the order in which WHIR proofs are written and read. It exercises 62 mutations of the pinned Rust source, including changes to witness indexing.
- `make check-complete` builds the recursion claims, runs the [native assertion tests](Projects/Ziren/ZkmRecursionCircuit/extractor/tests/assert_complete.rs) and reproduces the recursion models from the pinned Ziren source. It requires the pinned Rust toolchain and no Hax installation.
- `make check-vm` checks [AddSub, register and immediate ALU, branch, product, division, Jump, memory and lookup relations and the 256-bit word precompiles](Projects/Ziren/ZkmCoreMachine/README.md), the [instruction step](Projects/Ziren/ZkmCoreMachine/Step/README.md), the [SYSCALL row and the State bus of a shard](Projects/Ziren/ZkmCoreMachine/Syscall/README.md), the [rows that receive a system call](Projects/Ziren/ZkmCoreMachine/Receivers/README.md) and [historical proof reuse](Projects/Ziren/ZkmCoreMachine/Legacy/README.md). It reads the hand-written ZirenDet library, snippets and scanner from the [vendored copy](Projects/Ziren/ZkmCoreMachine/ZirenDet/README.md) and checks that copy against its manifest and the pinned Ziren tree. Run `python3 Projects/Ziren/ZkmCoreMachine/test_vm_gate.py` to test failure propagation with an isolated, invalid input.
- `make check-vm-agreement` derives the [Picus relations of the row theorems](Projects/Ziren/ZkmCoreMachine/Agreement/README.md) of the instruction, system call and memory chips from the constraints and lookups that the verifiers evaluate. `make check-vm-agreement-all` covers all chips with constraints and `make check-vm-agreement-negative` requires changes of either export to be rejected.
- `make check-vm-isa` is a [test of the MIPS model](Projects/Ziren/ZkmCoreMachine/Isa/README.md) that the VM theorems refer to. It runs the generators of the pinned Ziren vector suite and lets the kernel evaluate the model on 770 programs and 2275 instruction words. It is part of `make check-vm` and proves nothing about other programs.
- `make check-vm-decode` checks the pinned lines and digests of the [decoder slice and the Program table model](Projects/Ziren/ZkmCoreMachine/Decode/README.md) and audits their theorems. It is part of `make check-vm`. `make check-vm-decode-negative` requires sixteen changes to break the named theorem, `make check-vm-decode-native` tests the extraction against the pinned executor on 13,026 words, and `make check-vm-decode-hax` reruns Hax.
- `make check` covers the VM, Lean claims, [BitVM](Projects/BitVMNode/BitvmGc/README.md), [Fleet](Projects/ZkmFleet/README.md) including App, composition, settlement and the contract proofs. It verifies [source pins](sources.json), runs [native tests](tests/native.rs), checks the Rust projections and compares 18 scalar declarations across three Plonky3 revisions.
- `make check-vm-determinism` runs the [55-chip Lean replay and axiom audit](Projects/Ziren/ZkmCoreMachine/Legacy/README.md#determinism-replay). Large chips need a high-memory host.
- `make check-vm-second` proves the [other 29 determinism and six selector statements](Projects/Ziren/ZkmCoreMachine/Legacy/Batch/second.md) of the pinned machine. `make check-vm-tables` removes the byte helper premises from the 32 first-batch claims that have them.
- `make check-all` also runs the determinism replay, native upstream suites, the TLC models, settlement fixtures, [Foundry and Halmos](Projects/BitVML2Contracts/README.md), recursion probes and negative controls. Install the component prerequisites first. Use `make -n check-all` to inspect the commands.
- `make check-bitcoin` records the [Bitcoin gadgets and translated tapes](docs/bitcoin-tape.md#reproduction) from the pinned Rust source and rejects 24 altered versions. It is part of `make check`.
- `make check-balance` builds the [lookup balance](docs/lookup-balance.md) claims and requires ten changes of the fingerprint, the signs and the bounds to break the named theorem.
- `make check-core-balance` extracts the [lookup shapes of the core machine](Projects/Ziren/ZkmCoreMachine/Balance/README.md) from the pinned Rust, compares eleven source texts of the model with their digests and requires seventeen changes of the model, the shapes and the probe output to be rejected.
- `make check-recursion-machine` regenerates the nine recursion chips, their preprocessed rows and the lowering of single operations from the pinned Rust. It also compiles a program with every accepted operation and the completion checks, and compares the [compiler model](docs/recursion-lowering.md) with the result. `make check-recursion-machine-negative` changes the chips, their compiler and the machine and requires the intended theorem or probe to fail. `make check-recursion-programs` extracts the whole Shrink and Compress programs, compares their pinned digests and replays the compiler model on them.
- `make check-folders` regenerates the constraint folding of the core and wrap machines and proves in the kernel that it is the native one for 49 chips of the core machine. `make check-folders-all` adds the 23 large chips and takes about 50 minutes of processor time.
- `make check-recursion-equations` extracts one Normalize and one Compress program and proves in the kernel that each [asserts the equations of the native verifier](docs/recursion-equations.md). `make check-recursion-equations-all` adds Shrink, Compress with two proofs and the Normalize program of an instruction shard. `make check-recursion-equations-negative` changes the verifier in ten places and the certificate in five and requires every change to be rejected.
- `make check-chip-sets` builds the recursion programs on dummy proofs and tests that each covers the chips, lookups and constraints of the native verifier, for every chip set of a core shard. It is part of `make check-all`.
- `make check-wrap-outer` runs the pinned constraint backend on a program with every accepted operation and on the packing of the public inputs, and compares the [backend model](docs/wrap-outer.md) with the result. `make check-wrap-outer-negative` changes the backend, the model and eleven statements and requires the intended theorem to fail.
- `make check-poseidon2-precompile` regenerates the [Poseidon2 precompile chip](Projects/Ziren/ZkmCoreMachine/Poseidon2/README.md) of the core machine from the pinned Rust and builds its claims. `make check-poseidon2-precompile-negative` changes the chip and the statements and requires the intended theorem to fail.
- `make check-hash-precompiles` regenerates the [SHA-256 and Keccak chips](Projects/Ziren/ZkmCoreMachine/Hash/README.md) of the core machine and a trace of them from the pinned Rust, compares the source of the byte table with its digest and builds their claims. `make check-hash-precompiles-sample` evaluates the premises of the claims on that trace in the kernel. `make check-hash-precompiles-negative` changes the chips, the definitions and the statements and requires the intended theorem to fail.
- `make check-imports` uses Lean’s header parser to enforce the dependency order from Lib through Projects and Composition to Claims.
- `make check-coverage` checks that all component `check.py` entries run by default and that the full suite reaches the native, upstream and negative scripts.
- `make check-bitvm` runs the [graph and timing checks](Projects/BitVMNode/BitvmGc/README.md#reproduction). Separate targets run upstream Rust tests and TLC.
- `make check-circuits` checks the [bitvm-node circuit models](Projects/BitVMNode/Circuits/README.md) against the pinned source and reruns their mutations. `make check-circuits-hax` reruns Hax where `cargo hax` is installed.
- `make check-operator-settlement` builds the [operator and Gateway verifier claims](Composition/BitVM/README.md#operator-proof) and checks the [assertion script](Projects/BitVMNode/Assert/README.md) and [Gateway inclusion](Projects/BitVML2Contracts/Spv/README.md) models against the pinned sources with their mutations.
- `make check-fleet` regenerates and audits [Fleet resource decisions](Projects/ZkmFleet/README.md#reproduction). Run `make check-fleet-app-native` for the App scheduler tests or `make check-fleet-native` for all native Fleet tests.
- `make negative` checks that each project's proof rejects a deliberate change in its extracted model.

After a reviewed source update, run `python3 tools/extract.py --write-projects` to refresh the generated modules. Inspect the diff and rerun `make check negative`. Run `make status` when the claim registry or source revisions change.

### Comparing proof interfaces

After `make proof`, run `python3 tools/interface.py before.tsv`. Rebuild after a change and run
`python3 tools/interface.py after.tsv --baseline before.tsv`. The comparison covers public theorem constants
reachable through `Claims`, including equation lemmas. It records Lean expression hashes under the pinned
compiler and transitive axiom sets. Standalone chip, App and contract suites have separate audits.
