# Complexity classes in Lean 4

`P`, `NP`, polynomial-time many-one reductions, `NP`-hardness and `NP`-completeness, over an
explicit cost model — plus a generic `NP`-hard problem so the vocabulary is not vacuous.

Mathlib has none of this. It has Turing machines, `Partrec`, and `Encodable`, but no
complexity class, no `P`, no `NP`, no polynomial-time reduction, and no SAT. The one
time-bounded predicate it does have, `Turing.TM2ComputableInPolyTime`, applies to total
functions rather than decision problems, and is not known to compose — its composition lemma
is an open `proof_wanted` in Mathlib itself.

Lean 4.32.2, Mathlib v4.32.2. `lake build`.

## Why not Turing machines

The two existing Cook–Levin formalizations differ by a factor of three in size, and the
difference is almost entirely the machine model.

| | Isabelle (Balbach, AFP 2023) | Coq (Gäher–Kunze, ITP 2021) |
|---|---|---|
| **P, NP, ≤ₚ, NP-hard, NP-complete** | **702** (`NP.thy`) | **992** |
| A seed NP-complete problem | — | **273** (`GenNP`) |
| Machine → tableau → SAT | ~50,000 | ~11,000 |
| Reused machine libraries | (included) | 34,000+ |
| **Total** | **56,514** | ~16,500 new |

The complexity-class layer is ~1,000 lines in both. Everything else is the cost of connecting
those definitions to a concrete machine — Isabelle's `Arithmetic.thy` is 6,496 lines of doing
arithmetic *on a Turing machine*. Coq is three times smaller because they work in a
λ-calculus with an extraction framework that derives code and time bounds from Coq functions
automatically.

So the model here is chosen for **compositionality**: a structured while-language over a store
of binary words, with a fuel-indexed big-step semantics returning a step count. `seq` adds
step counts (`steps_seq`), so a program built from parts costs the sum of its parts — no label
arithmetic, no simulation lemmas.

## Layout

| Module | Contents |
|---|---|
| `Complexity/Word` | words, languages, self-delimiting pairing, unary padding, polynomial bounds |
| `Complexity/Machine` | the cost model: syntax, fuel-indexed semantics, fuel monotonicity, determinism, and `eraseProg` — the first program, with its exact step count |
| `Complexity/Computable` | `PolyTime`, `Halts`, `Decides`, `Computes`, `InP`, `InNP`, `≤ₚ`, `NPHard`, `NPComplete` |
| `Complexity/GenNP` | bounded halting with a certificate, and the correctness of its hardness reduction |

## Design decisions

**The calling convention.** Input is register `0`, certificate register `1`, output
register `0`, acceptance is a nonempty output — and a program must behave correctly *from an
arbitrary initial store*. That last clause is load-bearing: it says a program may not assume
its scratch registers start empty. Any compiled program satisfies it, and it makes
composition free — after running `p` the store is full of `p`'s leftovers and `q` must not
care. The alternative is a syntactic frame rule (a "registers used" analysis plus an
agreement lemma), which is ~150 lines and buys nothing else.

**Instance and certificate in separate registers.** A single-word input would force every
verifier to begin by splitting a paired word, which needs a concrete program and a timing
proof before anything at all can be stated.

**`NP` by verifiers, not nondeterministic machines.** It needs no extra semantics, and it is
the form every downstream reduction actually consumes. `P ⊆ NP` is then two lines.

**Two budgets in `GenNP`.** An instance carries a certificate-length bound *and* a time bound.
Collapsing them breaks the theorem: the forward direction wants the budget large enough for
the verifier to finish, the backward direction wants the certificate bound tight enough to
transport back to `L`. A single budget cannot do both. This was caught by writing the proof.

## Fidelity: what `P` means here

This is a bespoke model, so `InP` means "in P with respect to this model". Relating it to
Turing machines is the invariance thesis — a separate, substantial theorem, proved for the
λ-calculus by Forster–Kunze–Roth and used by the Coq development as a citation rather than
re-derived. It is **not** proved here and **not** assumed anywhere. Every theorem in this
repository is a theorem about this model.

## Two things writing the proofs caught

**A single budget in `GenNP` breaks the theorem.** The forward direction wants the budget
large (big enough for the verifier to finish, which may far exceed the certificate length);
the backward direction wants it tight (a certificate found in the `GenNP` instance must be
short enough to serve as a certificate for `L`). Hence two unary budgets, with the
certificate bound transported *unchanged*.

**The model was crippled as first designed.** With only `isNil` and `headTrue` as tests,
`loop` can express "while empty" and "while the head is `1`" — but not "while nonempty",
which is the fundamental loop. Nothing that consumes its input is writable. Found by trying
to write the first program; fixed by adding `notNil`. `eraseProg` is that first program, and
it is in the repository as a regression test on the model: it empties a register in exactly
`2|w| + 1` steps and touches nothing else.

## Status

Everything above is proved, `sorry`-free, with only `propext`, `Classical.choice` and
`Quot.sound`. One obligation is carried explicitly rather than hidden:

`Complexity.ReductionsComputable` — that each `GenNP` reduction map is computable in
polynomial time. The map pads its input with `1ⁿ` and pairs it with a constant, so this is
plumbing, not mathematics; but discharging it needs concrete programs for *pad*, *double* and
*concatenate*, and without an extraction tactic each is a hand-written loop with an invariant
and a step count. `genNP_hard` takes it as a hypothesis. The *mathematical* content —
`mem_genNP_iff`, that the reduction is correct — is unconditional.

## Next

1. **A small program library**: constant output, copy, concatenate, double, unary padding —
   with timing proofs, in the style of `eraseProg`. Discharges `ReductionsComputable`, and
   makes `GenNP` unconditionally `NP`-complete once `GenNP ∈ NP` is added (which needs a
   self-interpreter with polynomial overhead — the one genuinely non-routine item).
2. **An extraction tactic**: derive a `Stmt` and a polynomial step bound from a Lean function
   definition. This is the force multiplier — it is why the Coq development is a third the
   size of the Isabelle one — and it should come before any further reductions are written by
   hand.
3. Derive `Computes.out_len` from the time bound (a register grows by at most the number of
   `cons` nodes per step, a constant of the program) rather than bundling it.
4. Cook–Levin, if a concrete `SAT` is wanted. Not needed for CSP-dichotomy hardness, which
   only requires `3-SAT ≤ₚ CSP(Γ)`.

## License

Apache 2.0.
