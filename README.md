# Complexity classes in Lean 4

`P`, `NP`, polynomial-time many-one reductions, `NP`-hardness and `NP`-completeness, over an
explicit cost model, with a proposed generic hardness reduction and a formal obstruction to
its computability hypothesis.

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

The theory is **parametric over the model**.  `Complexity.Model` states what a model must
supply — five things — and everything above it is proved once, for all models at once.

| Module | Lines | Contents |
|---|---|---|
| `Complexity/Word` | 212 | words, languages, self-delimiting pairing, unary padding, polynomial bounds |
| `Complexity/Model` | 99 | **the interface**: programs as encodable data, `Halts` with a step bound, output determinism, monotonicity, composition, identity |
| `Complexity/Class` | 142 | `PolyTime`, `Decides`, `Computes`, `InP`, `InNP`, `≤ₚ`, `NPHard`, `NPComplete` — model-agnostic |
| `Complexity/GenNP` | 109 | bounded halting with a certificate; correctness of the proposed reduction |
| `Complexity/Machine` | 334 | the while-language: syntax, fuel-indexed semantics, `eraseProg` with its exact step count |
| `Complexity/Models/While` | 206 | the while-language as a `Model` |
| `Complexity/Models/Fun` | 351 | a first-order functional language as a `Model` |
| `Complexity/Models/Shallow` | 91 | **proof that no shallow embedding can be a `Model`** |
| `Complexity/Models/PartrecCost` | 78 | **proof that Mathlib's `evaln` fuel is not a step count** |

## Four candidate representations, tested rather than argued

| Representation | Verdict | Evidence |
|---|---|---|
| Shallow: programs *are* Lean functions, cost in a writer monad | **impossible** | `no_shallow_model`: `Model.encode` forces `Countable Program`; the function space is not. Proved via Cantor. |
| Mathlib `Nat.Partrec.Code` + `evaln` | **inadequate as a cost model** | `evaln_left_iter`: iterating `left` any number of times fits in fuel `n+1`, because `evaln (k+1) (comp cf cg)` passes `k+1` to *both* subcalls. Unbounded work, fixed budget. |
| Structured while-language over a store | **works** | `whileModel`, 206 lines on top of the machine |
| First-order functional, deep | **works, and more cheaply** | `funModel`, 351 lines including its own syntax and semantics |

The shallow result is stated for an arbitrary *injection* of the function space into a model's
programs, so it rules out anything at least as plentiful — not only the literal shallow
embedding. It is the sharp form of "verifying one algorithm's complexity and doing complexity
theory have incompatible requirements".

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

**`Halts` bounds the step count, it does not fix it.** With an exact count, `halts_seq` cannot
produce a uniform bound: a program may take different numbers of steps depending on what it
finds in the certificate position, so the cost of `q` after `p` depends on `p`'s leftovers.
An upper bound composes; an exact count does not. Found by building the *second* model, not
the first — and it made `polyReducible_trans` three lines instead of a dozen.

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

The definitions, conditional theorems and model comparisons above are proved without
`sorry`. The correctness theorem `mem_genNP_iff` is unconditional, but the proposed
hardness theorem takes `ReductionsComputable` as a hypothesis. That hypothesis is
**false for every `Model` as defined here**, not just missing a program library.

`PolyTime` requires a bound to be monotone and dominated by a polynomial; it does
not require the bound itself to be computable. For any set of natural numbers
`S`, the exact cutoff `q(n) = n + 1[n ∈ S]` satisfies `n ≤ q(n) ≤ n + 1` and is
monotone. Even with the verifier and time budget fixed, the output of the proposed
`GenNP` reduction on a unary input of length `n` contains `unary (q(n))`.
This recovers membership in `S`. If every such reduction had a program, the
powerset of the natural numbers would inject into the countable type of programs.
The formal obstruction is in [`Complexity/GenNP/Obstruction.lean`](Complexity/GenNP/Obstruction.lean).

The exact witness cutoff also occurs in `InNP`. In a model with a polynomial-time
verifier for `x.length < w.length`, the same choice of cutoff puts every language
of the form `{x | x.length ∈ S}` in `InNP`. Deterministic programs can reduce
only countably many languages to any fixed target, so no language is `NPHard`
under this definition in such a model. The existing while-language has such a
verifier. This is about the current definitions in this repository, not about
the standard complexity classes.

## Next

1. Restrict the **exact certificate cutoff** to an efficiently representable and computable
   family, such as
   polynomial expressions with natural coefficients, or make the verifier
   enforce the cutoff. Separate this from an upper bound on running time:
   enlarging an exact witness cutoff can change the language.
2. For these explicit budgets, formalize a small program library (copy, concatenate,
   double, unary padding) and prove the chosen reduction map computable in the
   chosen model. A self-interpreter with polynomial overhead would still be needed
   for a `GenNP ∈ NP` result.
3. Derive `Computes.out_len` from the time bound where the model supports it, and
   investigate extraction of programs and cost proofs from Lean definitions.
4. Cook–Levin, if a concrete `SAT` is wanted.

## License

Apache 2.0.
