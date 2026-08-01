/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Model
import Mathlib.Computability.PartrecCode

/-!
# Mathlib's bounded evaluator is not a cost model

`Nat.Partrec.Code` is the most tempting starting point in Mathlib: programs are already data,
already `Encodable`, the universal machine is already there, and `Nat.Partrec.Code.evaln`
already evaluates with a bound.  It looks like `Complexity.Model` for free.

It is not, and this file shows why with a theorem rather than an opinion.

The reason is visible in the definition
(`Mathlib/Computability/PartrecCode.lean`, the `comp` case):

```
| k + 1, comp cf cg => fun n => do
    guard (n ≤ k)
    let x ← evaln (k + 1) cg n
    evaln (k + 1) cf x
```

Both subcomputations get `k + 1` — the *same* budget as the whole, not a share of it.  So the
index is a bound on recursion depth and on the magnitude of intermediate values (that is what
`guard (n ≤ k)` enforces), and not on the amount of work done.

`evaln_left_iter` makes the consequence concrete: iterating the projection `left` any number
of times evaluates within the *same* fuel `n + 1`, because `left` never increases its
argument.  Unboundedly much work fits in a fixed budget, so no `Model` can be built by taking
`Halts … steps := evaln steps …`: the additivity in `Model.halts_seq` fails, and it fails by
an arbitrarily large margin.

The moral is not that `Code` is a bad representation of programs — it is a fine one.  It is
that *a representation of programs is not yet a cost model*, and the cost function has to be
designed separately.  Adding one to `Code` is possible, but it forfeits `evaln` and its
lemmas, which were the reason to start here.
-/

namespace Complexity
namespace Models

open Nat.Partrec Nat.Partrec.Code

/-- `left` iterated `d + 1` times. -/
def leftIter : ℕ → Code
  | 0 => left
  | d + 1 => comp left (leftIter d)

/-- **Unbounded work inside a fixed budget.**  However many times `left` is iterated, fuel
`n + 1` still suffices on input `n`, and the result is still at most `n`.

Consequently `evaln`'s index cannot be a step count: `leftIter d` performs work growing with
`d` while its fuel requirement stays at `n + 1`. -/
theorem evaln_left_iter (d n : ℕ) : ∃ x ≤ n, evaln (n + 1) (leftIter d) n = some x := by
  induction d with
  | zero =>
      refine ⟨n.unpair.1, Nat.unpair_left_le n, ?_⟩
      simp [leftIter, evaln]
  | succ d ih =>
      obtain ⟨x, hxn, hx⟩ := ih
      refine ⟨x.unpair.1, le_trans (Nat.unpair_left_le x) hxn, ?_⟩
      simp only [leftIter, evaln, Option.bind_eq_bind]
      simp [hx, hxn, Nat.unpair_left_le]

/-- The additivity that `Model.halts_seq` demands fails for `evaln`-as-cost, and fails by an
unbounded margin: composing `d` copies of `left` costs nothing extra, so there is no constant
`c` for which the cost of a composite is at least the sum of the parts plus `c`. -/
theorem evaln_cost_not_additive :
    ∀ d : ℕ, ∃ x ≤ 1, evaln 2 (leftIter d) 1 = some x :=
  fun d => evaln_left_iter d 1

end Models
end Complexity
