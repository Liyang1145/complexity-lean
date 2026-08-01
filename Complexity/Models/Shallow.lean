/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Model
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Function.Basic

/-!
# The shallow embedding cannot be a model

The most attractive way to describe a program in a proof assistant is not to describe it at
all: take the programs to *be* the functions of the ambient language, and track cost in a
writer monad, `Cost α := α × ℕ`.  Composition is then free, no syntax has to be defined, no
evaluator, no fuel, no substitution lemmas — and program construction needs no extraction
tactic, because you simply write Lean.

It cannot work, and the reason is not a matter of taste or of missing effort.  This file
proves it.

The obstruction is that complexity theory needs programs to be **data**.  `NPHard` quantifies
over all problems in `NP`; `GenNP` takes a program as part of its input; any universal machine
consumes an encoded program.  `Model.encode` is therefore part of the interface, and it forces
`Model.Program` to be countable.  The function space is not.

## What this rules out

Not merely `Program := Word → Word`.  `no_shallow_model` is stated for an arbitrary
*injection* of the function space into a model's programs, so it also rules out any model
whose programs happen to be at least as plentiful — for instance one carrying a Lean function
alongside a syntactic part, or a subtype of functions cut out by a `Prop`-valued predicate
(which does not reduce the cardinality below the continuum unless the predicate is very
strong).

## What it does not rule out

Verifying that one *specific* algorithm runs in polynomial time.  For that the cost monad is
excellent, and the theory here is simply not what one wants.  The two activities look similar
and have incompatible requirements; this is the sharp statement of the difference.
-/

namespace Complexity
namespace Models

open Function

open scoped Classical in
/-- The function space on words is uncountable.  `Set Word` embeds into it by indicator, and
`Set Word` does not inject into `Word`, which is countable. -/
theorem not_countable_word_fun : ¬ Countable (Word → Word) := by
  intro hc
  -- Indicators embed the powerset into the function space.
  have hind : Injective
      (fun (S : Set Word) => fun v => if v ∈ S then [true] else ([] : Word)) := by
    intro S T hST
    ext v
    have h : (if v ∈ S then [true] else ([] : Word))
        = (if v ∈ T then [true] else ([] : Word)) := congrFun hST v
    by_cases hv : v ∈ S
    · by_cases hw : v ∈ T
      · simp [hv, hw]
      · rw [if_pos hv, if_neg hw] at h; exact absurd h (by simp)
    · by_cases hw : v ∈ T
      · rw [if_neg hv, if_pos hw] at h; exact absurd h (by simp)
      · simp [hv, hw]
  have hSet : Countable (Set Word) := hind.countable
  -- A countable type injects into `ℕ`, and `ℕ` injects into `Word` by unary padding.
  obtain ⟨f, hf⟩ := exists_injective_nat (Set Word)
  exact cantor_injective (fun S => unary (f S)) (unary_injective.comp hf)

/-- **No model of computation can take Lean functions as its programs.**

Stated for an arbitrary injection, so it rules out every model whose programs are at least as
plentiful as the function space — not only the literal shallow embedding. -/
theorem no_shallow_model (M : Model) (e : (Word → Word) → M.Program) (he : Injective e) :
    False := by
  haveI : Countable M.Program := M.countable_program
  exact not_countable_word_fun he.countable

/-- The same for the powerset, which is the form the obstruction usually takes in practice:
a "program" that carries an arbitrary predicate cannot be encoded. -/
theorem no_powerset_model (M : Model) (e : Set Word → M.Program) (he : Injective e) :
    False := by
  haveI : Countable M.Program := M.countable_program
  haveI : Countable (Set Word) := he.countable
  obtain ⟨f, hf⟩ := exists_injective_nat (Set Word)
  exact cantor_injective (fun S => unary (f S)) (unary_injective.comp hf)

end Models
end Complexity
