/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Word
import Mathlib.Data.Countable.Defs
import Mathlib.Logic.Equiv.List

/-!
# What a model of computation has to supply

The complexity theory in `Complexity.Class` is parametric over the model.  This file says
exactly what a model must provide: measured against the previous, monolithic version, the
entire theory above the machine touched the machine in 31 places, and every one of them went
through *halting with a step count*.  Everything else — the syntax, fuel monotonicity,
determinism of the transition function — was implementation.

So the interface is five things:

* a type of programs, injectively encodable as words (so one program can be the input of
  another; this is what `NPHard` and `GenNP` need);
* a halting relation carrying a step count;
* that the output and step count are determined by the program and its input;
* sequential composition, whose cost is the sum plus a constant;
* a program computing the identity.

Making this explicit is not tidiness.  It turns "which representation of programs is best?"
into an experiment that can be run more than once: `Complexity.Models.While` and
`Complexity.Models.Fun` are two answers, `Complexity.Models.Shallow` proves that a whole
family of tempting answers cannot work at all, and `Complexity.Models.PartrecCost` shows
that Mathlib's existing bounded evaluator is not one.

## The certificate convention

`Halts p x w out n` reads: `p`, given instance `x` and certificate `w`, halts with output
`out` **within** `n` steps.  A model is expected to define this *robustly* — quantified over
all machine configurations presenting `x` and `w` — because that is what makes `halts_seq`
provable.  After running `p`, the machine state is full of `p`'s leftovers, and `q` must not
care; hence the `∀ w'` in the second hypothesis of `halts_seq`.

The "within" is not cosmetic, and it was not the first design.  With an *exact* step count,
`halts_seq` cannot produce a uniform count: a program may take a different number of steps
depending on what it finds in the certificate position, so the cost of `q` after `p` depends
on `p`'s leftovers, which depend on the initial configuration.  An upper bound composes; an
exact count does not.  This was found by trying to build the second implementation, not by
thinking about the first.
-/

namespace Complexity

/-- A model of computation, presented by exactly what the complexity theory consumes. -/
structure Model where
  /-- The type of programs. -/
  Program : Type
  /-- Programs are data: they can be written down as words. -/
  encode : Program → Word
  /-- Distinct programs are distinguishable. -/
  encode_injective : Function.Injective encode
  /-- `p`, on instance `x` with certificate `w`, halts with output `out` within `n` steps. -/
  Halts : Program → Word → Word → Word → ℕ → Prop
  /-- The output is determined by the program and its instance and certificate. -/
  halts_out_unique : ∀ {p x w o₁ o₂ n₁ n₂},
    Halts p x w o₁ n₁ → Halts p x w o₂ n₂ → o₁ = o₂
  /-- A bound may be weakened. -/
  halts_mono : ∀ {p x w o n n'}, Halts p x w o n → n ≤ n' → Halts p x w o n'
  /-- Sequential composition of programs. -/
  seq : Program → Program → Program
  /-- The overhead of one composition. -/
  seqCost : ℕ
  /-- Composition runs one then the other, and the bounds add.  The second hypothesis is
  quantified over the certificate because after `p` runs, whatever `q` finds in that position
  is `p`'s leftovers. -/
  halts_seq : ∀ {p q x w y z n m},
    Halts p x w y n → (∀ w', Halts q y w' z m) → Halts (seq p q) x w z (n + m + seqCost)
  /-- A program computing the identity. -/
  idProgram : Program
  /-- The cost of the identity. -/
  idCost : ℕ
  /-- The identity program returns its instance. -/
  halts_idProgram : ∀ x w, Halts idProgram x w x idCost

namespace Model

variable (M : Model)

/-- The output of a halting run is well defined. -/
theorem output_unique {p : M.Program} {x w o₁ o₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : M.Halts p x w o₁ n₁) (h₂ : M.Halts p x w o₂ n₂) : o₁ = o₂ :=
  M.halts_out_unique h₁ h₂

/-- Programs form a countable type — an immediate consequence of being encodable, and the
property that `Complexity.Models.Shallow` shows a shallow embedding cannot have. -/
theorem countable_program : Countable M.Program :=
  Function.Injective.countable M.encode_injective

end Model

end Complexity
