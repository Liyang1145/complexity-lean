/-
Copyright (c) 2026 complexity-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: complexity-lean contributors
-/
import Complexity.GenNP.BudgetSemantics
import Complexity.Models.WhileLength

/-!
# The budget obstruction in the while model

The while-language can compare the lengths of the instance and the witness.
The arbitrary exact witness cutoff can therefore encode any set of lengths.
This exhibits the issue in an existing concrete model, without postulating
an interpreter or any extra model operation.
-/

namespace Complexity.Models

/-- With the current exact-cutoff definition of `InNP`, no target language is
`NPHard` in the while model. This does not concern the standard class NP. -/
theorem whileModel_not_npHard (B : Lang) : ¬ NPHard whileModel B :=
  BudgetSemantics.not_npHard whileModel
    ⟨longerProg, _, longerProg_time, longerProg_decides⟩ B

/-- Consequently the current definition of `NPComplete` has no instances in
the while model. -/
theorem whileModel_not_npComplete (B : Lang) : ¬ NPComplete whileModel B :=
  fun h => whileModel_not_npHard B h.hard

end Complexity.Models
