/-
Copyright (c) 2026 complexity-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: complexity-lean contributors
-/
import Complexity.Class

/-!
# Monotone linear budgets can encode arbitrary sets

`PolyTime` constrains the growth of a bound, not the ability to compute it. The
following family stores one membership bit per input length, while staying
between the identity and its successor.
-/

namespace Complexity

open scoped Classical in
/-- A length budget with one extra unit exactly on the lengths in `S`. -/
noncomputable def setBudget (S : Set ℕ) (n : ℕ) : ℕ :=
  n + if n ∈ S then 1 else 0

theorem le_setBudget (S : Set ℕ) (n : ℕ) : n ≤ setBudget S n :=
  Nat.le_add_right _ _

theorem setBudget_le (S : Set ℕ) (n : ℕ) : setBudget S n ≤ n + 1 := by
  unfold setBudget
  split <;> simp

theorem setBudget_mono (S : Set ℕ) : Monotone (setBudget S) := by
  intro m n h
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (setBudget_le S m).trans ((Nat.succ_le_of_lt hlt).trans (le_setBudget S n))

theorem setBudget_polyTime (S : Set ℕ) : PolyTime (setBudget S) :=
  ⟨(polyTime_id_add 1).poly.mono (setBudget_le S), setBudget_mono S⟩

theorem setBudget_eq_succ_iff (S : Set ℕ) (n : ℕ) : setBudget S n = n + 1 ↔ n ∈ S := by
  by_cases h : n ∈ S <;> simp [setBudget, h]

theorem setBudget_succ_le_iff (S : Set ℕ) (n : ℕ) : n + 1 ≤ setBudget S n ↔ n ∈ S := by
  rw [← setBudget_eq_succ_iff]
  exact ⟨fun h => le_antisymm (setBudget_le S n) h, fun h => h.ge⟩

theorem setBudget_injective : Function.Injective setBudget := by
  intro S T h
  ext n
  rw [← setBudget_eq_succ_iff, ← setBudget_eq_succ_iff, h]

end Complexity
