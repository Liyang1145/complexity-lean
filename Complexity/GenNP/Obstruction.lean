/-
Copyright (c) 2026 complexity-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: complexity-lean contributors
-/
import Complexity.GenNP
import Complexity.GenNP.Bounds
import Mathlib.Logic.Function.Basic

/-!
# The certificate budget need not be computable

The predicate `PolyTime` bounds growth but does not require an algorithm.
Even if the verifier and time budget may depend on the certificate budget,
the latter can still encode an arbitrary subset of the natural numbers.
This obstructs the premise of `genNP_hard`, not `mem_genNP_iff`.
-/

namespace Complexity

variable (M : Model)

/-- A program writing reduction instances on unary inputs determines the set
encoded by the certificate budget, regardless of the other fields. -/
theorem genReduction_assignment_injective (f : Set ℕ → M.Program)
    (runs : ∀ S, ∃ (p : M.Program) (T : ℕ → ℕ), ∀ n, ∃ t,
      M.Halts (f S) (unary n) [] (genReduction M p (setBudget S) T (unary n)) t) :
    Function.Injective f := by
  intro A B h
  apply setBudget_injective
  funext n
  obtain ⟨_, _, ha⟩ := runs A
  obtain ⟨_, _, hb⟩ := runs B
  rw [h] at ha
  have hout := M.halts_out_unique (ha n).choose_spec (hb n).choose_spec
  have hq := unary_injective (pair_left_inj (pair_right_inj (pair_right_inj hout)))
  simpa only [length_unary] using hq

/-- One monotone certificate budget between `n` and `n + 1` defeats every
verifier and time budget, even on unary inputs with empty certificate register
and with no limit on the reduction program's running time. -/
theorem exists_uncomputable_genReduction :
    ∃ q : ℕ → ℕ, PolyTime q ∧ (∀ n, n ≤ q n ∧ q n ≤ n + 1) ∧
      ∀ (p : M.Program) (T : ℕ → ℕ), ¬ ∃ r : M.Program, ∀ n, ∃ t,
        M.Halts r (unary n) [] (genReduction M p q T (unary n)) t := by
  have h : ¬ ∀ S : Set ℕ, ∃ (r p : M.Program) (T : ℕ → ℕ), ∀ n, ∃ t,
      M.Halts r (unary n) [] (genReduction M p (setBudget S) T (unary n)) t := by
    intro hall
    have : Countable M.Program := M.countable_program
    obtain ⟨code, hcode⟩ := exists_injective_nat M.Program
    let f := fun S => (hall S).choose
    have hf := genReduction_assignment_injective M f (fun S => (hall S).choose_spec)
    exact Function.cantor_injective (code ∘ f) (hcode.comp hf)
  obtain ⟨S, hS⟩ := not_forall.mp h
  refine ⟨setBudget S, setBudget_polyTime S, fun n => ⟨le_setBudget S n, setBudget_le S n⟩, ?_⟩
  rintro p T ⟨r, hr⟩
  exact hS ⟨r, p, T, hr⟩

/-- No model satisfies the unrestricted reduction-computability hypothesis. -/
theorem not_reductionsComputable : ¬ ReductionsComputable M := by
  intro H
  obtain ⟨q, hq, _, h⟩ := exists_uncomputable_genReduction M
  obtain ⟨r, _, _, hr⟩ := H M.idProgram q (fun _ => 0) hq (polyTime_const 0)
  exact h M.idProgram (fun _ => 0) ⟨r, fun n => ⟨_, hr.runs (unary n) []⟩⟩

end Complexity
