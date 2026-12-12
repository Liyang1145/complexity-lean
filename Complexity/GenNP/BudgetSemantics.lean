/-
Copyright (c) 2026 complexity-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: complexity-lean contributors
-/
import Complexity.GenNP.Bounds
import Mathlib.Logic.Function.Basic

/-!
# The exact certificate budget can encode a language

This is a consequence of the current definition of `InNP`, not of the standard
complexity class. A single verifier that accepts exactly when a certificate is longer
than the input suffices. No universal simulation or particular `GenNP` encoding is needed.
-/

namespace Complexity.BudgetSemantics

/-- The language that asks whether the input length belongs to `S`. -/
def lengthLanguage (S : Set ℕ) : Lang := {x | x.length ∈ S}

theorem lengthLanguage_injective : Function.Injective lengthLanguage := by
  intro S T h
  ext n
  have he : unary n ∈ lengthLanguage S ↔ unary n ∈ lengthLanguage T := by rw [h]
  simpa [lengthLanguage] using he

variable (M : Model)

/-- The only extra hypothesis on the model: one fixed, polynomial-time comparison. -/
def HasLengthVerifier : Prop :=
  ∃ (p : M.Program) (t : ℕ → ℕ), PolyTime t ∧ Decides₂ M p (fun x w => x.length < w.length) t

/-- All length languages share this verifier. Only the exact certificate cap varies. -/
theorem inNP_lengthLanguage (h : HasLengthVerifier M) (S : Set ℕ) :
    InNP M (lengthLanguage S) := by
  obtain ⟨p, t, ht, hp⟩ := h
  refine ⟨fun x w => x.length < w.length, p, t, setBudget S, ht, setBudget_polyTime S, hp, ?_⟩
  intro x
  change x.length ∈ S ↔ ∃ w : Word, w.length ≤ setBudget S x.length ∧ x.length < w.length
  rw [← setBudget_succ_le_iff]
  constructor
  · intro hx
    exact ⟨unary (x.length + 1), by simpa using hx, by simp⟩
  · rintro ⟨w, hw, hlt⟩
    exact (Nat.succ_le_of_lt hlt).trans hw

/-- The arbitrary set is recoverable by testing unary inputs. -/
theorem uncountable_inNP (h : HasLengthVerifier M) : Uncountable {L : Lang // InNP M L} := by
  have : Uncountable (Set ℕ) := by
    constructor
    intro hc
    obtain ⟨f, hf⟩ := exists_injective_nat (Set ℕ)
    exact Function.cantor_injective f hf
  let f : Set ℕ → {L : Lang // InNP M L} := fun S =>
    ⟨lengthLanguage S, inNP_lengthLanguage M h S⟩
  have hf : Function.Injective f := fun _ _ e => lengthLanguage_injective (congrArg Subtype.val e)
  exact hf.uncountable

/-- Fix a target. A reduction program determines its source language: on the empty
certificate its unique output decides which inputs map into the target. Neither the
choice of a run-time bound nor the choice of a function witness adds any languages. -/
theorem countable_reducible (B : Lang) : Countable {A : Lang // PolyReducible M A B} := by
  have := M.countable_program
  have rep (A : {L : Lang // PolyReducible M L B}) :
      ∃ p : M.Program, ∀ x : Word, x ∈ A.val ↔ ∃ o n, M.Halts p x [] o n ∧ o ∈ B := by
    obtain ⟨g, p, t, _, hp, hg⟩ := A.property
    refine ⟨p, fun x => (hg x).trans ?_⟩
    constructor
    · exact fun hx => ⟨g x, t x.length, hp.runs x [], hx⟩
    · rintro ⟨o, n, ho, hB⟩
      exact (M.halts_out_unique ho (hp.runs x [])) ▸ hB
  apply Function.Injective.countable (f := fun A => (rep A).choose)
  intro A C e
  change (rep A).choose = (rep C).choose at e
  apply Subtype.ext
  ext x
  rw [(rep A).choose_spec, (rep C).choose_spec, e]

/-- Under the comparison hypothesis, no fixed target can receive all these reductions. -/
theorem not_npHard (h : HasLengthVerifier M) (B : Lang) : ¬ NPHard M B := by
  intro hard
  have := countable_reducible M B
  exact (uncountable_inNP M h).not_countable
    (Subtype.map_injective (p := InNP M) (q := fun A => PolyReducible M A B)
      hard Function.injective_id).countable

end Complexity.BudgetSemantics
