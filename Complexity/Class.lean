/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Model

/-!
# Complexity classes, over an arbitrary model

`P`, `NP`, polynomial-time many-one reductions, `NP`-hardness and `NP`-completeness — all
parametric in a `Complexity.Model`.

Nothing here mentions syntax, fuel, stores or tapes.  That is the point: it makes "which
representation of programs is best?" an experiment rather than a commitment, and it means the
comparison between candidate models is a comparison of *implementations of one interface*
rather than of four separate developments.
-/

namespace Complexity

variable (M : Model)

/-- A time bound: polynomially bounded and monotone.  Monotonicity is not a restriction —
any bound can be replaced by its running maximum — and it is what makes bounds compose. -/
structure PolyTime (t : ℕ → ℕ) : Prop where
  /-- Bounded by a polynomial. -/
  poly : IsPolyBounded t
  /-- Nondecreasing. -/
  mono : Monotone t

namespace PolyTime
variable {t u : ℕ → ℕ}

theorem add (ht : PolyTime t) (hu : PolyTime u) : PolyTime (fun n => t n + u n) :=
  ⟨ht.poly.add hu.poly, fun _ _ h => Nat.add_le_add (ht.mono h) (hu.mono h)⟩

theorem addConst (ht : PolyTime t) (c : ℕ) : PolyTime (fun n => t n + c) :=
  ⟨ht.poly.add (isPolyBounded_const c), fun _ _ h => Nat.add_le_add_right (ht.mono h) c⟩

theorem comp (ht : PolyTime t) (hu : PolyTime u) : PolyTime (fun n => u (t n)) :=
  ⟨ht.poly.comp hu.poly hu.mono, fun _ _ h => hu.mono (ht.mono h)⟩

end PolyTime

theorem polyTime_const (c : ℕ) : PolyTime (fun _ => c) :=
  ⟨isPolyBounded_const c, fun _ _ _ => le_rfl⟩

theorem polyTime_id_add (c : ℕ) : PolyTime (fun n => n + c) :=
  ⟨isPolyBounded_id.add (isPolyBounded_const c), fun _ _ h => Nat.add_le_add_right h c⟩

/-! ### Deciding and computing -/

/-- `p` decides `L` in time `t` of the instance length. -/
def Decides (p : M.Program) (L : Lang) (t : ℕ → ℕ) : Prop :=
  ∀ x w : Word, ∃ out, M.Halts p x w out (t x.length) ∧ (x ∈ L ↔ out ≠ [])

/-- `p` decides the two-argument relation `R` in time `t` of the combined length. -/
def Decides₂ (p : M.Program) (R : Word → Word → Prop) (t : ℕ → ℕ) : Prop :=
  ∀ x w : Word, ∃ out, M.Halts p x w out (t (x.length + w.length)) ∧ (R x w ↔ out ≠ [])

/-- `p` computes the word function `g` in time `t`.

The output-length bound is bundled in.  In a reasonable model it is derivable from the time
bound, but bundling it keeps `polyReducible_trans` independent of that argument and, more to
the point here, independent of the model. -/
structure Computes (p : M.Program) (g : Word → Word) (t : ℕ → ℕ) : Prop where
  /-- Halts with the right answer, fast enough, whatever the certificate register holds. -/
  runs : ∀ x w : Word, M.Halts p x w (g x) (t x.length)
  /-- The output is no longer than the time bound. -/
  out_len : ∀ x : Word, (g x).length ≤ t x.length

/-! ### The classes -/

/-- `L ∈ P` for this model. -/
def InP (L : Lang) : Prop := ∃ (p : M.Program) (t : ℕ → ℕ), PolyTime t ∧ Decides M p L t

/-- The verifier predicate used in this development. The running time is
upper bounded, but the exact certificate cutoff is an arbitrary function
satisfying `PolyTime`. Without a computability restriction on this cutoff,
the predicate need not coincide with the standard verifier class. -/
def InNP (L : Lang) : Prop :=
  ∃ (R : Word → Word → Prop) (p : M.Program) (t q : ℕ → ℕ),
    PolyTime t ∧ PolyTime q ∧ Decides₂ M p R t ∧
    ∀ x : Word, x ∈ L ↔ ∃ w : Word, w.length ≤ q x.length ∧ R x w

/-- `P ⊆ NP`.  The verifier is the decider, ignoring its certificate — legitimate because
`Decides` quantifies over the certificate. -/
theorem inNP_of_inP {L : Lang} (h : InP M L) : InNP M L := by
  obtain ⟨p, t, ht, hdec⟩ := h
  refine ⟨fun x _ => x ∈ L, p, t, fun _ => 0, ht, polyTime_const 0, ?_, ?_⟩
  · intro x w
    obtain ⟨out, hhalt, hiff⟩ := hdec x w
    exact ⟨out, M.halts_mono hhalt (ht.mono (Nat.le_add_right _ _)), hiff⟩
  · intro x
    exact ⟨fun hx => ⟨[], by simp, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

/-! ### Polynomial-time many-one reductions -/

/-- `A ≤ₚ B` for this model. -/
def PolyReducible (A B : Lang) : Prop :=
  ∃ (g : Word → Word) (p : M.Program) (t : ℕ → ℕ),
    PolyTime t ∧ Computes M p g t ∧ ∀ x : Word, x ∈ A ↔ g x ∈ B

theorem polyReducible_refl (A : Lang) : PolyReducible M A A := by
  refine ⟨id, M.idProgram, fun n => n + M.idCost, polyTime_id_add _, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · exact fun x w => M.halts_mono (M.halts_idProgram x w) (Nat.le_add_left _ _)
  · exact fun x => Nat.le_add_right _ _

/-- Reductions compose.  This is the only place the interface's `halts_seq` is used, and it
is what every candidate model has to pay for. -/
theorem polyReducible_trans {A B C : Lang}
    (hAB : PolyReducible M A B) (hBC : PolyReducible M B C) : PolyReducible M A C := by
  obtain ⟨g, p, t, ht, hp, hg⟩ := hAB
  obtain ⟨h, q, u, hu, hq, hh⟩ := hBC
  refine ⟨fun x => h (g x), M.seq p q, fun n => t n + u (t n) + M.seqCost,
    ((ht.add (ht.comp hu)).addConst _), ⟨?_, ?_⟩, ?_⟩
  · intro x w
    have hsecond : ∀ w', M.Halts q (g x) w' (h (g x)) (u (t x.length)) := fun w' =>
      M.halts_mono (hq.runs (g x) w') (hu.mono (hp.out_len x))
    exact M.halts_seq (hp.runs x w) hsecond
  · intro x
    exact ((hq.out_len (g x)).trans (hu.mono (hp.out_len x))).trans (by omega)
  · intro x; rw [hg, hh]

/-! ### Hardness -/

/-- `L` is `NP`-hard for this model. -/
def NPHard (L : Lang) : Prop := ∀ A : Lang, InNP M A → PolyReducible M A L

/-- `L` is `NP`-complete for this model. -/
structure NPComplete (L : Lang) : Prop where
  /-- `L` is itself in `NP`. -/
  mem : InNP M L
  /-- Everything in `NP` reduces to `L`. -/
  hard : NPHard M L

/-- Hardness transfers along a reduction. -/
theorem NPHard.of_reducible {A B : Lang} (hA : NPHard M A) (hAB : PolyReducible M A B) :
    NPHard M B :=
  fun C hC => polyReducible_trans M (hA C hC) hAB

end Complexity
