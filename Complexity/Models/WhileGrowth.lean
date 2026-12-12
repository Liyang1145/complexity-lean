/-
Copyright (c) 2026 Liyang1145. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liyang1145 (AI-assisted)
-/
import Complexity.Models.While

/-!
# Output growth in the while model

Expressions are free in the statement counter, but each assignment has a
fixed syntax. A per-program bound on nested cons operations controls word
length even for loops. The resulting theorem supplies the bundled output
length field without changing the model-agnostic API.
-/

namespace Complexity
/-- The number of bits an expression can prepend, counting nested `cons` nodes
even though evaluating the whole expression is free. -/
def Expr.consBudget : Expr → ℕ
  | .nil | .var _ => 0
  | .cons _ e => e.consBudget + 1
  | .tail e => e.consBudget

/-- Evaluating an expression can exceed the initial register bound only by its
number of `cons` nodes. -/
theorem Expr.length_eval_le (e : Expr) {s : Store} {B : ℕ}
    (hs : ∀ r, (s.get r).length ≤ B) : (e.eval s).length ≤ B + e.consBudget := by
  induction e with
  | nil => exact Nat.zero_le _
  | var r => exact hs r
  | cons _ _ ih => exact Nat.succ_le_succ ih
  | tail _ ih =>
      rw [eval, List.length_tail]
      exact Nat.le_trans (Nat.sub_le _ _) ih

/-- The largest number of `cons` nodes in any single assignment in a program. -/
def Stmt.consBudget : Stmt → ℕ
  | .skip => 0
  | .assign _ e => e.consBudget
  | .seq a b | .branch _ a b => max a.consBudget b.consBudget
  | .loop _ body => body.consBudget

/-- Each executed statement increases the longest register by at most the program's
`consBudget`. The bound uses the actual step count, not the fuel. -/
theorem Stmt.length_run_le {p : Stmt} {s s' : Store} {f k B : ℕ}
    (hrun : p.run s f = some (s', k)) (hs : ∀ r, (s.get r).length ≤ B) (r : ℕ) :
    (s'.get r).length ≤ B + p.consBudget * k := by
  induction f generalizing p s s' k B r with
  | zero => simp at hrun
  | succ f ih =>
    -- Both a sequence and a continuing loop execute two subruns in succession.
    have two {a b : Stmt} {t u : Store} {n m C : ℕ}
        (ha : a.run s f = some (t, n)) (hb : b.run t f = some (u, m))
        (h₁ : a.consBudget ≤ C) (h₂ : b.consBudget ≤ C) :
        (u.get r).length ≤ B + C * (n + m + 1) := by
      refine (ih hb (ih ha hs) r).trans ?_
      simp only [Nat.mul_add, ← Nat.add_assoc]
      exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right n h₁) _)
        (Nat.mul_le_mul_right m h₂)).trans (Nat.le_add_right _ _)
    have one {a : Stmt} {u : Store} {n C : ℕ}
        (ha : a.run s f = some (u, n)) (hc : a.consBudget ≤ C) :
        (u.get r).length ≤ B + C * (n + 1) :=
      (ih ha hs r).trans (Nat.add_le_add_left (Nat.mul_le_mul hc (Nat.le_succ n)) _)
    cases p with
    | skip =>
      rw [run_skip] at hrun
      cases hrun
      exact (hs r).trans (Nat.le_add_right _ _)
    | assign i e =>
      rw [run_assign] at hrun
      cases hrun
      rw [consBudget, Nat.mul_one]
      by_cases h : r = i
      · subst r
        rw [Store.get_set_self]
        exact e.length_eval_le hs
      · rw [Store.get_set_of_ne _ h]
        exact (hs r).trans (Nat.le_add_right _ _)
    | seq a b =>
      rw [run_seq] at hrun
      split at hrun
      · contradiction
      · rename_i t n ha
        split at hrun
        · contradiction
        · rename_i u m hb
          cases hrun
          exact two ha hb (le_max_left _ _) (le_max_right _ _)
    | branch c a b =>
      rw [run_branch] at hrun
      split at hrun
      · split at hrun
        · contradiction
        · rename_i u n ha
          cases hrun
          exact one ha (le_max_left _ _)
      · split at hrun
        · contradiction
        · rename_i u n hb
          cases hrun
          exact one hb (le_max_right _ _)
    | loop c body =>
      rw [run_loop] at hrun
      split at hrun
      · split at hrun
        · contradiction
        · rename_i t n hb
          split at hrun
          · contradiction
          · rename_i u m hl
            cases hrun
            exact two hb hl le_rfl le_rfl
      · cases hrun
        exact (hs r).trans (Nat.le_add_right _ _)

namespace Models

/-- Instantiate the arbitrary-store halting relation on the canonical
bounded store to bound the returned word's length. -/
theorem whileHalts_output_length_le {p : Stmt} {x w out : Word} {n : ℕ}
    (h : whileHalts p x w out n) :
    out.length ≤ max x.length w.length + p.consBudget * n := by
  let s := Store.init₂ x w
  obtain ⟨f, s', k, hk, hr, hout⟩ := h s (by simp [s]) (by simp [s])
  have hinit (r : ℕ) : (s.get r).length ≤ max x.length w.length := by
    by_cases h0 : r = 0
    · simp [s, h0]
    · by_cases h1 : r = 1
      · simp [s, h1]
      · simp [s, Store.get, Store.init₂, h0, h1]
  rw [← hout]
  exact (Stmt.length_run_le hr hinit 0).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left p.consBudget hk) _)

/-- The running time and the output bound may be combined by taking their maximum.
In particular, only the output estimate uses an empty certificate. -/
theorem whileComputes_of_polyHalts {p : Stmt} {g : Word → Word} {t : ℕ → ℕ}
    (ht : PolyTime t) (hruns : ∀ x w : Word, whileHalts p x w (g x) (t x.length)) :
    let u := fun n => max (t n) (n + p.consBudget * t n)
    PolyTime u ∧ Computes whileModel p g u := by
  have hout : PolyTime (fun n => n + p.consBudget * t n) :=
    ⟨isPolyBounded_id.add ((isPolyBounded_const _).mul ht.poly),
      fun _ _ h => Nat.add_le_add h (Nat.mul_le_mul_left _ (ht.mono h))⟩
  refine ⟨⟨(ht.add hout).poly.mono ?_, fun _ _ h => max_le_max (ht.mono h) (hout.mono h)⟩,
    ⟨fun x w => whileHalts_mono (hruns x w) (le_max_left _ _), ?_⟩⟩
  · exact fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · intro x
    apply le_trans _ (le_max_right _ _)
    simpa only [List.length_nil, Nat.max_zero] using whileHalts_output_length_le (hruns x [])

/-- For the while model, reductions need no separate output-length hypothesis. -/
theorem polyReducible_while_iff {A B : Lang} :
    PolyReducible whileModel A B ↔
      ∃ (g : Word → Word) (p : Stmt) (t : ℕ → ℕ), PolyTime t ∧
        (∀ x w : Word, whileHalts p x w (g x) (t x.length)) ∧
        ∀ x : Word, x ∈ A ↔ g x ∈ B := by
  constructor
  · rintro ⟨g, p, t, ht, h, hAB⟩
    exact ⟨g, p, t, ht, h.runs, hAB⟩
  · rintro ⟨g, p, t, ht, h, hAB⟩
    have hu := whileComputes_of_polyHalts ht h
    exact ⟨g, p, _, hu.1, hu.2, hAB⟩

-- The identity really returns a long input at unit cost; only the bound is widened.
example : Computes whileModel idProg id (fun n => max 1 n) := by
  have h := whileComputes_of_polyHalts (g := id) (polyTime_const 1) whileHalts_idProg
  simpa [idProg, Stmt.consBudget, Expr.consBudget] using h.2

-- Two nested cons operations can be performed by one executed assignment.
example :
    (Stmt.assign 0 (Expr.cons true (Expr.cons false Expr.nil))).run (Store.init []) 1 =
      some ((Store.init []).set 0 [true, false], 1) := rfl

end Models
end Complexity
