/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Class
import Complexity.Machine
import Mathlib.Data.Nat.Pairing

/-!
# The while-language as a model

Packaging `Complexity.Machine` as a `Complexity.Model`.

Two costs show up here that were invisible while the theory and the machine were one file,
and both are data for the comparison between representations.

**Programs have to be encoded, by hand.** `Model.encode` demands an injection into `Word`.
Lean derives `DecidableEq` and `Inhabited` for `Stmt` but not `Encodable`, and Mathlib has no
deriving handler for it, so the serializer and its injectivity proof are written out below.
That is the price of "programs are data" in *any* deeply embedded model, and it is charged
once per representation.

**`Halts` has to be robust.** It quantifies over every store presenting the instance and the
certificate, not just over `init₂`.  Otherwise `halts_seq` is unprovable, because after `p`
runs, `q` starts in a store full of `p`'s leftovers.
-/

namespace Complexity

/-! ### Serializing programs

`Model.encode` demands an injection into `Word`.  Lean derives `DecidableEq` and `Inhabited`
for these types but not `Encodable`, and Mathlib has no deriving handler for it, so the
serializer and its injectivity proof are written out.  The whole of this subsection is the
price of "programs are data" for a deeply embedded model, and it is charged once per
representation. -/

/-- Expressions as naturals, tag-and-payload. -/
def Expr.toNat : Expr → ℕ
  | .nil => Nat.pair 0 0
  | .var r => Nat.pair 1 r
  | .cons b e => Nat.pair 2 (Nat.pair (if b then 1 else 0) (Expr.toNat e))
  | .tail e => Nat.pair 3 (Expr.toNat e)

theorem Expr.toNat_inj : Function.Injective Expr.toNat := by
  intro a
  induction a with
  | nil =>
      intro b h
      cases b with
      | nil => rfl
      | var r => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | cons c e => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | tail e => simp [Expr.toNat, Nat.pair_eq_pair] at h
  | var r =>
      intro b h
      cases b with
      | nil => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | var r' => simp only [Expr.toNat, Nat.pair_eq_pair, true_and] at h; rw [h]
      | cons c e => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | tail e => simp [Expr.toNat, Nat.pair_eq_pair] at h
  | cons bb e ih =>
      intro b h
      cases b with
      | nil => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | var r => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | cons cc e' =>
          simp only [Expr.toNat, Nat.pair_eq_pair, true_and] at h
          obtain ⟨hb, he⟩ := h
          rw [ih he]
          congr 1
          by_cases h1 : bb <;> by_cases h2 : cc <;> simp_all
      | tail e' => simp [Expr.toNat, Nat.pair_eq_pair] at h
  | tail e ih =>
      intro b h
      cases b with
      | nil => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | var r => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | cons c e' => simp [Expr.toNat, Nat.pair_eq_pair] at h
      | tail e' =>
          simp only [Expr.toNat, Nat.pair_eq_pair, true_and] at h
          rw [ih h]

/-- Tests as naturals. -/
def Test.toNat : Test → ℕ
  | .isNil r => Nat.pair 0 r
  | .notNil r => Nat.pair 1 r
  | .headTrue r => Nat.pair 2 r

theorem Test.toNat_inj : Function.Injective Test.toNat := by
  intro a b h
  cases a <;> cases b <;>
    simp only [Test.toNat, Nat.pair_eq_pair, true_and] at h <;> simp_all

/-- Statements as naturals. -/
def Stmt.toNat : Stmt → ℕ
  | .skip => Nat.pair 0 0
  | .assign r e => Nat.pair 1 (Nat.pair r e.toNat)
  | .seq a b => Nat.pair 2 (Nat.pair (Stmt.toNat a) (Stmt.toNat b))
  | .branch c t e => Nat.pair 3 (Nat.pair c.toNat (Nat.pair (Stmt.toNat t) (Stmt.toNat e)))
  | .loop c b => Nat.pair 4 (Nat.pair c.toNat (Stmt.toNat b))

theorem Stmt.toNat_inj : Function.Injective Stmt.toNat := by
  intro a
  induction a with
  | skip =>
      intro b h
      cases b with
      | skip => rfl
      | _ => simp [Stmt.toNat, Nat.pair_eq_pair] at h
  | assign r e =>
      intro b h
      cases b with
      | assign r' e' =>
          simp only [Stmt.toNat, Nat.pair_eq_pair, true_and] at h
          rw [h.1, Expr.toNat_inj h.2]
      | _ => simp [Stmt.toNat, Nat.pair_eq_pair] at h
  | seq p q ihp ihq =>
      intro b h
      cases b with
      | seq p' q' =>
          simp only [Stmt.toNat, Nat.pair_eq_pair, true_and] at h
          rw [ihp h.1, ihq h.2]
      | _ => simp [Stmt.toNat, Nat.pair_eq_pair] at h
  | branch c t e iht ihe =>
      intro b h
      cases b with
      | branch c' t' e' =>
          simp only [Stmt.toNat, Nat.pair_eq_pair, true_and] at h
          rw [Test.toNat_inj h.1, iht h.2.1, ihe h.2.2]
      | _ => simp [Stmt.toNat, Nat.pair_eq_pair] at h
  | loop c b ihb =>
      intro d h
      cases d with
      | loop c' b' =>
          simp only [Stmt.toNat, Nat.pair_eq_pair, true_and] at h
          rw [Test.toNat_inj h.1, ihb h.2]
      | _ => simp [Stmt.toNat, Nat.pair_eq_pair] at h

/-- Programs as words. -/
def encodeStmt (p : Stmt) : Word := unary p.toNat

theorem encodeStmt_inj : Function.Injective encodeStmt :=
  fun _ _ h => Stmt.toNat_inj (unary_injective h)

namespace Models

/-! ### The halting relation -/

/-- `p`, started in any store presenting `x` and `w`, halts with `out` within `n` steps.

The quantification over stores is what makes composition provable: `q` must work from
whatever `p` leaves behind. -/
def whileHalts (p : Stmt) (x w out : Word) (n : ℕ) : Prop :=
  ∀ s : Store, s.get 0 = x → s.get 1 = w →
    ∃ (f : ℕ) (s' : Store) (k : ℕ), k ≤ n ∧ p.run s f = some (s', k) ∧ s'.get 0 = out

theorem whileHalts_out_unique {p : Stmt} {x w o₁ o₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : whileHalts p x w o₁ n₁) (h₂ : whileHalts p x w o₂ n₂) : o₁ = o₂ := by
  obtain ⟨f₁, s₁, k₁, -, e₁, g₁⟩ := h₁ (Store.init₂ x w) (by simp) (by simp)
  obtain ⟨f₂, s₂, k₂, -, e₂, g₂⟩ := h₂ (Store.init₂ x w) (by simp) (by simp)
  have := run_det e₁ e₂
  have hs : s₁ = s₂ := congrArg Prod.fst this
  rw [← g₁, ← g₂, hs]

theorem whileHalts_mono {p : Stmt} {x w o : Word} {n n' : ℕ}
    (h : whileHalts p x w o n) (hn : n ≤ n') : whileHalts p x w o n' := by
  intro s h0 h1
  obtain ⟨f, s', k, hk, e, g⟩ := h s h0 h1
  exact ⟨f, s', k, hk.trans hn, e, g⟩

theorem whileHalts_seq {p q : Stmt} {x w y z : Word} {n m : ℕ}
    (h₁ : whileHalts p x w y n) (h₂ : ∀ w', whileHalts q y w' z m) :
    whileHalts (Stmt.seq p q) x w z (n + m + 1) := by
  intro s h0 h1
  obtain ⟨f₁, s₁, k₁, hk₁, e₁, g₁⟩ := h₁ s h0 h1
  obtain ⟨f₂, s₂, k₂, hk₂, e₂, g₂⟩ := h₂ (s₁.get 1) s₁ g₁ rfl
  refine ⟨max f₁ f₂ + 1, s₂, k₁ + k₂ + 1, by omega, ?_, g₂⟩
  exact steps_seq (run_mono f₁ p _ _ _ e₁ (le_max_left _ _))
    (run_mono f₂ q _ _ _ e₂ (le_max_right _ _))

theorem whileHalts_idProg (x w : Word) : whileHalts idProg x w x 1 := by
  intro s h0 _
  refine ⟨1, s.set 0 ((Expr.var 0).eval s), 1, le_rfl, rfl, ?_⟩
  simpa [Expr.eval] using h0

/-! ### The model -/

/-- The structured while-language, as a model of computation. -/
def whileModel : Model where
  Program := Stmt
  encode := encodeStmt
  encode_injective := encodeStmt_inj
  Halts := whileHalts
  halts_out_unique := whileHalts_out_unique
  halts_mono := whileHalts_mono
  seq := Stmt.seq
  seqCost := 1
  halts_seq := whileHalts_seq
  idProgram := idProg
  idCost := 1
  halts_idProgram := whileHalts_idProg

end Models
end Complexity
