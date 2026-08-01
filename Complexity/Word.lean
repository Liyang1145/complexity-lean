/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Words, languages, and self-delimiting pairing

The substrate for everything else: a decision problem is a set of binary words, and the
constructions of `Complexity.Class` need to feed a pair of words to a single-input machine.

The pairing is the classical self-delimiting one: double every bit of the first component,
then write the separator `10`, then the second component verbatim.  A doubled word contains
no `10` at an even offset, so the separator is unambiguous.  This costs a factor of two on
the first component and nothing on the second, which is what makes
`Complexity.GenNP` come out with clean bounds.

## Main definitions

* `Complexity.Word` — a binary word.
* `Complexity.Lang` — a decision problem.
* `Complexity.pair` — self-delimiting pairing, with `pair_injective` and `length_pair`.
* `Complexity.unary` — `n ↦ 1ⁿ`, the padding used to make a time bound part of an input.
* `Complexity.IsPolyBounded` — the growth condition defining every complexity class here.
-/

namespace Complexity

/-- A binary word. -/
abbrev Word := List Bool

/-- A decision problem. -/
abbrev Lang := Set Word

/-- The length of a word. -/
abbrev Word.len (w : Word) : ℕ := w.length

/-! ### Self-delimiting pairing -/

/-- Double every bit: `b₁b₂…` becomes `b₁b₁b₂b₂…`.  The image contains no occurrence of
`10` starting at an even offset, which is what makes the separator below unambiguous. -/
def dbl : Word → Word
  | [] => []
  | b :: bs => b :: b :: dbl bs

@[simp] theorem dbl_nil : dbl [] = [] := rfl
@[simp] theorem dbl_cons (b : Bool) (bs : Word) : dbl (b :: bs) = b :: b :: dbl bs := rfl

@[simp] theorem length_dbl (w : Word) : (dbl w).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih]; omega

/-- The separator. -/
def sep : Word := [true, false]

/-- Self-delimiting pairing of two words.  Right-associated, which gives the clean
recursion `pair (b :: bs) y = b :: b :: pair bs y` used throughout. -/
def pair (x y : Word) : Word := dbl x ++ (sep ++ y)

@[simp] theorem pair_nil (y : Word) : pair [] y = true :: false :: y := rfl

@[simp] theorem pair_cons (b : Bool) (bs y : Word) :
    pair (b :: bs) y = b :: b :: pair bs y := rfl

@[simp] theorem length_pair (x y : Word) :
    (pair x y).length = 2 * x.length + 2 + y.length := by
  induction x with
  | nil => simp; omega
  | cons b bs ih => simp [ih]; omega

/-- The pairing is injective in both arguments simultaneously: the separator can be found
unambiguously, so both components are recoverable. -/
theorem pair_inj {x y x' y' : Word} (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  induction x generalizing x' with
  | nil =>
      cases x' with
      | nil => simpa using h
      | cons b' bs' =>
          -- `10⋯` against `b'b'⋯` forces `b' = true` and `b' = false`.
          simp only [pair_nil, pair_cons, List.cons.injEq] at h
          exact absurd (h.1.trans h.2.1.symm) (by simp)
  | cons b bs ih =>
      cases x' with
      | nil =>
          simp only [pair_nil, pair_cons, List.cons.injEq] at h
          exact absurd (h.1.symm.trans h.2.1) (by simp)
      | cons b' bs' =>
          simp only [pair_cons, List.cons.injEq] at h
          obtain ⟨hbs, hy⟩ := ih h.2.2
          exact ⟨by rw [h.1, hbs], hy⟩

theorem pair_injective : Function.Injective (fun p : Word × Word => pair p.1 p.2) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨rfl, rfl⟩ := pair_inj h
  rfl

theorem pair_left_inj {x y x' y' : Word} (h : pair x y = pair x' y') : x = x' :=
  (pair_inj h).1

theorem pair_right_inj {x y x' y' : Word} (h : pair x y = pair x' y') : y = y' :=
  (pair_inj h).2

/-! ### Unary padding -/

/-- `unary n = 1ⁿ`.  Used to make a running-time bound part of an input, so that
"simulate for `t` steps" is polynomial in the input length. -/
def unary (n : ℕ) : Word := List.replicate n true

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := by simp [unary]

theorem unary_injective : Function.Injective unary := by
  intro m n h
  have := congrArg List.length h
  simpa using this

/-! ### Encodings -/

/-- A type that can be presented to a machine. -/
class Enc (α : Type*) where
  /-- The encoding. -/
  encode : α → Word
  /-- Distinct values get distinct encodings. -/
  encode_injective : Function.Injective encode

export Enc (encode)

instance : Enc Word where
  encode := id
  encode_injective := fun _ _ h => h

instance : Enc ℕ where
  encode := unary
  encode_injective := unary_injective

instance {α β : Type*} [Enc α] [Enc β] : Enc (α × β) where
  encode p := pair (encode p.1) (encode p.2)
  encode_injective := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := pair_inj h
    obtain rfl := Enc.encode_injective h1
    obtain rfl := Enc.encode_injective h2
    rfl

/-! ### Polynomial bounds

Stated elementarily rather than through `Polynomial`, because every use is a bound of the
shape `t n ≤ c * (n+1)^k` and nothing needs the ring structure.  The `n+1` avoids the
degenerate behaviour of `n^k` at `n = 0`. -/

/-- `f` is bounded by a polynomial. -/
def IsPolyBounded (f : ℕ → ℕ) : Prop := ∃ c k : ℕ, ∀ n, f n ≤ c * (n + 1) ^ k

theorem IsPolyBounded.mono {f g : ℕ → ℕ} (hf : IsPolyBounded f) (h : ∀ n, g n ≤ f n) :
    IsPolyBounded g := by
  obtain ⟨c, k, hc⟩ := hf
  exact ⟨c, k, fun n => (h n).trans (hc n)⟩

theorem isPolyBounded_const (m : ℕ) : IsPolyBounded (fun _ => m) :=
  ⟨m, 0, fun n => by simp⟩

theorem isPolyBounded_id : IsPolyBounded id :=
  ⟨1, 1, fun n => by simp⟩

theorem IsPolyBounded.add {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n + g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max k₁ k₂, fun n => ?_⟩
  have e₁ : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have e₂ : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  calc f n + g n ≤ c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂ := Nat.add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ e₁) (Nat.mul_le_mul_left _ e₂)
    _ = (c₁ + c₂) * (n + 1) ^ max k₁ k₂ := by ring

theorem IsPolyBounded.mul {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f n * g n) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, k₁ + k₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ k₁) * (c₂ * (n + 1) ^ k₂) :=
        Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = c₁ * c₂ * (n + 1) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Composition of polynomial bounds.  This is what makes `≤ₚ` transitive and what lets a
machine's output be fed to another machine. -/
theorem IsPolyBounded.comp {f g : ℕ → ℕ} (hf : IsPolyBounded f) (hg : IsPolyBounded g)
    (hgmono : Monotone g) : IsPolyBounded (fun n => g (f n)) := by
  obtain ⟨c₁, k₁, h₁⟩ := hf
  obtain ⟨c₂, k₂, h₂⟩ := hg
  refine ⟨c₂ * (c₁ + 1) ^ k₂, k₁ * k₂, fun n => ?_⟩
  calc g (f n) ≤ g (c₁ * (n + 1) ^ k₁) := hgmono (h₁ n)
    _ ≤ c₂ * (c₁ * (n + 1) ^ k₁ + 1) ^ k₂ := h₂ _
    _ ≤ c₂ * ((c₁ + 1) * (n + 1) ^ k₁) ^ k₂ := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        have h1 : 1 ≤ (n + 1) ^ k₁ := Nat.one_le_pow _ _ (Nat.succ_pos n)
        calc c₁ * (n + 1) ^ k₁ + 1 ≤ c₁ * (n + 1) ^ k₁ + (n + 1) ^ k₁ :=
              Nat.add_le_add_left h1 _
          _ = (c₁ + 1) * (n + 1) ^ k₁ := by ring
    _ = c₂ * (c₁ + 1) ^ k₂ * (n + 1) ^ (k₁ * k₂) := by
        rw [Nat.mul_pow, ← pow_mul]; ring

end Complexity
