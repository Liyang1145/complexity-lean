/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Class
import Mathlib.Data.Nat.Pairing

/-!
# A first-order functional model

The competitor to `Complexity.Models.While`.  A program is a pipeline of single recursive
functions of two arguments — the instance and the certificate — over words.

The motivation is extraction.  The highest-leverage thing to build on top of a cost model is a
tactic compiling Lean definitions into it with a step bound, and Lean definitions are
structurally recursive functional programs.  Compiling one into an imperative language means
register allocation and loop compilation; compiling one into *this* is close to syntactic.

Two differences from the while model showed up as soon as it was built, and neither was
predicted:

* **There is no scratch space, so there is nothing to leak.**  The while model needs `Halts`
  quantified over all stores presenting the instance, because after `p` runs, `q` starts in a
  store full of `p`'s leftovers.  Here a function's result is a word and nothing else, so
  `Halts` is a plain statement about the evaluator and `halts_seq` is immediate.
A third observation, and the one worth generalising: the first draft of this language could
not branch on the value of a bit, only on emptiness, and so could not compute *any*
data-dependent function.  That is the second time a hand-designed model here turned out to be
missing a primitive, and both times it was found by trying to write a program rather than by
inspecting the design.  `Complexity.Machine` needed `notNil`; this needed `ifHead`.

* **The certificate needs no unpairing.**  Terms can name both arguments (`Tm.arg`,
  `Tm.cert`), so a verifier reads its certificate without a program to split a paired word —
  the same benefit the while model got from two registers, but without the state.
-/

namespace Complexity

/-! ### Syntax -/

/-- Terms of the functional language.  `call` is the single recursive self-call. -/
inductive Tm where
  /-- The empty word. -/
  | nil : Tm
  /-- The instance. -/
  | arg : Tm
  /-- The certificate. -/
  | cert : Tm
  /-- Prepend a bit. -/
  | cons : Bool → Tm → Tm
  /-- Drop the first bit. -/
  | tail : Tm → Tm
  /-- If the first term is nonempty, the second, else the third. -/
  | ite : Tm → Tm → Tm → Tm
  /-- If the first term's leading bit is `true`, the second, else the third.  Without this
  the language cannot branch on the *value* of a bit, only on emptiness, and so cannot
  compute anything data-dependent -- not even doubling a word.  Missing in the first draft;
  see the note in the module docstring. -/
  | ifHead : Tm → Tm → Tm → Tm
  /-- Recursive call, on the value of the argument term. -/
  | call : Tm → Tm
  deriving DecidableEq, Inhabited

/-- A program: a pipeline of recursive functions, run left to right, each receiving the
previous output as its instance and the original certificate. -/
inductive FunProg where
  /-- A single recursive function, given by its body. -/
  | fn : Tm → FunProg
  /-- Run one program, then another on its output. -/
  | comp : FunProg → FunProg → FunProg
  deriving DecidableEq, Inhabited

/-! ### Semantics -/

/-- Branch selection on a leading bit.  A named helper rather than an inline `match`, so
that the fuel-monotonicity proof can rewrite under it. -/
def headSel (v : Word) (t e : Tm) : Tm := match v with | true :: _ => t | _ => e

/-- Evaluate a term.  `body` is the enclosing function, re-entered by `call`; `x` and `w` are
the instance and certificate.  Returns the value and the number of term steps. -/
def evalTm (body : Tm) : ℕ → Word → Word → Tm → Option (Word × ℕ)
  | 0, _, _, _ => none
  | _ + 1, _, _, .nil => some ([], 1)
  | _ + 1, x, _, .arg => some (x, 1)
  | _ + 1, _, w, .cert => some (w, 1)
  | f + 1, x, w, .cons b t =>
      match evalTm body f x w t with
      | none => none
      | some (v, k) => some (b :: v, k + 1)
  | f + 1, x, w, .tail t =>
      match evalTm body f x w t with
      | none => none
      | some (v, k) => some (v.tail, k + 1)
  | f + 1, x, w, .ite c t e =>
      match evalTm body f x w c with
      | none => none
      | some (v, k) =>
        match evalTm body f x w (if v = [] then e else t) with
        | none => none
        | some (u, j) => some (u, k + j + 1)
  | f + 1, x, w, .ifHead s t e =>
      match evalTm body f x w s with
      | none => none
      | some (v, k) =>
        match evalTm body f x w (headSel v t e) with
        | none => none
        | some (u, j) => some (u, k + j + 1)
  | f + 1, x, w, .call t =>
      match evalTm body f x w t with
      | none => none
      | some (v, k) =>
        match evalTm body f v w body with
        | none => none
        | some (u, j) => some (u, k + j + 1)

/-- Run a whole program. -/
def FunProg.run : FunProg → ℕ → Word → Word → Option (Word × ℕ)
  | .fn body, f, x, w => evalTm body f x w body
  | .comp p q, f, x, w =>
      match p.run f x w with
      | none => none
      | some (y, k) =>
        match q.run f y w with
        | none => none
        | some (z, j) => some (z, k + j + 1)

/-- Fuel monotonicity for terms. -/
theorem evalTm_mono : ∀ (f : ℕ) (body : Tm) (x w : Word) (t : Tm) (r : Word × ℕ) (f' : ℕ),
    evalTm body f x w t = some r → f ≤ f' → evalTm body f' x w t = some r := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ h; simp [evalTm] at h
  | succ f ih =>
    intro body x w t r f' h hle
    obtain ⟨f'', rfl⟩ : ∃ k, f' = k + 1 := by
      cases f' with
      | zero => omega
      | succ k => exact ⟨k, rfl⟩
    have hle' : f ≤ f'' := by omega
    cases t with
    | nil => simpa [evalTm] using h
    | arg => simpa [evalTm] using h
    | cert => simpa [evalTm] using h
    | cons b t' =>
        simp only [evalTm] at h ⊢
        cases e : evalTm body f x w t' with
        | none => simp [e] at h
        | some p => simp only [e] at h; simp only [ih body x w t' p f'' e hle']; exact h
    | tail t' =>
        simp only [evalTm] at h ⊢
        cases e : evalTm body f x w t' with
        | none => simp [e] at h
        | some p => simp only [e] at h; simp only [ih body x w t' p f'' e hle']; exact h
    | ite c t1 t2 =>
        simp only [evalTm] at h ⊢
        cases e : evalTm body f x w c with
        | none => simp [e] at h
        | some p =>
            obtain ⟨v, k⟩ := p
            simp only [e] at h
            cases e2 : evalTm body f x w (if v = [] then t2 else t1) with
            | none => simp [e2] at h
            | some p2 =>
                simp only [e2] at h
                simp only [ih body x w c (v, k) f'' e hle',
                  ih body x w _ p2 f'' e2 hle']
                exact h
    | ifHead c t1 t2 =>
        simp only [evalTm] at h ⊢
        cases e : evalTm body f x w c with
        | none => simp [e] at h
        | some p =>
            obtain ⟨v, k⟩ := p
            simp only [e] at h
            cases e2 : evalTm body f x w (headSel v t1 t2) with
            | none => simp [e2] at h
            | some p2 =>
                simp only [e2] at h
                simp only [ih body x w c (v, k) f'' e hle',
                  ih body x w _ p2 f'' e2 hle']
                exact h
    | call t' =>
        simp only [evalTm] at h ⊢
        cases e : evalTm body f x w t' with
        | none => simp [e] at h
        | some p =>
            obtain ⟨v, k⟩ := p
            simp only [e] at h
            cases e2 : evalTm body f v w body with
            | none => simp [e2] at h
            | some p2 =>
                simp only [e2] at h
                simp only [ih body x w t' (v, k) f'' e hle',
                  ih body v w body p2 f'' e2 hle']
                exact h

/-- Fuel monotonicity for programs. -/
theorem FunProg.run_mono : ∀ (p : FunProg) (f : ℕ) (x w : Word) (r : Word × ℕ) (f' : ℕ),
    p.run f x w = some r → f ≤ f' → p.run f' x w = some r := by
  intro p
  induction p with
  | fn body => intro f x w r f' h hle; exact evalTm_mono f body x w body r f' h hle
  | comp a b iha ihb =>
      intro f x w r f' h hle
      simp only [FunProg.run] at h ⊢
      cases e : a.run f x w with
      | none => simp [e] at h
      | some p₁ =>
          obtain ⟨y, k⟩ := p₁
          simp only [e] at h
          cases e2 : b.run f y w with
          | none => simp [e2] at h
          | some p₂ =>
              simp only [e2] at h
              simp only [iha f x w (y, k) f' e hle, ihb f y w p₂ f' e2 hle]
              exact h

theorem FunProg.run_det {p : FunProg} {x w : Word} {r₁ r₂ : Word × ℕ} {f₁ f₂ : ℕ}
    (h₁ : p.run f₁ x w = some r₁) (h₂ : p.run f₂ x w = some r₂) : r₁ = r₂ := by
  have e₁ := FunProg.run_mono p f₁ x w r₁ (max f₁ f₂) h₁ (le_max_left _ _)
  have e₂ := FunProg.run_mono p f₂ x w r₂ (max f₁ f₂) h₂ (le_max_right _ _)
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-! ### Encoding -/

/-- Terms as naturals. -/
def Tm.toNat : Tm → ℕ
  | .nil => Nat.pair 0 0
  | .arg => Nat.pair 1 0
  | .cert => Nat.pair 2 0
  | .cons b t => Nat.pair 3 (Nat.pair (if b then 1 else 0) t.toNat)
  | .tail t => Nat.pair 4 t.toNat
  | .ite c t e => Nat.pair 5 (Nat.pair c.toNat (Nat.pair t.toNat e.toNat))
  | .ifHead s t e => Nat.pair 7 (Nat.pair s.toNat (Nat.pair t.toNat e.toNat))
  | .call t => Nat.pair 6 t.toNat

theorem Tm.toNat_inj : Function.Injective Tm.toNat := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [Tm.toNat, Nat.pair_eq_pair]
  | arg => intro b h; cases b <;> simp_all [Tm.toNat, Nat.pair_eq_pair]
  | cert => intro b h; cases b <;> simp_all [Tm.toNat, Nat.pair_eq_pair]
  | cons bb t ih =>
      intro b h
      cases b with
      | cons cc t' =>
          simp only [Tm.toNat, Nat.pair_eq_pair, true_and] at h
          rw [ih h.2]
          congr 1
          by_cases h1 : bb <;> by_cases h2 : cc <;> simp_all
      | _ => simp [Tm.toNat, Nat.pair_eq_pair] at h
  | tail t ih =>
      intro b h
      cases b with
      | tail t' => simp only [Tm.toNat, Nat.pair_eq_pair, true_and] at h; rw [ih h]
      | _ => simp [Tm.toNat, Nat.pair_eq_pair] at h
  | ite c t e ihc iht ihe =>
      intro b h
      cases b with
      | ite c' t' e' =>
          simp only [Tm.toNat, Nat.pair_eq_pair, true_and] at h
          rw [ihc h.1, iht h.2.1, ihe h.2.2]
      | _ => simp [Tm.toNat, Nat.pair_eq_pair] at h
  | ifHead c t e ihc iht ihe =>
      intro b h
      cases b with
      | ifHead c' t' e' =>
          simp only [Tm.toNat, Nat.pair_eq_pair, true_and] at h
          rw [ihc h.1, iht h.2.1, ihe h.2.2]
      | _ => simp [Tm.toNat, Nat.pair_eq_pair] at h
  | call t ih =>
      intro b h
      cases b with
      | call t' => simp only [Tm.toNat, Nat.pair_eq_pair, true_and] at h; rw [ih h]
      | _ => simp [Tm.toNat, Nat.pair_eq_pair] at h

/-- Programs as naturals. -/
def FunProg.toNat : FunProg → ℕ
  | .fn t => Nat.pair 0 t.toNat
  | .comp p q => Nat.pair 1 (Nat.pair (FunProg.toNat p) (FunProg.toNat q))

theorem FunProg.toNat_inj : Function.Injective FunProg.toNat := by
  intro a
  induction a with
  | fn t =>
      intro b h
      cases b with
      | fn t' => simp only [FunProg.toNat, Nat.pair_eq_pair, true_and] at h; rw [Tm.toNat_inj h]
      | comp _ _ => simp [FunProg.toNat, Nat.pair_eq_pair] at h
  | comp p q ihp ihq =>
      intro b h
      cases b with
      | fn _ => simp [FunProg.toNat, Nat.pair_eq_pair] at h
      | comp p' q' =>
          simp only [FunProg.toNat, Nat.pair_eq_pair, true_and] at h
          rw [ihp h.1, ihq h.2]

namespace Models

/-! ### The model -/

/-- `p` halts with `out` within `n` steps.  Note the absence of any quantification over
machine states: there is none to quantify over. -/
def funHalts (p : FunProg) (x w out : Word) (n : ℕ) : Prop :=
  ∃ (f k : ℕ), k ≤ n ∧ p.run f x w = some (out, k)

theorem funHalts_out_unique {p : FunProg} {x w o₁ o₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : funHalts p x w o₁ n₁) (h₂ : funHalts p x w o₂ n₂) : o₁ = o₂ := by
  obtain ⟨f₁, k₁, -, e₁⟩ := h₁
  obtain ⟨f₂, k₂, -, e₂⟩ := h₂
  exact congrArg Prod.fst (FunProg.run_det e₁ e₂)

theorem funHalts_mono {p : FunProg} {x w o : Word} {n n' : ℕ}
    (h : funHalts p x w o n) (hn : n ≤ n') : funHalts p x w o n' := by
  obtain ⟨f, k, hk, e⟩ := h
  exact ⟨f, k, hk.trans hn, e⟩

theorem funHalts_seq {p q : FunProg} {x w y z : Word} {n m : ℕ}
    (h₁ : funHalts p x w y n) (h₂ : ∀ w', funHalts q y w' z m) :
    funHalts (FunProg.comp p q) x w z (n + m + 1) := by
  obtain ⟨f₁, k₁, hk₁, e₁⟩ := h₁
  obtain ⟨f₂, k₂, hk₂, e₂⟩ := h₂ w
  refine ⟨max f₁ f₂, k₁ + k₂ + 1, by omega, ?_⟩
  simp only [FunProg.run, FunProg.run_mono p f₁ x w _ _ e₁ (le_max_left _ _),
    FunProg.run_mono q f₂ y w _ _ e₂ (le_max_right _ _)]

/-- The identity program. -/
def idFun : FunProg := .fn .arg

theorem funHalts_idFun (x w : Word) : funHalts idFun x w x 1 :=
  ⟨1, 1, le_rfl, rfl⟩

/-- The first-order functional language, as a model of computation. -/
def funModel : Model where
  Program := FunProg
  encode := fun p => unary p.toNat
  encode_injective := fun _ _ h => FunProg.toNat_inj (unary_injective h)
  Halts := funHalts
  halts_out_unique := funHalts_out_unique
  halts_mono := funHalts_mono
  seq := FunProg.comp
  seqCost := 1
  halts_seq := funHalts_seq
  idProgram := idFun
  idCost := 1
  halts_idProgram := funHalts_idFun

end Models
end Complexity
