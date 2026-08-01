/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Word

/-!
# The cost model

A structured while-language over a store of binary words, with a fuel-indexed big-step
semantics that also returns a step count.

## Why not a Turing machine

The two existing formalizations of the Cook–Levin theorem differ by a factor of three in
size, and the difference is almost entirely the machine model.  Balbach's Isabelle
development is 56 514 lines, of which the complexity classes are 702; the rest is multi-tape
Turing machine engineering, including 6 496 lines of `Arithmetic.thy` — arithmetic performed
*on a Turing machine*.  Gäher and Kunze's Coq development is ~16 500 new lines because they
work in a λ-calculus with an extraction framework that derives code and time bounds from
Coq functions automatically.

The lesson is to pick a model whose composition is structural.  Here `seq` adds step counts
(`run_seq`), so a program built from parts costs the sum of its parts, with no label
arithmetic and no simulation lemmas.

## The cost convention

Every statement execution costs one step, and expression evaluation is free.  For a *fixed*
program the expressions occurring in it have bounded size, so this differs from charging by
expression size only by a constant factor — and every complexity class defined here is
closed under constant factors.

## Fidelity

This is a bespoke model, so `P` below means "P with respect to this model".  Relating it to
Turing machines is the invariance thesis, a separate and substantial theorem (for the
λ-calculus it is Forster–Kunze–Roth).  That is not proved here and is not assumed anywhere;
see the README.
-/

namespace Complexity

/-- A store assigns a word to each register. -/
def Store := ℕ → Word

namespace Store

/-- Read a register. -/
def get (s : Store) (r : ℕ) : Word := s r

/-- Write a register. -/
def set (s : Store) (r : ℕ) (w : Word) : Store := fun r' => if r' = r then w else s r'

@[simp] theorem get_set_self (s : Store) (r : ℕ) (w : Word) : (s.set r w).get r = w := by
  simp [get, set]

@[simp] theorem get_set_of_ne (s : Store) {r r' : ℕ} (h : r' ≠ r) (w : Word) :
    (s.set r w).get r' = s.get r' := by
  simp [get, set, h]

/-- The store holding `x` in register `0` and `y` in register `1`, everything else empty.
Machines are fed their input this way, so that a verifier can read its instance and its
certificate without having to take a word apart. -/
def init₂ (x y : Word) : Store := fun r => if r = 0 then x else if r = 1 then y else []

/-- The store holding `x` in register `0`, everything else empty. -/
def init (x : Word) : Store := init₂ x []

@[simp] theorem init₂_zero (x y : Word) : (init₂ x y).get 0 = x := by simp [init₂, get]
@[simp] theorem init₂_one (x y : Word) : (init₂ x y).get 1 = y := by simp [init₂, get]
@[simp] theorem init_zero (x : Word) : (init x).get 0 = x := by simp [init]
@[simp] theorem init_one (x : Word) : (init x).get 1 = [] := by simp [init]

end Store

/-! ### Syntax -/

/-- Expressions.  Every constructor is a constant-time operation on a cons-list. -/
inductive Expr where
  /-- The empty word. -/
  | nil : Expr
  /-- The contents of a register. -/
  | var : ℕ → Expr
  /-- Prepend a bit. -/
  | cons : Bool → Expr → Expr
  /-- Drop the first bit, if any. -/
  | tail : Expr → Expr
  deriving DecidableEq, Inhabited

/-- Tests.  Both are constant-time. -/
inductive Test where
  /-- The register holds the empty word. -/
  | isNil : ℕ → Test
  /-- The register is nonempty.  Without this, `loop` can only mean "while empty" and no
  useful loop is expressible — the model would be crippled. -/
  | notNil : ℕ → Test
  /-- The register is nonempty and its first bit is `true`. -/
  | headTrue : ℕ → Test
  deriving DecidableEq, Inhabited

/-- Statements. -/
inductive Stmt where
  /-- Do nothing. -/
  | skip : Stmt
  /-- Assign an expression to a register. -/
  | assign : ℕ → Expr → Stmt
  /-- Sequential composition. -/
  | seq : Stmt → Stmt → Stmt
  /-- Conditional. -/
  | branch : Test → Stmt → Stmt → Stmt
  /-- Loop while the condition holds. -/
  | loop : Test → Stmt → Stmt
  deriving DecidableEq, Inhabited

/-! ### Semantics -/

/-- Expression evaluation.  Total, and free of charge. -/
def Expr.eval (s : Store) : Expr → Word
  | .nil => []
  | .var r => s.get r
  | .cons b e => b :: e.eval s
  | .tail e => (e.eval s).tail

/-- Condition evaluation. -/
def Test.eval (s : Store) : Test → Bool
  | .isNil r => (s.get r).isEmpty
  | .notNil r => !(s.get r).isEmpty
  | .headTrue r => match s.get r with
    | [] => false
    | b :: _ => b

/-- Fuel-indexed big-step semantics.  Returns the final store and the number of statement
executions.  `none` means the fuel ran out; it does *not* mean divergence, which is why
`run_mono` below matters. -/
def Stmt.run : Stmt → Store → ℕ → Option (Store × ℕ)
  | _, _, 0 => none
  | .skip, s, _ + 1 => some (s, 1)
  | .assign r e, s, _ + 1 => some (s.set r (e.eval s), 1)
  | .seq a b, s, f + 1 =>
      match a.run s f with
      | none => none
      | some (s', n) =>
        match b.run s' f with
        | none => none
        | some (s'', m) => some (s'', n + m + 1)
  | .branch c t e, s, f + 1 =>
      if c.eval s then
        match t.run s f with
        | none => none
        | some (s', n) => some (s', n + 1)
      else
        match e.run s f with
        | none => none
        | some (s', n) => some (s', n + 1)
  | .loop c body, s, f + 1 =>
      if c.eval s then
        match body.run s f with
        | none => none
        | some (s', n) =>
          match (Stmt.loop c body).run s' f with
          | none => none
          | some (s'', m) => some (s'', n + m + 1)
      else some (s, 1)

@[simp] theorem run_zero (p : Stmt) (s : Store) : p.run s 0 = none := by
  cases p <;> rfl

@[simp] theorem run_skip (s : Store) (f : ℕ) : Stmt.skip.run s (f + 1) = some (s, 1) := rfl

@[simp] theorem run_assign (r : ℕ) (e : Expr) (s : Store) (f : ℕ) :
    (Stmt.assign r e).run s (f + 1) = some (s.set r (e.eval s), 1) := rfl

theorem run_seq (a b : Stmt) (s : Store) (f : ℕ) :
    (Stmt.seq a b).run s (f + 1) =
      match a.run s f with
      | none => none
      | some (s', n) =>
        match b.run s' f with
        | none => none
        | some (s'', m) => some (s'', n + m + 1) := rfl

theorem run_branch (c : Test) (t e : Stmt) (s : Store) (f : ℕ) :
    (Stmt.branch c t e).run s (f + 1) =
      if c.eval s then
        match t.run s f with
        | none => none
        | some (s', n) => some (s', n + 1)
      else
        match e.run s f with
        | none => none
        | some (s', n) => some (s', n + 1) := rfl

theorem run_loop (c : Test) (body : Stmt) (s : Store) (f : ℕ) :
    (Stmt.loop c body).run s (f + 1) =
      if c.eval s then
        match body.run s f with
        | none => none
        | some (s', n) =>
          match (Stmt.loop c body).run s' f with
          | none => none
          | some (s'', m) => some (s'', n + m + 1)
      else some (s, 1) := rfl

/-- **Fuel monotonicity.**  A successful run stays successful, with the same result and the
same step count, when given more fuel.  This is what makes the step count a well-defined
function of the program and input rather than of the fuel, and it is used everywhere. -/
theorem run_mono : ∀ (f : ℕ) (p : Stmt) (s : Store) (res : Store × ℕ) (f' : ℕ),
    p.run s f = some res → f ≤ f' → p.run s f' = some res := by
  intro f
  induction f with
  | zero => intro p s res f' h; simp at h
  | succ f ih =>
    intro p s res f' h hle
    obtain ⟨f'', rfl⟩ : ∃ k, f' = k + 1 := by
      cases f' with
      | zero => omega
      | succ k => exact ⟨k, rfl⟩
    have hle' : f ≤ f'' := by omega
    cases p with
    | skip => simpa using h
    | assign r e => simpa using h
    | seq a b =>
        rw [run_seq] at h
        cases ha : a.run s f with
        | none => simp [ha] at h
        | some p₁ =>
            obtain ⟨s', n⟩ := p₁
            simp only [ha] at h
            cases hb : b.run s' f with
            | none => simp [hb] at h
            | some p₂ =>
                obtain ⟨s'', m⟩ := p₂
                simp only [hb] at h
                simp only [run_seq, ih a s _ f'' ha hle', ih b s' _ f'' hb hle']
                exact h
    | branch c t e =>
        rw [run_branch] at h
        by_cases hc : c.eval s
        · simp only [hc, if_true] at h
          cases ht : t.run s f with
          | none => simp [ht] at h
          | some p₁ =>
              obtain ⟨s', n⟩ := p₁
              simp only [ht] at h
              simp only [run_branch, hc, if_true, ih t s _ f'' ht hle']
              exact h
        · simp only [hc, if_false, Bool.false_eq_true] at h
          cases he : e.run s f with
          | none => simp [he] at h
          | some p₁ =>
              obtain ⟨s', n⟩ := p₁
              simp only [he] at h
              simp only [run_branch, hc, if_false, Bool.false_eq_true, ih e s _ f'' he hle']
              exact h
    | loop c body =>
        rw [run_loop] at h
        by_cases hc : c.eval s
        · simp only [hc, if_true] at h
          cases hb : body.run s f with
          | none => simp [hb] at h
          | some p₁ =>
              obtain ⟨s', n⟩ := p₁
              simp only [hb] at h
              cases hl : (Stmt.loop c body).run s' f with
              | none => simp [hl] at h
              | some p₂ =>
                  obtain ⟨s'', m⟩ := p₂
                  simp only [hl] at h
                  simp only [run_loop, hc, if_true, ih body s _ f'' hb hle',
                    ih (Stmt.loop c body) s' _ f'' hl hle']
                  exact h
        · simp only [hc, if_false, Bool.false_eq_true] at h
          simp only [run_loop, hc, if_false, Bool.false_eq_true]
          exact h

/-- Two successful runs of the same program on the same store agree, whatever the fuel. -/
theorem run_det {p : Stmt} {s : Store} {r₁ r₂ : Store × ℕ} {f₁ f₂ : ℕ}
    (h₁ : p.run s f₁ = some r₁) (h₂ : p.run s f₂ = some r₂) : r₁ = r₂ := by
  have e₁ := run_mono f₁ p s r₁ (max f₁ f₂) h₁ (le_max_left _ _)
  have e₂ := run_mono f₂ p s r₂ (max f₁ f₂) h₂ (le_max_right _ _)
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- The step count of a `seq` is the sum of its parts, plus one.  This is the property the
whole model is chosen for: cost is compositional, with no simulation overhead. -/
theorem steps_seq {a b : Stmt} {s s' s'' : Store} {n m f : ℕ}
    (ha : a.run s f = some (s', n)) (hb : b.run s' f = some (s'', m)) :
    (Stmt.seq a b).run s (f + 1) = some (s'', n + m + 1) := by
  simp only [run_seq, ha, hb]

/-! ### A first program

Erasing a register, with its exact step count.  This is the smallest program with a loop,
and it is here to demonstrate that the model supports one: the cost of a loop is the sum of
its iterations, each accounted for separately, and the fuel needed is linear in the data.
It is also the first entry of the library that `Complexity.ReductionsComputable` needs. -/

/-- The identity program: copy register `0` to itself. -/
def idProg : Stmt := Stmt.assign 0 (Expr.var 0)

/-- Erase a register: `while r is nonempty, r := tail r`. -/
def eraseProg (r : ℕ) : Stmt :=
  Stmt.loop (Test.notNil r) (Stmt.assign r (Expr.tail (Expr.var r)))

/-- `eraseProg` empties its register in exactly `2|w| + 1` steps, touching nothing else. -/
theorem eraseProg_run (r : ℕ) : ∀ (w : Word) (s : Store), s.get r = w →
    ∃ s', (eraseProg r).run s (w.length + 1) = some (s', 2 * w.length + 1) ∧
      s'.get r = [] ∧ ∀ r', r' ≠ r → s'.get r' = s.get r' := by
  intro w
  induction w with
  | nil =>
      intro s hs
      refine ⟨s, ?_, by simp [hs], fun _ _ => rfl⟩
      simp only [eraseProg, List.length_nil]
      rw [run_loop]
      simp [Test.eval, hs]
  | cons b bs ih =>
      intro s hs
      have hne : (Test.notNil r).eval s = true := by simp [Test.eval, hs]
      obtain ⟨s'', hrun, hnil, hframe⟩ := ih (s.set r bs) (by simp)
      simp only [eraseProg] at hrun ⊢
      refine ⟨s'', ?_, hnil, fun r' hr' => ?_⟩
      · have hbody : (Stmt.assign r (Expr.tail (Expr.var r))).run s (bs.length + 1)
            = some (s.set r bs, 1) := by
          rw [run_assign]; simp [Expr.eval, hs]
        have hlen : (b :: bs).length + 1 = (bs.length + 1) + 1 := by simp
        rw [hlen, run_loop, if_pos hne]
        simp only [hbody, hrun, List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]
        omega
      · rw [hframe r' hr', Store.get_set_of_ne _ hr']

end Complexity
