/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Machine

/-!
# Computing within a time bound

## The calling convention

* **Input** is register `0`; a certificate, when there is one, is register `1`.
* **Output** is register `0`.
* **Acceptance** is a nonempty output.
* A program is required to behave correctly *from an arbitrary initial store*, depending
  only on the registers that hold its input.

The last clause is the load-bearing one.  It says a program may not rely on its scratch
registers starting empty — it must initialize what it uses.  Any compiled program satisfies
this, and it is exactly what makes composition free: after running `p`, the store is full of
`p`'s leftovers, and `q` must not care.  The alternative is a syntactic frame rule (a
"registers used" analysis plus a lemma that runs agree on stores agreeing there), which is
perhaps 150 lines and buys nothing else.

Feeding the instance and the certificate to *separate registers* is the other deliberate
choice.  A single-word input would force every verifier to begin by splitting a paired word,
which needs a concrete program and a timing proof before anything at all can be stated.
-/

namespace Complexity

/-- A time bound: polynomially bounded and monotone.  Monotonicity is not a restriction —
any bound can be replaced by its running maximum — and it is what makes bounds compose. -/
structure PolyTime (t : ℕ → ℕ) : Prop where
  /-- Bounded by a polynomial. -/
  poly : IsPolyBounded t
  /-- Nondecreasing. -/
  mono : Monotone t

theorem PolyTime.add {t u : ℕ → ℕ} (ht : PolyTime t) (hu : PolyTime u) :
    PolyTime (fun n => t n + u n) :=
  ⟨ht.poly.add hu.poly, fun _ _ h => Nat.add_le_add (ht.mono h) (hu.mono h)⟩

theorem PolyTime.succ {t : ℕ → ℕ} (ht : PolyTime t) : PolyTime (fun n => t n + 1) :=
  ⟨ht.poly.add (isPolyBounded_const 1), fun _ _ h => Nat.add_le_add_right (ht.mono h) 1⟩

theorem PolyTime.comp {t u : ℕ → ℕ} (ht : PolyTime t) (hu : PolyTime u) :
    PolyTime (fun n => u (t n)) :=
  ⟨ht.poly.comp hu.poly hu.mono, fun _ _ h => hu.mono (ht.mono h)⟩

theorem polyTime_id_succ : PolyTime (fun n => n + 1) :=
  ⟨isPolyBounded_id.add (isPolyBounded_const 1), fun _ _ h => Nat.add_le_add_right h 1⟩

/-! ### Halting -/

/-- `p`, started in store `s`, halts with `out` in register `0` after `steps` steps. -/
def Halts (p : Stmt) (s : Store) (out : Word) (steps : ℕ) : Prop :=
  ∃ f s', p.run s f = some (s', steps) ∧ s'.get 0 = out

/-- The result and the step count are determined by the program and the initial store. -/
theorem Halts.unique {p : Stmt} {s : Store} {o₁ o₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : Halts p s o₁ n₁) (h₂ : Halts p s o₂ n₂) : o₁ = o₂ ∧ n₁ = n₂ := by
  obtain ⟨f₁, s₁, e₁, g₁⟩ := h₁
  obtain ⟨f₂, s₂, e₂, g₂⟩ := h₂
  have h := run_det e₁ e₂
  have hs : s₁ = s₂ := congrArg Prod.fst h
  have hn : n₁ = n₂ := congrArg Prod.snd h
  exact ⟨by rw [← g₁, ← g₂, hs], hn⟩

/-! ### Deciding and computing

Each predicate quantifies over the whole initial store and reads the input out of it, which
is the calling convention described above. -/

/-- `p` decides `L` in time `t` of the instance length. -/
def Decides (p : Stmt) (L : Lang) (t : ℕ → ℕ) : Prop :=
  ∀ s : Store, ∃ out steps, Halts p s out steps ∧
    steps ≤ t (s.get 0).length ∧ (s.get 0 ∈ L ↔ out ≠ [])

/-- `p` decides the two-argument relation `R` in time `t` of the combined length. -/
def Decides₂ (p : Stmt) (R : Word → Word → Prop) (t : ℕ → ℕ) : Prop :=
  ∀ s : Store, ∃ out steps, Halts p s out steps ∧
    steps ≤ t ((s.get 0).length + (s.get 1).length) ∧ (R (s.get 0) (s.get 1) ↔ out ≠ [])

/-- `p` computes the word function `g` in time `t`.

The output-length bound is bundled in.  In this model it is *derivable* from the time bound
— one statement grows a register by at most the number of `cons` nodes in its expression,
a constant of the program — but bundling it keeps `polyReducible_trans` independent of that
counting argument.  Deriving it is the natural next lemma. -/
structure Computes (p : Stmt) (g : Word → Word) (t : ℕ → ℕ) : Prop where
  /-- Halts with the right answer, fast enough, from any initial store. -/
  runs : ∀ s : Store, ∃ steps, Halts p s (g (s.get 0)) steps ∧ steps ≤ t (s.get 0).length
  /-- The output is no longer than the time bound. -/
  out_len : ∀ x : Word, (g x).length ≤ t x.length

/-! ### The classes -/

/-- `L ∈ P`: decidable within a polynomial time bound in this model. -/
def InP (L : Lang) : Prop := ∃ (p : Stmt) (t : ℕ → ℕ), PolyTime t ∧ Decides p L t

/-- `L ∈ NP`: membership is witnessed by a short certificate checkable in polynomial time.

The verifier formulation is chosen over nondeterministic machines deliberately: it needs no
extra semantics, and it is the form every downstream reduction actually consumes. -/
def InNP (L : Lang) : Prop :=
  ∃ (R : Word → Word → Prop) (p : Stmt) (t q : ℕ → ℕ),
    PolyTime t ∧ PolyTime q ∧ Decides₂ p R t ∧
    ∀ x : Word, x ∈ L ↔ ∃ w : Word, w.length ≤ q x.length ∧ R x w

/-- `P ⊆ NP`.  The verifier is the decider, ignoring its certificate. -/
theorem inNP_of_inP {L : Lang} (h : InP L) : InNP L := by
  obtain ⟨p, t, ht, hdec⟩ := h
  refine ⟨fun x _ => x ∈ L, p, t, fun _ => 0, ht,
    ⟨isPolyBounded_const 0, fun _ _ _ => le_rfl⟩, ?_, ?_⟩
  · intro s
    obtain ⟨out, steps, hhalt, hsteps, hiff⟩ := hdec s
    exact ⟨out, steps, hhalt, hsteps.trans (ht.mono (Nat.le_add_right _ _)), hiff⟩
  · intro x
    exact ⟨fun hx => ⟨[], by simp, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

/-! ### Polynomial-time many-one reductions -/

/-- `A ≤ₚ B`. -/
def PolyReducible (A B : Lang) : Prop :=
  ∃ (g : Word → Word) (p : Stmt) (t : ℕ → ℕ),
    PolyTime t ∧ Computes p g t ∧ ∀ x : Word, x ∈ A ↔ g x ∈ B

@[inherit_doc] scoped infix:50 " ≤ₚ " => PolyReducible

/-- The identity program: copy register `0` to itself. -/
def idProg : Stmt := Stmt.assign 0 (Expr.var 0)

theorem computes_idProg : Computes idProg id (fun n => n + 1) := by
  constructor
  · intro s
    refine ⟨1, ⟨1, s.set 0 ((Expr.var 0).eval s), rfl, ?_⟩, ?_⟩
    · simp [Expr.eval]
    · simp
  · intro x; simp

@[refl] theorem polyReducible_refl (A : Lang) : A ≤ₚ A :=
  ⟨id, idProg, fun n => n + 1, polyTime_id_succ, computes_idProg, fun _ => Iff.rfl⟩

/-- Reductions compose.  The composite program is `seq`: no relabelling, and the step counts
simply add.  This is what the structured language was chosen for. -/
theorem polyReducible_trans {A B C : Lang} (hAB : A ≤ₚ B) (hBC : B ≤ₚ C) : A ≤ₚ C := by
  obtain ⟨g, p, t, ht, hp, hg⟩ := hAB
  obtain ⟨h, q, u, hu, hq, hh⟩ := hBC
  refine ⟨fun x => h (g x), Stmt.seq p q, fun n => t n + u (t n) + 1, (ht.add (ht.comp hu)).succ,
    ⟨?_, ?_⟩, ?_⟩
  · intro s
    obtain ⟨n, ⟨f, s', hrun, hout⟩, hn⟩ := hp.runs s
    obtain ⟨m, ⟨fq, s'', hqrun, hqout⟩, hm⟩ := hq.runs s'
    refine ⟨n + m + 1, ⟨max f fq + 1, s'', ?_, ?_⟩, ?_⟩
    · have e1 := run_mono f p _ _ _ hrun (le_max_left f fq)
      have e2 := run_mono fq q _ _ _ hqrun (le_max_right f fq)
      simp only [run_seq, e1, e2]
    · rw [hqout, hout]
    · rw [hout] at hm
      have : m ≤ u (t (s.get 0).length) := hm.trans (hu.mono (hp.out_len _))
      omega
  · intro x
    exact le_trans ((hq.out_len (g x)).trans (hu.mono (hp.out_len x))) (by omega)
  · intro x; rw [hg, hh]

/-! ### Hardness -/

/-- `L` is `NP`-hard: everything in `NP` reduces to it. -/
def NPHard (L : Lang) : Prop := ∀ A : Lang, InNP A → A ≤ₚ L

/-- `L` is `NP`-complete. -/
structure NPComplete (L : Lang) : Prop where
  /-- `L` is itself in `NP`. -/
  mem : InNP L
  /-- Everything in `NP` reduces to `L`. -/
  hard : NPHard L

/-- Hardness transfers along a reduction: the standard way to prove a new problem hard. -/
theorem NPHard.of_reducible {A B : Lang} (hA : NPHard A) (hAB : A ≤ₚ B) : NPHard B :=
  fun C hC => polyReducible_trans (hA C hC) hAB

end Complexity
