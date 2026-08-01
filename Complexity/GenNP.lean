/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Computable

/-!
# The generic `NP`-complete problem

`GenNP` — bounded halting with a certificate — is the cheapest possible `NP`-hard problem,
because its hardness proof is essentially a repackaging of the definition of `NP`: an
instance of `GenNP` *is* a verifier together with an input and a budget, so the reduction
from an arbitrary `L ∈ NP` just writes down `L`'s own verifier.

This is the problem Gäher and Kunze call `GenNP`, whose `NP`-hardness their line-count table
puts at 273 lines — against roughly eleven thousand for the rest of the road to SAT.  Having
it means the vocabulary of `Complexity.Computable` is not vacuous.

## Two budgets, not one

An instance carries *two* unary budgets: `m` bounds the certificate length and `n` bounds the
running time.  Collapsing them into one breaks the theorem.  The forward direction wants the
budget to be large (big enough for the verifier to finish, which may take far longer than the
certificate is long); the backward direction wants it small (a certificate found in the
`GenNP` instance must be short enough to serve as a certificate for `L`).  A single budget
cannot do both, and the certificate bound has to be transported exactly.

## What is and is not proved here

Proved, unconditionally: the reduction map is correct — `x ∈ L ↔ genReduction … x ∈ GenNP` —
for every `L ∈ NP`.  That is the mathematical content.

Not proved: that the reduction map is computable by a program of this model in polynomial
time.  It is carried as the explicit hypothesis `ReductionsComputable`.  Discharging it needs
concrete programs for *pad with `1ⁿ`*, *double a word*, and *concatenate* — routine plumbing,
but without an extraction tactic each costs a hand-written loop with an invariant and a step
count.  This is exactly the case for building that tactic before building more reductions.
-/

namespace Complexity

/-- An encoding of programs as words.  Any injection will do; `Stmt` is countable, so one
exists, and constructing a concrete one is routine boilerplate. -/
structure ProgEnc where
  /-- Programs as words. -/
  encode : Stmt → Word
  /-- The partial inverse, junk elsewhere. -/
  decode : Word → Stmt
  /-- Round-trip. -/
  decode_encode : ∀ p, decode (encode p) = p

/-- `p` accepts the pair `(x, w)` within `n` steps. -/
def AcceptsWithin (p : Stmt) (x w : Word) (n : ℕ) : Prop :=
  ∃ out steps, Halts p (Store.init₂ x w) out steps ∧ steps ≤ n ∧ out ≠ []

/-- **The generic problem.**  An instance is a program `c`, an input `x`, a certificate-length
budget `m` and a time budget `n`, the last two in unary; it is a yes-instance when some
certificate of length at most `|m|` makes `c` accept within `|n|` steps.

The budgets are unary so that "simulate for `|n|` steps" is polynomial in the instance
length — the standard device, and the reason `GenNP` is in `NP` at all. -/
def GenNP (E : ProgEnc) : Lang :=
  {z | ∃ c a m n : Word, z = pair c (pair a (pair m n)) ∧
        ∃ w : Word, w.length ≤ m.length ∧ AcceptsWithin (E.decode c) a w n.length}

/-- The reduction map witnessing that `GenNP` is `NP`-hard: send `x` to the instance
consisting of `L`'s verifier, `x` itself, `L`'s own certificate bound, and a time budget big
enough for the verifier to finish. -/
def genReduction (E : ProgEnc) (p : Stmt) (q T : ℕ → ℕ) (x : Word) : Word :=
  pair (E.encode p) (pair x (pair (unary (q x.length)) (unary (T x.length))))

/-- **Correctness of the reduction.**  Unconditional, and the whole mathematical content of
`GenNP`-hardness.

Note that the certificate bound `q` is transported *unchanged* — see the note above on why a
single budget will not do — while the time budget only has to be large enough. -/
theorem mem_genNP_iff (E : ProgEnc) {L : Lang} {R : Word → Word → Prop} {p : Stmt}
    {t q T : ℕ → ℕ} (ht : PolyTime t)
    (hver : Decides₂ p R t)
    (hL : ∀ x : Word, x ∈ L ↔ ∃ w : Word, w.length ≤ q x.length ∧ R x w)
    (hT : ∀ n, t (n + q n) ≤ T n) (x : Word) :
    x ∈ L ↔ genReduction E p q T x ∈ GenNP E := by
  constructor
  · -- A certificate for `L` is a certificate for the `GenNP` instance.
    intro hx
    obtain ⟨w, hwlen, hRxw⟩ := (hL x).1 hx
    refine ⟨E.encode p, x, unary (q x.length), unary (T x.length), rfl, w, by simpa using hwlen, ?_⟩
    rw [E.decode_encode]
    obtain ⟨out, steps, hhalt, hsteps, hiff⟩ := hver (Store.init₂ x w)
    simp only [Store.init₂_zero, Store.init₂_one] at hhalt hsteps hiff
    refine ⟨out, steps, hhalt, ?_, hiff.1 hRxw⟩
    calc steps ≤ t (x.length + w.length) := hsteps
      _ ≤ t (x.length + q x.length) := ht.mono (Nat.add_le_add_left hwlen _)
      _ ≤ T x.length := hT _
      _ = (unary (T x.length)).length := (length_unary _).symm
  · -- Conversely, a certificate for the `GenNP` instance is one for `L`.
    rintro ⟨c, a, m, n, heq, w, hwlen, hacc⟩
    obtain ⟨hc, hrest⟩ := pair_inj heq
    obtain ⟨ha, hmn⟩ := pair_inj hrest
    obtain ⟨hm, -⟩ := pair_inj hmn
    subst hc; subst ha; subst hm
    rw [E.decode_encode] at hacc
    obtain ⟨out, steps, hhalt, -, hne⟩ := hacc
    obtain ⟨out', steps', hhalt', -, hiff⟩ := hver (Store.init₂ x w)
    simp only [Store.init₂_zero, Store.init₂_one] at hhalt' hiff
    obtain ⟨hout, -⟩ := Halts.unique hhalt hhalt'
    exact (hL x).2 ⟨w, by simpa using hwlen, hiff.2 (hout ▸ hne)⟩

/-- The one obligation `GenNP`-hardness leaves: each reduction map is computable in
polynomial time.  Each such map pads its input with `1ⁿ` and pairs it with a constant, so
this is plumbing rather than mathematics — but it needs concrete programs. -/
def ReductionsComputable (E : ProgEnc) : Prop :=
  ∀ (p : Stmt) (q T : ℕ → ℕ), PolyTime q → PolyTime T →
    ∃ (prog : Stmt) (u : ℕ → ℕ), PolyTime u ∧ Computes prog (genReduction E p q T) u

/-- **`GenNP` is `NP`-hard**, given that its reduction maps are computable. -/
theorem genNP_hard (E : ProgEnc) (H : ReductionsComputable E) : NPHard (GenNP E) := by
  rintro L ⟨R, p, t, q, ht, hq, hver, hL⟩
  have hmono : Monotone (fun n => n + q n) := fun a b hab => Nat.add_le_add hab (hq.mono hab)
  have hTpoly : PolyTime (fun n => t (n + q n)) :=
    ⟨(isPolyBounded_id.add hq.poly).comp ht.poly ht.mono, fun _ _ hab => ht.mono (hmono hab)⟩
  obtain ⟨prog, u, hu, hcomp⟩ := H p q (fun n => t (n + q n)) hq hTpoly
  exact ⟨genReduction E p q (fun n => t (n + q n)), prog, u, hu, hcomp,
    fun x => mem_genNP_iff E ht hver hL (fun _ => le_rfl) x⟩

end Complexity
