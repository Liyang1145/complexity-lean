/-
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Álvaro Begué
-/
import Complexity.Class

/-!
# Bounded halting with a certificate, over an arbitrary model

The correctness of the proposed hardness reduction for `GenNP` is a repackaging of the
verifier definition of `NP`: an instance *is* a verifier
together with an input and budgets, so the reduction from an arbitrary `L ∈ NP` just writes
down `L`'s own verifier.  Gäher and Kunze's line-count table puts their version at 273 lines,
against roughly eleven thousand for the rest of the road to SAT.

Now that `Model` carries an injective `encode`, the separate `ProgEnc` structure the previous
version needed is gone: `Model.decode` is recovered from injectivity by choice.  That is one
small piece of evidence that the interface was cut in the right place.

## Two budgets, not one

An instance carries *two* unary budgets: `m` bounds the certificate length and `n` bounds the
running time.  Collapsing them breaks the theorem.  The forward direction wants the budget
large (the verifier may take far longer than the certificate is long); the backward direction
wants it tight (a certificate found in the `GenNP` instance must be short enough to serve as a
certificate for `L`).  A single budget cannot do both.
-/

namespace Complexity

variable (M : Model)

open scoped Classical in
/-- Decoding a program from its encoding, by choice.  Junk off the image of `encode`. -/
noncomputable def Model.decode (c : Word) : M.Program :=
  if h : ∃ p, M.encode p = c then h.choose else M.idProgram

theorem Model.decode_encode (p : M.Program) : M.decode (M.encode p) = p := by
  classical
  have h : ∃ q, M.encode q = M.encode p := ⟨p, rfl⟩
  simp only [Model.decode, dif_pos h]
  exact M.encode_injective h.choose_spec

/-- `p` accepts the pair `(x, w)` within `n` steps. -/
def AcceptsWithin (p : M.Program) (x w : Word) (n : ℕ) : Prop :=
  ∃ out, M.Halts p x w out n ∧ out ≠ []

/-- **The generic problem.**  An instance is a program `c`, an input `a`, a certificate-length
budget `m` and a time budget `n`, the last two in unary. -/
noncomputable def GenNP : Lang :=
  {z | ∃ c a m n : Word, z = pair c (pair a (pair m n)) ∧
        ∃ w : Word, w.length ≤ m.length ∧ AcceptsWithin M (M.decode c) a w n.length}

/-- The proposed reduction map: send `x` to the instance consisting of `L`'s
verifier, `x` itself, `L`'s own certificate bound, and a time budget large enough. -/
def genReduction (p : M.Program) (q T : ℕ → ℕ) (x : Word) : Word :=
  pair (M.encode p) (pair x (pair (unary (q x.length)) (unary (T x.length))))

/-- **Correctness of the reduction.**  Unconditional, and the whole mathematical content of
`GenNP`-hardness.  The certificate bound `q` is transported unchanged. -/
theorem mem_genNP_iff {L : Lang} {R : Word → Word → Prop} {p : M.Program}
    {t q T : ℕ → ℕ} (ht : PolyTime t)
    (hver : Decides₂ M p R t)
    (hL : ∀ x : Word, x ∈ L ↔ ∃ w : Word, w.length ≤ q x.length ∧ R x w)
    (hT : ∀ n, t (n + q n) ≤ T n) (x : Word) :
    x ∈ L ↔ genReduction M p q T x ∈ GenNP M := by
  constructor
  · intro hx
    obtain ⟨w, hwlen, hRxw⟩ := (hL x).1 hx
    refine ⟨M.encode p, x, unary (q x.length), unary (T x.length), rfl, w,
      by simpa using hwlen, ?_⟩
    rw [M.decode_encode]
    obtain ⟨out, hhalt, hiff⟩ := hver x w
    refine ⟨out, ?_, hiff.1 hRxw⟩
    refine M.halts_mono hhalt ?_
    calc t (x.length + w.length) ≤ t (x.length + q x.length) :=
          ht.mono (Nat.add_le_add_left hwlen _)
      _ ≤ T x.length := hT _
      _ = (unary (T x.length)).length := (length_unary _).symm
  · rintro ⟨c, a, m, n, heq, w, hwlen, hacc⟩
    obtain ⟨hc, hrest⟩ := pair_inj heq
    obtain ⟨ha, hmn⟩ := pair_inj hrest
    obtain ⟨hm, -⟩ := pair_inj hmn
    subst hc; subst ha; subst hm
    rw [M.decode_encode] at hacc
    obtain ⟨out, hhalt, hne⟩ := hacc
    obtain ⟨out', hhalt', hiff⟩ := hver x w
    have hout : out = out' := M.halts_out_unique hhalt hhalt'
    exact (hL x).2 ⟨w, by simpa using hwlen, hiff.2 (hout ▸ hne)⟩

/-- The hypothesis that all the proposed `GenNP` reduction maps have
polynomial-time programs. Despite the bounds required by `PolyTime`, this
quantifies over exact budgets that may encode arbitrary sets. The hypothesis
is refuted in `Complexity.GenNP.Obstruction`; an implementation of the
padding operations alone cannot discharge it. -/
def ReductionsComputable : Prop :=
  ∀ (p : M.Program) (q T : ℕ → ℕ), PolyTime q → PolyTime T →
    ∃ (prog : M.Program) (u : ℕ → ℕ), PolyTime u ∧ Computes M prog (genReduction M p q T) u

/-- **`GenNP` is `NP`-hard**, given that its reduction maps are computable. -/
theorem genNP_hard (H : ReductionsComputable M) : NPHard M (GenNP M) := by
  rintro L ⟨R, p, t, q, ht, hq, hver, hL⟩
  have hmono : Monotone (fun n => n + q n) := fun a b hab => Nat.add_le_add hab (hq.mono hab)
  have hTpoly : PolyTime (fun n => t (n + q n)) :=
    ⟨(isPolyBounded_id.add hq.poly).comp ht.poly ht.mono, fun _ _ hab => ht.mono (hmono hab)⟩
  obtain ⟨prog, u, hu, hcomp⟩ := H p q (fun n => t (n + q n)) hq hTpoly
  exact ⟨genReduction M p q (fun n => t (n + q n)), prog, u, hu, hcomp,
    fun x => mem_genNP_iff M ht hver hL (fun _ => le_rfl) x⟩

end Complexity
