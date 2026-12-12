/-
Copyright (c) 2026 complexity-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: complexity-lean contributors
-/
import Complexity.Models.While

/-!
# Comparing the instance length and certificate length

This verifier reads no register except 0 and 1. Each iteration removes the head of both
words; taking the tail of the empty word is harmless. The loop stops precisely when the
instance is exhausted. It leaves the unmatched suffix of the certificate in register 1.
-/

namespace Complexity.Models

private def stripBody : Stmt :=
  .seq (.assign 0 (.tail (.var 0))) (.assign 1 (.tail (.var 1)))

private def stripLoop : Stmt := .loop (.notNil 0) stripBody

/-- Return the part of register 1 left after matching one bit to each bit of register 0. -/
def longerProg : Stmt := .seq stripLoop (.assign 0 (.var 1))

private def stripFuel : Word → ℕ
  | [] => 1
  | _ :: xs => xs.length + 3

private theorem stripLoop_run (x w : Word) (s : Store) (h₀ : s.get 0 = x) (h₁ : s.get 1 = w) :
    ∃ s' : Store, s'.get 1 = w.drop x.length ∧ ∀ f : ℕ,
      stripLoop.run s f = if stripFuel x ≤ f then some (s', 4 * x.length + 1) else none := by
  induction x generalizing w s with
  | nil =>
      refine ⟨s, by simpa using h₁, ?_⟩
      rintro (_ | f)
      · simp [stripFuel]
      · simp [stripFuel, stripLoop, run_loop, Test.eval, h₀]
  | cons b xs ih =>
      let next := (s.set 0 xs).set 1 w.tail
      obtain ⟨s', hout, hrun⟩ := ih w.tail next (by simp [next]) (by simp [next])
      refine ⟨s', ?_, ?_⟩
      · rw [hout]
        cases w <;> simp
      intro f
      have htest : (Test.notNil 0).eval s = true := by simp [Test.eval, h₀]
      match f with
      | 0 => simp [stripFuel]
      | 1 => simp [stripFuel, stripLoop, run_loop, htest]
      | 2 => simp [stripFuel, stripLoop, run_loop, htest, stripBody, run_seq]
      | k + 3 =>
          have hbody : stripBody.run s (k + 2) = some (next, 3) := by
            simp [stripBody, run_seq, Expr.eval, h₀, h₁, next]
          have hf : stripFuel xs ≤ k + 2 ↔ xs.length ≤ k := by
            cases xs <;> simp [stripFuel]
          unfold stripLoop at hrun ⊢
          rw [run_loop]
          simp only [htest, hbody, hrun, hf, stripFuel.eq_2, List.length_cons]
          by_cases h : xs.length ≤ k <;> simp [h]
          omega

/-- Exact output, number of steps, and minimal fuel, from *any* initial store.
The outer sequence needs one fuel level. An empty instance takes only one more;
otherwise the innermost loop iteration needs two extra levels for its body. -/
theorem longerProg_run (x w : Word) (s : Store) (h₀ : s.get 0 = x) (h₁ : s.get 1 = w) :
    ∃ s' : Store, s'.get 0 = w.drop x.length ∧ ∀ f : ℕ,
      longerProg.run s f = if (if x = [] then 2 else x.length + 3) ≤ f
        then some (s', 4 * x.length + 3) else none := by
  obtain ⟨s', hout, hrun⟩ := stripLoop_run x w s h₀ h₁
  refine ⟨s'.set 0 (s'.get 1), by simp [hout], ?_⟩
  have hf : (if x = [] then 2 else x.length + 3) = stripFuel x + 1 := by
    cases x <;> simp [stripFuel]
  intro f
  rw [hf]
  match f with
  | 0 => simp
  | 1 => cases x <;> simp [longerProg, run_seq, hrun, stripFuel]
  | k + 2 =>
      by_cases h : stripFuel x ≤ k + 1 <;> simp [longerProg, run_seq, hrun, h, Expr.eval]

/-- Linear upper bound in the combined input size. -/
theorem longerProg_time : PolyTime (fun n => 4 * n + 3) := by
  refine ⟨⟨4, 1, fun n => ?_⟩, fun a b h => ?_⟩
  · simp; omega
  · omega

/-- A fixed verifier for strict comparison of word lengths. -/
theorem longerProg_decides :
    Decides₂ whileModel longerProg (fun x w => x.length < w.length) (fun n => 4 * n + 3) := by
  intro x w
  refine ⟨w.drop x.length, ?_, ?_⟩
  · intro s h₀ h₁
    obtain ⟨s', hout, hrun⟩ := longerProg_run x w s h₀ h₁
    refine ⟨x.length + 3, s', 4 * x.length + 3, by dsimp; omega, ?_, hout⟩
    rw [hrun]
    cases x <;> simp
  · simp

end Complexity.Models
