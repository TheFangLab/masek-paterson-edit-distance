/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Logic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sanity Example: Summing an Array on the Word RAM

A deep-embedded program summing array `"a"` into register `"acc"`, with a machine-checked proof
of functional correctness **and** of the running-time bound `13 n + 8` (for `n = size a`), under
the word-size hypotheses `n < W` and `n * B < W` (every entry is at most `B`).
-/

namespace MasekPaterson.WRAM.Examples

open MasekPaterson.WRAM

/-- `i := 0; acc := 0; while i < size a do (acc := acc + a[i]; i := i + 1)`. -/
def sumProg : Com :=
  .assign "i" 0 ;;
  .assign "acc" 0 ;;
  .while (Exp.lt (.var "i") (.size "a"))
    (.assign "acc" (Exp.var "acc" + Exp.load "a" (.var "i")) ;;
     .assign "i" (Exp.var "i" + 1))

/-- Correctness and running time of `sumProg`. -/
theorem sumProg_runs (W B : ℕ) (s : State)
    (hB : ∀ j, (s.arrs "a").read j ≤ B)
    (hW : (s.arrs "a").size * B < W) (hn : (s.arrs "a").size < W) :
    Runs W sumProg s
      (fun s' => s'.vars "acc" = ∑ j ∈ Finset.range (s.arrs "a").size, (s.arrs "a").read j)
      (13 * (s.arrs "a").size + 8) := by
  set a := s.arrs "a" with ha
  set n := a.size with hnDef
  clear_value n
  -- loop invariant before the `k`-th test
  let I : ℕ → State → Prop := fun k s' =>
    s'.vars "i" = k ∧ s'.arrs = s.arrs ∧
      s'.vars "acc" = ∑ j ∈ Finset.range k, a.read j ∧ s'.vars "acc" ≤ k * B
  have hloop : ∀ s₀, I 0 s₀ →
      Runs W (.while (Exp.lt (.var "i") (.size "a"))
        (.assign "acc" (Exp.var "acc" + Exp.load "a" (.var "i")) ;;
         .assign "i" (Exp.var "i" + 1))) s₀ (I n) (n * (3 + 1 + 9) + 3 + 1) := by
    intro s₀ h0
    refine runs_while n 3 9 I ?_ ?_ h0
    · rintro k hk s' ⟨hi, harr, hacc, haccB⟩
      have hkB : k * B ≤ n * B := Nat.mul_le_mul_right B hk.le
      have hBn : B ≤ n * B := Nat.le_mul_of_pos_left B (by omega)
      have hread : a.read k ≤ B := hB k
      have hsucc : k * B + B = (k + 1) * B := (Nat.succ_mul k B).symm
      have ha' : s'.arrs "a" = a := by rw [harr]
      refine ⟨?_, ?_, ?_⟩
      · simp [Exp.eval, BinOp.eval, hi, ha', ← hnDef, hk]
      · simp [Exp.cost, Exp.eval, hi, ha', ← hnDef, words_of_lt (show k < W by omega),
          words_of_lt hn]
      · refine (runs_seq (Q₁ := fun s₁ => s₁ = s'.setVar "acc" (s'.vars "acc" + a.read k))
          (T₁ := 5) (T₂ := 4) ?_ ?_).mono (fun _ h => h) (by omega)
        · refine runs_assign ?_ ?_
          · simp [Exp.eval, BinOp.eval, hi, ha']
          · simp [Exp.cost, Exp.eval, hi, ha', words_of_lt (show k < W by omega),
              words_of_lt (show s'.vars "acc" < W by omega),
              words_of_lt (show a.read k < W by omega)]
        · rintro s₁ rfl
          refine runs_assign ?_ ?_
          · refine ⟨by simp [Exp.eval, BinOp.eval, hi], by simp [harr], ?_, ?_⟩
            · simp [Exp.eval, Finset.sum_range_succ, hacc]
            · simp only [State.setVar_vars, Exp.eval]
              simp
              omega
          · simp [Exp.cost, Exp.eval, hi, words_of_lt (show k < W by omega),
              words_of_lt (show 1 < W by omega)]
    · rintro s' ⟨hi, harr, -, -⟩
      have ha' : s'.arrs "a" = a := by rw [harr]
      refine ⟨by simp [Exp.eval, BinOp.eval, hi, ha', ← hnDef], ?_⟩
      simp [Exp.cost, Exp.eval, hi, ha', ← hnDef, words_of_lt hn]
  refine (runs_seq (Q₁ := fun s₁ => s₁ = s.setVar "i" 0) (T₁ := 2) ?_ ?_).mono
    (fun s' h => h) (show 2 + (2 + (n * (3 + 1 + 9) + 3 + 1)) ≤ 13 * n + 8 by omega)
  · exact runs_assign (by simp [Exp.eval]) (by simp [Exp.cost])
  · rintro s₁ rfl
    refine runs_seq (Q₁ := fun s₂ => s₂ = (s.setVar "i" 0).setVar "acc" 0) (T₁ := 2) ?_ ?_
    · exact runs_assign (by simp [Exp.eval]) (by simp [Exp.cost])
    · rintro s₂ rfl
      refine (hloop ((s.setVar "i" 0).setVar "acc" 0) ⟨by simp, rfl, by simp, by simp⟩).mono
        ?_ le_rfl
      rintro s' ⟨-, -, hacc, -⟩
      exact hacc

/-- Concrete run: the interpreter-free semantics agrees with a small instance. -/
example : Runs 1000 sumProg ⟨fun _ => 0, fun A => if A = "a" then ⟨3, fun i => i + 1⟩ else .empty⟩
    (fun s' => s'.vars "acc" = 6) 47 := by
  refine (sumProg_runs 1000 3 _ ?_ (by decide) (by decide)).mono ?_ (by decide)
  · intro j; simp [RArr.read]; split_ifs <;> omega
  · intro s' h; rw [h]; decide

end MasekPaterson.WRAM.Examples
