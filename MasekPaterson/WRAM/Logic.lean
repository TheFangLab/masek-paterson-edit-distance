/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Basic
import Mathlib.Tactic.Ring

/-!
# Time-Bounded Total-Correctness Logic for the Word RAM

`Runs W c s Q T` states that command `c`, started in state `s`, terminates in a state satisfying
`Q` within time `T`. Because `BigStep` is deterministic (`BigStep.det`), this bound applies to
**the** execution of `c` (`Runs.bigStep`), not merely to some execution.

All rules below are proved sound directly from `BigStep`; nothing in this file is trusted.

## Main Results

* `Runs.bigStep`: soundness — every execution of `c` from `s` satisfies `Q` and takes time `≤ T`.
* `Runs.mono`: consequence rule.
* `runs_skip`, `runs_assign`, `runs_store`, `runs_alloc`, `runs_seq`, `runs_ite`: structural rules.
* `runs_while`: counted-loop rule with a position-indexed invariant.
-/

namespace MasekPaterson.WRAM

variable (W : ℕ)

/-- Time-bounded total correctness: from `s`, `c` terminates in a state satisfying `Q` in time
at most `T`. -/
def Runs (c : Com) (s : State) (Q : State → Prop) (T : ℕ) : Prop :=
  ∃ s' t, BigStep W c s s' t ∧ t ≤ T ∧ Q s'

variable {W}

/-- **Soundness**: if `Runs W c s Q T`, then every (indeed the unique) execution of `c` from `s`
ends in a state satisfying `Q` after time at most `T`. -/
theorem Runs.bigStep {c : Com} {s : State} {Q : State → Prop} {T : ℕ} (h : Runs W c s Q T)
    {s' : State} {t : ℕ} (hexec : BigStep W c s s' t) : t ≤ T ∧ Q s' := by
  obtain ⟨s'', t', hexec', ht', hQ⟩ := h
  obtain ⟨rfl, rfl⟩ := BigStep.det W hexec hexec'
  exact ⟨ht', hQ⟩

/-- Consequence rule: weaken the postcondition and the time bound. -/
theorem Runs.mono {c : Com} {s : State} {Q Q' : State → Prop} {T T' : ℕ}
    (h : Runs W c s Q T) (hQ : ∀ s', Q s' → Q' s') (hT : T ≤ T') : Runs W c s Q' T' := by
  obtain ⟨s', t, hexec, ht, hq⟩ := h
  exact ⟨s', t, hexec, ht.trans hT, hQ s' hq⟩

theorem runs_skip {s : State} {Q : State → Prop} {T : ℕ} (hQ : Q s) (hT : 1 ≤ T) :
    Runs W .skip s Q T :=
  ⟨s, 1, .skip s, hT, hQ⟩

theorem runs_assign {x : Var} {e : Exp} {s : State} {Q : State → Prop} {T : ℕ}
    (hQ : Q (s.setVar x (e.eval s))) (hT : e.cost W s + 1 ≤ T) :
    Runs W (.assign x e) s Q T :=
  ⟨_, _, .assign x e s, hT, hQ⟩

theorem runs_store {A : ArrName} {i e : Exp} {s : State} {Q : State → Prop} {T : ℕ}
    (hQ : Q (s.setArr A ((s.arrs A).write (i.eval s) (e.eval s))))
    (hT : i.cost W s + e.cost W s + max (words W (i.eval s)) (words W (e.eval s)) ≤ T) :
    Runs W (.store A i e) s Q T :=
  ⟨_, _, .store A i e s, hT, hQ⟩

theorem runs_alloc {A : ArrName} {k e : Exp} {s : State} {Q : State → Prop} {T : ℕ}
    (hQ : Q (s.setArr A (RArr.replicate (k.eval s) (e.eval s))))
    (hT : k.cost W s + e.cost W s + k.eval s + max (words W (k.eval s)) (words W (e.eval s)) ≤ T) :
    Runs W (.alloc A k e) s Q T :=
  ⟨_, _, .alloc A k e s, hT, hQ⟩

theorem runs_seq {c₁ c₂ : Com} {s : State} {Q₁ Q₂ : State → Prop} {T₁ T₂ : ℕ}
    (h₁ : Runs W c₁ s Q₁ T₁) (h₂ : ∀ s₁, Q₁ s₁ → Runs W c₂ s₁ Q₂ T₂) :
    Runs W (c₁ ;; c₂) s Q₂ (T₁ + T₂) := by
  obtain ⟨s₁, t₁, hexec₁, ht₁, hq₁⟩ := h₁
  obtain ⟨s₂, t₂, hexec₂, ht₂, hq₂⟩ := h₂ s₁ hq₁
  exact ⟨s₂, t₁ + t₂, .seq hexec₁ hexec₂, Nat.add_le_add ht₁ ht₂, hq₂⟩

theorem runs_ite {b : Exp} {c₁ c₂ : Com} {s : State} {Q : State → Prop} {T T' : ℕ}
    (h₁ : b.eval s ≠ 0 → Runs W c₁ s Q T) (h₂ : b.eval s = 0 → Runs W c₂ s Q T)
    (hT : b.cost W s + 1 + T ≤ T') :
    Runs W (.ite b c₁ c₂) s Q T' := by
  by_cases hb : b.eval s = 0
  · obtain ⟨s', t, hexec, ht, hq⟩ := h₂ hb
    exact ⟨s', _, .ite_false hb hexec, by omega, hq⟩
  · obtain ⟨s', t, hexec, ht, hq⟩ := h₁ hb
    exact ⟨s', _, .ite_true hb hexec, by omega, hq⟩

/-- **Counted-loop rule.** Suppose the invariant `I k` holds before the `k`-th test, and:
* for `k < n`, `I k` makes the test true at cost `≤ cb`, and the body re-establishes `I (k+1)`
  within time `c`;
* `I n` makes the test false at cost `≤ cb`.

Then the loop runs from `I 0` to `I n` within time `n * (cb + 1 + c) + cb + 1`. -/
theorem runs_while {b : Exp} {body : Com} (n cb c : ℕ) (I : ℕ → State → Prop)
    (hstep : ∀ k < n, ∀ s, I k s →
      b.eval s ≠ 0 ∧ b.cost W s ≤ cb ∧ Runs W body s (I (k + 1)) c)
    (hexit : ∀ s, I n s → b.eval s = 0 ∧ b.cost W s ≤ cb)
    {s : State} (h0 : I 0 s) :
    Runs W (.while b body) s (I n) (n * (cb + 1 + c) + cb + 1) := by
  suffices aux : ∀ m k s, k + m = n → I k s →
      Runs W (.while b body) s (I n) (m * (cb + 1 + c) + cb + 1) from
    aux n 0 s (by omega) h0
  intro m
  induction m with
  | zero =>
      intro k s hk hI
      obtain rfl : k = n := by omega
      obtain ⟨hb, hcb⟩ := hexit s hI
      exact ⟨s, _, .while_false hb, by omega, hI⟩
  | succ m ih =>
      intro k s hk hI
      obtain ⟨hb, hcb, s₁, t₁, hexec₁, ht₁, hI₁⟩ := hstep k (by omega) s hI
      obtain ⟨s₂, t₂, hexec₂, ht₂, hI₂⟩ := ih (k + 1) s₁ (by omega) hI₁
      refine ⟨s₂, _, .while_true hb hexec₁ hexec₂, ?_, hI₂⟩
      rw [Nat.succ_mul]
      omega

/-- Strengthen a `Runs` judgement with the frame conditions of the command. -/
theorem Runs.frame {c : Com} {s : State} {Q : State → Prop} {T : ℕ} (h : Runs W c s Q T) :
    Runs W c s (fun s' => Q s' ∧ Frame c s s') T := by
  obtain ⟨s', t, hexec, ht, hq⟩ := h
  exact ⟨s', t, hexec, ht, hq, hexec.frame W⟩

/-- Consequence rule that may use the frame conditions. -/
theorem Runs.mono_frame {c : Com} {s : State} {Q Q' : State → Prop} {T T' : ℕ}
    (h : Runs W c s Q T) (hQ : ∀ s', Q s' → Frame c s s' → Q' s') (hT : T ≤ T') :
    Runs W c s Q' T' :=
  h.frame.mono (fun s' h => hQ s' h.1 h.2) hT

/-! ### Counted `for` loops -/

/-- `for i in [0, hi) do body`, with `hi` a register. -/
def forUp (i hi : Var) (body : Com) : Com :=
  .assign i 0 ;; .while (Exp.lt (.var i) (.var hi)) (body ;; .assign i (Exp.var i + 1))

@[simp] theorem forUp_mods (i hi : Var) (body : Com) :
    (forUp i hi body).mods = [i] ++ (body.mods ++ [i]) := rfl
@[simp] theorem forUp_amods (i hi : Var) (body : Com) :
    (forUp i hi body).amods = [] ++ (body.amods ++ []) := rfl
@[simp] theorem forUp_allocs (i hi : Var) (body : Com) :
    (forUp i hi body).allocs = [] ++ (body.allocs ++ []) := rfl

/-- **Counted-loop rule for `forUp`.** The invariant `I k` must not depend on the loop register
`i` (`hI`); the body must not assign `i` or `hi`. The loop costs at most `n * (c + 8) + 6`. -/
theorem runs_forUp {i hi : Var} {body : Com} (hih : i ≠ hi) (hbi : i ∉ body.mods)
    (hbh : hi ∉ body.mods) {n c : ℕ} (I : ℕ → State → Prop) {s : State}
    (hn : s.vars hi = n) (hW : n < W) (hW2 : 2 ≤ W)
    (hI : ∀ k s' v, I k s' → I k (s'.setVar i v)) (h0 : I 0 s)
    (hstep : ∀ k < n, ∀ s', I k s' → s'.vars i = k → s'.vars hi = n →
      Runs W body s' (I (k + 1)) c) :
    Runs W (forUp i hi body) s (fun s' => I n s' ∧ s'.vars i = n ∧ s'.vars hi = n)
      (n * (c + 8) + 6) := by
  have hloop : Runs W (.while (Exp.lt (.var i) (.var hi)) (body ;; .assign i (Exp.var i + 1)))
      (s.setVar i 0) (fun s' => I n s' ∧ s'.vars i = n ∧ s'.vars hi = n)
      (n * (3 + 1 + (c + 4)) + 3 + 1) := by
    refine runs_while n 3 (c + 4) (fun k s' => I k s' ∧ s'.vars i = k ∧ s'.vars hi = n)
      ?_ ?_ ⟨hI 0 s 0 h0, by simp, by simp [Ne.symm hih, hn]⟩
    · rintro k hk s' ⟨hIk, hik, hhik⟩
      refine ⟨by simp [Exp.eval, BinOp.eval, hik, hhik, hk], ?_, ?_⟩
      · simp [Exp.cost, Exp.eval, hik, hhik, words_of_lt (show k < W by omega),
          words_of_lt hW]
      · refine runs_seq (Q₁ := fun s₁ => I (k + 1) s₁ ∧ s₁.vars i = k ∧ s₁.vars hi = n)
          ((hstep k hk s' hIk hik hhik).mono_frame
            (fun s₁ h hf => ⟨h, by rw [hf.vars i hbi, hik], by rw [hf.vars hi hbh, hhik]⟩)
            le_rfl) ?_
        rintro s₁ ⟨hI₁, hi₁, hh₁⟩
        refine runs_assign ⟨hI _ _ _ hI₁, by simp [Exp.eval, BinOp.eval, hi₁],
          by simp [Ne.symm hih, hh₁]⟩ ?_
        simp [Exp.cost, Exp.eval, hi₁, words_of_lt (show k < W by omega),
          words_of_lt (show 1 < W by omega)]
    · rintro s' ⟨-, hik, hhik⟩
      refine ⟨by simp [Exp.eval, BinOp.eval, hik, hhik], ?_⟩
      simp [Exp.cost, Exp.eval, hik, hhik, words_of_lt hW]
  refine (runs_seq (Q₁ := fun s₁ => s₁ = s.setVar i 0) (T₁ := 2)
    (T₂ := n * (3 + 1 + (c + 4)) + 3 + 1)
    (runs_assign (by simp [Exp.eval]) (by simp [Exp.cost])) ?_).mono (fun _ h => h) ?_
  · rintro s₁ rfl
    exact hloop
  · rw [show n * (3 + 1 + (c + 4)) = n * (c + 8) by ring_nf]
    omega

end MasekPaterson.WRAM
