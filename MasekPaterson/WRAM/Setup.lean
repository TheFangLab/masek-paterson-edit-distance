/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.MainLoop

/-!
# Parameter Setup

The setup phase computes, from the alphabet size `sg = σ` and the lengths `m`, `n`:

* `B = 3σ` and `B4 = (3σ)^4`;
* the block size `t = max 1 (log_{(3σ)^4} n)` (by repeated multiplication);
* `t1 = t + 1`, `P = (3σ)^t`, `T3 = 3^t`, `K = (t+1)^2 (3σ)^(2t)` (the table size);
* the block counts `nbr = ⌈m / t⌉`, `nbc = ⌈n / t⌉`.

It also proves the arithmetic facts about `t` used by the final complexity bound:
`(3σ)^(4t) ≤ max n (3σ)^4` (so the table has `O(n)` entries, up to a `(log n)^4` factor that the
geometric growth absorbs) and `log₂ n + 1 ≤ 2 (log₂ (3σ)^4 + 1) t`.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-! ### The parameter `t` -/

/-- `⌊log_{(3σ)^4} n⌋`. -/
def paramL (σ n : ℕ) : ℕ := Nat.log ((3 * σ) ^ 4) n

/-- The block size `t = max 1 ⌊log_{(3σ)^4} n⌋`. -/
def paramT (σ n : ℕ) : ℕ := max 1 (paramL σ n)

theorem b4_gt_one {σ : ℕ} (hσ : 0 < σ) : 1 < (3 * σ) ^ 4 := by
  have : 3 ≤ 3 * σ := by omega
  calc 1 < 3 ^ 4 := by norm_num
    _ ≤ (3 * σ) ^ 4 := Nat.pow_le_pow_left this 4

theorem paramT_pos (σ n : ℕ) : 0 < paramT σ n := by unfold paramT; omega

/-- `(3σ)^(4t) ≤ max n (3σ)^4`. -/
theorem b4_pow_paramT_le {σ : ℕ} (n : ℕ) :
    (3 * σ) ^ (4 * paramT σ n) ≤ n + (3 * σ) ^ 4 := by
  unfold paramT
  rcases Nat.eq_zero_or_pos (paramL σ n) with h | h
  · rw [h]; simp
  · rw [Nat.max_eq_right h, pow_mul]
    have hn : n ≠ 0 := by
      intro hn; unfold paramL at h; rw [hn, Nat.log_zero_right] at h; omega
    have := Nat.pow_log_le_self ((3 * σ) ^ 4) hn
    unfold paramL; omega

theorem succ_pow_four_le (t : ℕ) : (t + 1) ^ 4 ≤ 2 * 9 ^ t := by
  induction t with
  | zero => norm_num
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have h1 : 2 * (k + 2) ≤ 3 * (k + 1) := by omega
        have h2 : (2 * (k + 2)) ^ 4 ≤ (3 * (k + 1)) ^ 4 := Nat.pow_le_pow_left h1 4
        have h3 : 16 * (k + 1 + 1) ^ 4 ≤ 81 * (k + 1) ^ 4 := by
          rw [mul_pow, mul_pow] at h2; norm_num at h2; exact h2
        rw [pow_succ 9 k]
        omega

/-- The table size is at most `2 ((3σ)^(2t))^2 ≤ 2 (n + (3σ)^4)`. -/
theorem tableSize_le {σ : ℕ} (hσ : 0 < σ) (n : ℕ) :
    (paramT σ n + 1) ^ 4 * (3 * σ) ^ (2 * paramT σ n) ≤ 2 * (n + (3 * σ) ^ 4) := by
  set t := paramT σ n
  have h9 : 9 ^ t ≤ (3 * σ) ^ (2 * t) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) t
  have h4 := b4_pow_paramT_le (σ := σ) n
  have hsq : (3 * σ) ^ (2 * t) * (3 * σ) ^ (2 * t) = (3 * σ) ^ (4 * t) := by
    rw [← pow_add]; ring_nf
  calc (t + 1) ^ 4 * (3 * σ) ^ (2 * t) ≤ (2 * 9 ^ t) * (3 * σ) ^ (2 * t) :=
        Nat.mul_le_mul_right _ (succ_pow_four_le t)
    _ ≤ (2 * (3 * σ) ^ (2 * t)) * (3 * σ) ^ (2 * t) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
    _ = 2 * (3 * σ) ^ (4 * t) := by rw [mul_assoc, hsq]
    _ ≤ 2 * (n + (3 * σ) ^ 4) := Nat.mul_le_mul_left _ h4

theorem tableSize_paramT_le {σ : ℕ} (hσ : 0 < σ) (n : ℕ) :
    tableSize σ (paramT σ n) ≤ 2 * (n + (3 * σ) ^ 4) := by
  refine le_trans ?_ (tableSize_le hσ n)
  unfold tableSize
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))

/-- `log₂ n + 1 ≤ 2 (log₂ (3σ)^4 + 1) t`: the block size is `Θ(log n)`. -/
theorem log_two_le_paramT {σ : ℕ} (hσ : 0 < σ) (n : ℕ) :
    Nat.log 2 n + 1 ≤ 2 * (Nat.log 2 ((3 * σ) ^ 4) + 1) * paramT σ n := by
  set b := (3 * σ) ^ 4
  set g := Nat.log 2 b + 1
  have hb := b4_gt_one hσ
  have hbg : b < 2 ^ g := Nat.lt_pow_succ_log_self (by norm_num) b
  have hnL : n < b ^ (paramL σ n + 1) := Nat.lt_pow_succ_log_self hb n
  have hpow : b ^ (paramL σ n + 1) ≤ 2 ^ (g * (paramL σ n + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hbg.le _
  have hlog : Nat.log 2 n < g * (paramL σ n + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.log_zero_right]; positivity
    · exact Nat.log_lt_of_lt_pow (by omega) (lt_of_lt_of_le hnL hpow)
  have ht : paramL σ n + 1 ≤ 2 * paramT σ n := by unfold paramT; omega
  have : g * (paramL σ n + 1) ≤ g * (2 * paramT σ n) := Nat.mul_le_mul_left _ ht
  calc Nat.log 2 n + 1 ≤ g * (paramL σ n + 1) := hlog
    _ ≤ g * (2 * paramT σ n) := this
    _ = 2 * g * paramT σ n := by ring

/-- `t ≤ log₂ n + 1` and `t ≤ n + 1`. -/
theorem paramT_le_log {σ : ℕ} (hσ : 0 < σ) (n : ℕ) :
    paramT σ n ≤ Nat.log 2 n + 1 ∧ paramT σ n ≤ n + 1 := by
  have hL : paramL σ n ≤ Nat.log 2 n := by
    unfold paramL
    exact Nat.log_anti_left (by norm_num) (by have := b4_gt_one hσ; omega)
  have hl : Nat.log 2 n ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self).le
  unfold paramT; omega

/-! ### Word size -/

/-- The word-size assumption: `W > (3σ)^4 (3 (m + n) + 4)`, i.e. `Θ(log (m + n))`-bit words for
fixed `σ`. -/
def WordOK (W σ m n : ℕ) : Prop := (3 * σ) ^ 4 * (3 * (m + n) + 4) < W

theorem WordOK.mainBounds {σ m n : ℕ} (hσ : 0 < σ) (h : WordOK W σ m n) :
    MainBounds W σ (paramT σ n) m n := by
  have hb := b4_gt_one hσ
  have hT := tableSize_paramT_le hσ n
  unfold WordOK at h
  have h1 : 3 * (m + n) + 4 ≤ (3 * σ) ^ 4 * (3 * (m + n) + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 * (n + (3 * σ) ^ 4) ≤ (3 * σ) ^ 4 * (3 * (m + n) + 4) := by nlinarith
  exact ⟨⟨hσ, paramT_pos σ n, by omega, by omega⟩, by omega⟩

/-! ### The setup program -/

/-- `B := 3σ; B4 := B^4; t := 0; pw := B4`. -/
def setupInit : Com :=
  .assign "B" (3 * Exp.var "sg") ;;
  .assign "B4" (Exp.var "B" * Exp.var "B" * Exp.var "B" * Exp.var "B") ;;
  .assign "t" 0 ;;
  .assign "pw" (.var "B4")

/-- Compute `B`, `B4` and `t = max 1 ⌊log_{B4} n⌋`. -/
def setupLog : Com :=
  setupInit ;;
  .while (Exp.le (.var "pw") (.var "n"))
    (.assign "t" (Exp.var "t" + 1) ;; .assign "pw" (Exp.var "pw" * Exp.var "B4")) ;;
  .assign "t" (Exp.var "t" + Exp.eq (.var "t") 0)

theorem runs_setupLog {σ m n : ℕ} (hσ : 0 < σ) (hW : WordOK W σ m n) {s : State}
    (hsg : s.vars "sg" = σ) (hn : s.vars "n" = n) :
    Runs W setupLog s (fun s' => s'.vars "B" = 3 * σ ∧ s'.vars "t" = paramT σ n ∧
      SameExcept s s' ["B", "B4", "t", "pw"]) (paramL σ n * 12 + 40) := by
  unfold WordOK at hW
  set b := (3 * σ) ^ 4 with hbdef
  set L := paramL σ n
  have hb := b4_gt_one hσ
  have hbW : b * (n + 1) < W := by nlinarith
  have h3σ : 3 * σ ≤ b := by
    calc 3 * σ = (3 * σ) ^ 1 := (pow_one _).symm
      _ ≤ b := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (3 * σ) * (3 * σ) ≤ b := by
    calc (3 * σ) * (3 * σ) = (3 * σ) ^ 2 := (sq _).symm
      _ ≤ b := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : (3 * σ) * (3 * σ) * (3 * σ) ≤ b := by
    calc (3 * σ) * (3 * σ) * (3 * σ) = (3 * σ) ^ 3 := by ring
      _ ≤ b := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : (3 * σ) * (3 * σ) * (3 * σ) * (3 * σ) = b := by rw [hbdef]; ring
  have hnW : n < W := by nlinarith
  have hbW' : b < W := by nlinarith
  -- `pw` stays below `b * (n + 1)`
  have hpowle : ∀ k ≤ L, b ^ (k + 1) ≤ b * (n + 1) := by
    intro k hk
    rw [pow_succ, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have : L = 0 := by simp [L, paramL]
      have : k = 0 := by omega
      subst this; simp
    · have hL : b ^ L ≤ n := Nat.pow_log_le_self b (show n ≠ 0 by omega)
      have : b ^ k ≤ b ^ L := Nat.pow_le_pow_right (by omega) hk
      omega
  have hLn : L ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · simp [L, paramL]
    · exact (Nat.log_lt_self _ (by omega)).le
  set s₄ := (((s.setVar "B" (3 * σ)).setVar "B4" b).setVar "t" 0).setVar "pw" b
  have hpre : Runs W setupInit s (· = s₄) (4 + (12 + (2 + 2))) := by
    refine runs_seq (Q₁ := (· = s.setVar "B" (3 * σ)))
      (runs_assign (by simp [Exp.eval, BinOp.eval, hsg])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hsg, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = (s.setVar "B" (3 * σ)).setVar "B4" b))
      (runs_assign (by simp [Exp.eval, BinOp.eval, h4])
        (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = ((s.setVar "B" (3 * σ)).setVar "B4" b).setVar "t" 0))
      (runs_assign (by simp [Exp.eval]) (by simp [Exp.cost])) ?_
    rintro _ rfl
    exact runs_assign (by simp [Exp.eval, s₄]) (by simp [Exp.cost])
  refine (runs_seq (T₁ := 4 + (12 + (2 + 2))) (T₂ := (L * (3 + 1 + 8) + 3 + 1) + 6) hpre
    ?_).mono (fun _ h => h) (by ring_nf; omega)
  rintro _ rfl
  let I : ℕ → State → Prop := fun k s' => s'.vars "B" = 3 * σ ∧ s'.vars "B4" = b ∧
    s'.vars "t" = k ∧ s'.vars "pw" = b ^ (k + 1) ∧ SameExcept s s' ["B", "B4", "t", "pw"]
  have hsame₄ : SameExcept s s₄ ["B", "B4", "t", "pw"] :=
    ((((SameExcept.refl s _).setVar (by simp) _).setVar (by simp) _).setVar (by simp) _).setVar
      (by simp) _
  refine runs_seq (runs_while (W := W) L 3 8 I ?_ ?_ ⟨by simp [s₄], by simp [s₄], by simp [s₄],
    by simp [s₄], hsame₄⟩) ?_
  · rintro k hk s' ⟨h1, h2, h3, h4, h5⟩
    have hle := hpowle k hk.le
    have hle' := hpowle (k + 1) hk
    have hkn : b ^ (k + 1) ≤ n := by
      have hn0 : n ≠ 0 := by
        intro e; have : L = 0 := by simp [L, paramL, e]
        omega
      have hL : b ^ L ≤ n := Nat.pow_log_le_self b hn0
      have : b ^ (k + 1) ≤ b ^ L := Nat.pow_le_pow_right (by omega) hk
      omega
    refine ⟨by simp [Exp.eval, BinOp.eval, h4, h5.2 "n" (by decide),
      hn, hkn], ?_, ?_⟩
    · simp (disch := omega) [Exp.cost, Exp.eval, h4, h5.2 "n" (by decide), hn, words_of_lt]
    · refine runs_seq (T₁ := 4) (T₂ := 4) (Q₁ := (· = s'.setVar "t" (k + 1)))
        (runs_assign (by simp [Exp.eval, BinOp.eval, h3])
          (by simp (disch := omega) [Exp.cost, Exp.eval, h3, words_of_lt])) ?_
      rintro _ rfl
      refine runs_assign ⟨by simp [h1], by simp [h2], by simp, ?_,
        (h5.setVar (by simp) _).setVar (by simp) _⟩ ?_
      · simp [Exp.eval, BinOp.eval, h4, h2, pow_succ]
      · have : b ^ (k + 1) * b = b ^ (k + 2) := by ring
        simp (disch := omega) [Exp.cost, Exp.eval, h4, h2, words_of_lt]
  · rintro s' ⟨h1, h2, h3, h4, h5⟩
    have hgt : n < b ^ (L + 1) := Nat.lt_pow_succ_log_self hb n
    have hle := hpowle L le_rfl
    refine ⟨by simp [Exp.eval, BinOp.eval, h4, h5.2 "n" (by decide), hn]; omega, ?_⟩
    simp (disch := omega) [Exp.cost, Exp.eval, h4, h5.2 "n" (by decide), hn, words_of_lt]
  · rintro s' ⟨h1, h2, h3, h4, h5⟩
    refine runs_assign ⟨by simp [h1], ?_, h5.setVar (by simp) _⟩ ?_
    · simp only [State.setVar_vars, ite_true, Exp.eq_def', Exp.ofNat_def, Exp.eval,
        BinOp.eval, h3]
      unfold paramT; split_ifs <;> omega
    · simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, h3, words_of_lt]

/-- `pw := 1; for k < t do pw := pw * base`. -/
def powLoop (acc : Var) (base : Exp) : Com :=
  .assign acc 1 ;; forUp "k" "t" (.assign acc (Exp.var acc * base))

theorem runs_powLoop {acc : Var} {base : Exp} (ha1 : acc ≠ "k") (ha2 : acc ≠ "t")
    {s : State} {t bv : ℕ} (hbv : 0 < bv) (ht : s.vars "t" = t) (hpow : bv ^ t < W) (hW : 4 ≤ W)
    (htW : t < W)
    (hb : ∀ s', SameExcept s s' [acc, "k"] → base.eval s' = bv ∧ base.cost W s' ≤ 1) :
    Runs W (powLoop acc base) s (fun s' => s'.vars acc = bv ^ t ∧ SameExcept s s' [acc, "k"])
      (t * 12 + 8) := by
  have hbt : bv ≤ bv ^ t ∨ t = 0 := by
    rcases Nat.eq_zero_or_pos t with h | h
    · exact Or.inr h
    · left; calc bv = bv ^ 1 := (pow_one _).symm
        _ ≤ bv ^ t := Nat.pow_le_pow_right hbv h
  refine runs_seq (T₁ := 2) (T₂ := t * (4 + 8) + 6) (Q₁ := (· = s.setVar acc 1))
    (runs_assign (by simp [Exp.eval]) (by simp [Exp.cost, words_of_lt (show 1 < W by omega)]))
    ?_ |>.mono (fun _ h => h) (by omega)
  rintro _ rfl
  refine (runs_forUp (W := W) (i := "k") (hi := "t") (c := 4) (by decide)
    (by simp [Com.mods, Ne.symm ha1]) (by simp [Com.mods, Ne.symm ha2])
    (fun j s' => s'.vars acc = bv ^ j ∧ SameExcept s s' [acc, "k"]) (by simp [Ne.symm ha2, ht]) htW
    (by omega) ?_ ⟨by simp, (SameExcept.refl s _).setVar (by simp) _⟩ ?_).mono
    (fun s' h => h.1) le_rfl
  · rintro j s' v ⟨h1, h2⟩
    exact ⟨by simp [ha1, h1], h2.setVar (by simp) v⟩
  · rintro j hj s' ⟨h1, h2⟩ hk -
    obtain ⟨he, hc⟩ := hb s' h2
    have hjt : bv ^ (j + 1) ≤ bv ^ t := Nat.pow_le_pow_right hbv hj
    have hjt' : bv ^ j ≤ bv ^ t := Nat.pow_le_pow_right hbv hj.le
    have hbW : bv < W := by rcases hbt with h | h <;> [omega; omega]
    refine runs_assign ⟨by simp [Exp.eval, BinOp.eval, h1, he, pow_succ], h2.setVar (by simp) _⟩
      ?_
    simp only [Exp.cost, Exp.eval, h1, he]
    rw [words_of_lt (show bv ^ j < W by omega), words_of_lt hbW]
    omega

/-- Compute `t1`, `P`, `T3`, `K`, `nbr`, `nbc`. -/
def setupPow : Com :=
  .assign "t1" (Exp.var "t" + 1) ;;
  powLoop "P" (.var "B") ;;
  powLoop "T3" 3 ;;
  .assign "K" (Exp.var "t1" * Exp.var "t1" * Exp.var "P" * Exp.var "P") ;;
  .assign "nbr" ((Exp.var "m" + Exp.var "t" - 1) / Exp.var "t") ;;
  .assign "nbc" ((Exp.var "n" + Exp.var "t" - 1) / Exp.var "t")

/-- Output of the setup phase. -/
structure SetupOut (σ t m n : ℕ) (s₀ s : State) : Prop where
  hB : s.vars "B" = 3 * σ
  hP : s.vars "P" = (3 * σ) ^ t
  hT3 : s.vars "T3" = 3 ^ t
  ht : s.vars "t" = t
  ht1 : s.vars "t1" = t + 1
  hK : s.vars "K" = tableSize σ t
  hnbr : s.vars "nbr" = (m + t - 1) / t
  hnbc : s.vars "nbc" = (n + t - 1) / t
  hm : s.vars "m" = m
  hn : s.vars "n" = n
  arrs : s.arrs = s₀.arrs

theorem runs_setupPow {σ t m n : ℕ} (hb : MainBounds W σ t m n) (htn : t ≤ n + 1) {s : State}
    (hB : s.vars "B" = 3 * σ) (ht : s.vars "t" = t) (hm : s.vars "m" = m) (hn : s.vars "n" = n) :
    Runs W setupPow s (SetupOut σ t m n s) (t * 24 + 60) := by
  have hp := hb.pb
  have hσ := hp.σ_pos
  have hK := hp.K_lt
  have hP := hp.P_le
  have hBl := hp.B_le
  have h3 := hp.three_pow_le
  have ht1 := hp.t1_le
  have hmn := hb.mn
  have htp := hp.t_pos
  refine runs_seq (T₁ := 4) (T₂ := (t * 12 + 8) + ((t * 12 + 8) + (8 + (8 + 8))))
    (Q₁ := (· = s.setVar "t1" (t + 1)))
    (runs_assign (by simp [Exp.eval, BinOp.eval, ht])
      (by simp (disch := omega) [Exp.cost, Exp.eval, ht, words_of_lt])) ?_ |>.mono
    (fun _ h => h) (by omega)
  rintro _ rfl
  refine runs_seq (runs_powLoop (acc := "P") (base := .var "B") (bv := 3 * σ) (by decide)
    (by decide) (by omega) (by simp [ht]) (by omega) hp.W4 (by omega)
    (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hB], by simp [Exp.cost]⟩)) ?_
  rintro s₂ ⟨hP₂, hs₂⟩
  refine runs_seq (runs_powLoop (acc := "T3") (base := 3) (bv := 3) (by decide)
    (by decide) (by omega) (by rw [hs₂.2 "t" (by decide)]; simp [ht]) (by omega) hp.W4
    (by omega)
    (fun s' hs' => ⟨by simp [Exp.eval], by simp [Exp.cost, words_of_lt (show 3 < W by
      have := hp.W4; have : 3 ^ 1 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) htp; omega)]⟩))
    ?_
  rintro s₃ ⟨hT₃, hs₃⟩
  have hreg : ∀ x, x ∉ ["t1", "P", "T3", "k"] →
      s₃.vars x = s.vars x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [hs₃.2 x (by simp [hx.2.2.1, hx.2.2.2]), hs₂.2 x (by simp [hx.2.1, hx.2.2.2])]
    simp [hx.1]
  have ht1₃ : s₃.vars "t1" = t + 1 := by
    rw [hs₃.2 "t1" (by decide), hs₂.2 "t1" (by decide)]; simp
  have hP₃ : s₃.vars "P" = (3 * σ) ^ t := by rw [hs₃.2 "P" (by decide), hP₂]
  have ht₃ : s₃.vars "t" = t := by rw [hreg "t" (by decide), ht]
  have hm₃ : s₃.vars "m" = m := by rw [hreg "m" (by decide), hm]
  have hn₃ : s₃.vars "n" = n := by rw [hreg "n" (by decide), hn]
  have hB₃ : s₃.vars "B" = 3 * σ := by rw [hreg "B" (by decide), hB]
  have harr₃ : s₃.arrs = s.arrs := by rw [hs₃.1, hs₂.1]; rfl
  -- K := t1 * t1 * P * P
  have hKeq : (t + 1) * (t + 1) * (3 * σ) ^ t * (3 * σ) ^ t = tableSize σ t := by
    unfold tableSize; ring
  have hPpos : 0 < (3 * σ) ^ t := pow_pos (by omega) t
  have k1 : (t + 1) * (t + 1) ≤ (t + 1) * (t + 1) * (3 * σ) ^ t := Nat.le_mul_of_pos_right _ hPpos
  have k2 : (t + 1) * (t + 1) * (3 * σ) ^ t ≤ (t + 1) * (t + 1) * (3 * σ) ^ t * (3 * σ) ^ t :=
    Nat.le_mul_of_pos_right _ hPpos
  refine runs_seq (T₁ := 8) (Q₁ := (· = s₃.setVar "K" (tableSize σ t)))
    (runs_assign (by simp [Exp.eval, BinOp.eval, ht1₃, hP₃, hKeq])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, ht1₃, hP₃, words_of_lt])) ?_
  rintro _ rfl
  have hdivm : (m + t - 1) / t ≤ m + t - 1 := Nat.div_le_self _ _
  have hdivn : (n + t - 1) / t ≤ n + t - 1 := Nat.div_le_self _ _
  refine runs_seq (T₁ := 8) (Q₁ := (· = (s₃.setVar "K" (tableSize σ t)).setVar "nbr"
      ((m + t - 1) / t)))
    (runs_assign (by simp [Exp.eval, BinOp.eval, ht₃, hm₃])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, ht₃, hm₃, words_of_lt])) ?_
  rintro _ rfl
  refine runs_assign ⟨by simp [hB₃], by simp [hP₃], by simp [hT₃], by simp [ht₃], by simp [ht1₃],
    by simp, by simp, by simp [Exp.eval, BinOp.eval, ht₃, hn₃], by simp [hm₃], by simp [hn₃],
    by simp [harr₃]⟩ ?_
  simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, ht₃, hn₃, words_of_lt]

/-- The setup phase. -/
def setup : Com := setupLog ;; setupPow

theorem runs_setup {σ m n : ℕ} (hσ : 0 < σ) (hW : WordOK W σ m n) {s : State}
    (hsg : s.vars "sg" = σ) (hm : s.vars "m" = m) (hn : s.vars "n" = n) :
    Runs W setup s (SetupOut σ (paramT σ n) m n s)
      (paramL σ n * 12 + paramT σ n * 24 + 100) := by
  have hb := hW.mainBounds hσ
  refine (runs_seq (T₁ := paramL σ n * 12 + 40) (T₂ := paramT σ n * 24 + 60)
    (runs_setupLog hσ hW hsg hn) ?_).mono (fun _ h => h) (by omega)
  rintro s₁ ⟨hB, ht, hs₁⟩
  refine (runs_setupPow hb (paramT_le_log hσ n).2 hB ht (by rw [hs₁.2 "m" (by decide), hm])
    (by rw [hs₁.2 "n" (by decide), hn])).mono ?_ le_rfl
  intro s₂ h
  exact { h with arrs := by rw [h.arrs, hs₁.1] }

end MasekPaterson.WRAM
