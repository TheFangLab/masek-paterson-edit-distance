/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.BlockProg

/-!
# Preprocessing: Building the Four-Russians Lookup Table

`preprocess` allocates the table `tab` of `K = tableSize σ t` entries and, for every key
`x < K`, decodes the block input from `x`, evaluates the block with `blockProg`, packs the outputs
and stores `tab[x] = entryOf σ t x` (`runs_preprocess`). Each key costs `O((t + 1) ^ 2)`, so the
table is built in time `O(K (t + 1) ^ 2)`.

The registers `B = 3 σ`, `P = B ^ t`, `T3 = 3 ^ t`, `t`, `t1 = t + 1`, `K` are prepared by the setup
phase (`PreCtx`).
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-- Table entry for key `x`: the packed outputs of the block decoded from `x`. -/
def entryOf (σ t x : ℕ) : ℕ :=
  outCodeF t (keyR σ t x) (keyC σ t x)
    (fun k => hcode (decU σ t x) (decV σ t x) (decL σ t x) (decT σ t x) (keyR σ t x) k)
    (fun k => vcode (decU σ t x) (decV σ t x) (decL σ t x) (decT σ t x) k (keyC σ t x))

/-- Registers fixed during preprocessing and the main loop. -/
def preRegs : List Var := ["B", "P", "T3", "t", "t1", "K"]

/-- Arrays whose sizes are fixed during preprocessing. -/
def preArrs : List ArrName := ["bu", "bl", "bv", "bt", "tab"]

/-- Context of the preprocessing phase. -/
structure PreCtx (σ t : ℕ) (s : State) : Prop where
  hB : s.vars "B" = 3 * σ
  hP : s.vars "P" = (3 * σ) ^ t
  hT3 : s.vars "T3" = 3 ^ t
  ht : s.vars "t" = t
  ht1 : s.vars "t1" = t + 1
  hK : s.vars "K" = tableSize σ t
  szu : (s.arrs "bu").size = t
  szl : (s.arrs "bl").size = t
  szv : (s.arrs "bv").size = t
  szt : (s.arrs "bt").size = t
  sztab : (s.arrs "tab").size = tableSize σ t

theorem PreCtx.frame {σ t : ℕ} {s s' : State} {c : Com} (h : PreCtx σ t s) (hf : Frame c s s')
    (hm : ∀ x ∈ preRegs, x ∉ c.mods) (ha : ∀ A ∈ preArrs, A ∉ c.allocs) : PreCtx σ t s' := by
  simp only [preRegs, preArrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hm ha
  exact ⟨by rw [hf.vars _ hm.1, h.hB], by rw [hf.vars _ hm.2.1, h.hP],
    by rw [hf.vars _ hm.2.2.1, h.hT3], by rw [hf.vars _ hm.2.2.2.1, h.ht],
    by rw [hf.vars _ hm.2.2.2.2.1, h.ht1], by rw [hf.vars _ hm.2.2.2.2.2, h.hK],
    by rw [hf.sizes _ ha.1, h.szu], by rw [hf.sizes _ ha.2.1, h.szl],
    by rw [hf.sizes _ ha.2.2.1, h.szv], by rw [hf.sizes _ ha.2.2.2.1, h.szt],
    by rw [hf.sizes _ ha.2.2.2.2, h.sztab]⟩

theorem PreCtx.setVar {σ t : ℕ} {s : State} (h : PreCtx σ t s) {x : Var} (hx : x ∉ preRegs)
    (v : ℕ) : PreCtx σ t (s.setVar x v) := by
  simp only [preRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  exact ⟨by rw [State.setVar_vars, ite_eq_right (Ne.symm h1), h.hB],
    by rw [State.setVar_vars, ite_eq_right (Ne.symm h2), h.hP],
    by rw [State.setVar_vars, ite_eq_right (Ne.symm h3), h.hT3],
    by rw [State.setVar_vars, ite_eq_right (Ne.symm h4), h.ht],
    by rw [State.setVar_vars, ite_eq_right (Ne.symm h5), h.ht1],
    by rw [State.setVar_vars, ite_eq_right (Ne.symm h6), h.hK],
    h.szu, h.szl, h.szv, h.szt, h.sztab⟩

/-! ### Parameter bounds -/

/-- Word-size facts available whenever the table fits in a word (and `t ≥ 1`). -/
structure ParamBounds (W σ t : ℕ) : Prop where
  σ_pos : 0 < σ
  t_pos : 0 < t
  W4 : 4 ≤ W
  K_lt : tableSize σ t < W

theorem ParamBounds.P_le {W σ t : ℕ} (h : ParamBounds W σ t) : (3 * σ) ^ t ≤ tableSize σ t := by
  have h1 : (3 * σ) ^ t ≤ (3 * σ) ^ (2 * t) :=
    Nat.pow_le_pow_right (by have := h.σ_pos; omega) (by omega)
  have h2 : (3 * σ) ^ (2 * t) ≤ tableSize σ t := by
    unfold tableSize; exact Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem ParamBounds.B_le {W σ t : ℕ} (h : ParamBounds W σ t) : 3 * σ ≤ (3 * σ) ^ t := by
  calc 3 * σ = (3 * σ) ^ 1 := (pow_one _).symm
    _ ≤ (3 * σ) ^ t := Nat.pow_le_pow_right (by have := h.σ_pos; omega) h.t_pos

theorem ParamBounds.three_pow_two_le {W σ t : ℕ} (h : ParamBounds W σ t) :
    3 ^ (2 * t) ≤ tableSize σ t := by
  have h1 : 3 ^ (2 * t) ≤ (3 * σ) ^ (2 * t) :=
    Nat.pow_le_pow_left (by have := h.σ_pos; omega) _
  have h2 : (3 * σ) ^ (2 * t) ≤ tableSize σ t := by
    unfold tableSize; exact Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem ParamBounds.t1_le {W σ t : ℕ} (h : ParamBounds W σ t) : t + 1 ≤ tableSize σ t := by
  have h1 : t + 1 ≤ (t + 1) ^ 2 := by nlinarith
  have h2 : 1 ≤ (3 * σ) ^ (2 * t) := Nat.one_le_pow _ _ (by have := h.σ_pos; omega)
  unfold tableSize; nlinarith

theorem ParamBounds.three_pow_le {W σ t : ℕ} (h : ParamBounds W σ t) :
    3 ^ t ≤ tableSize σ t :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h.three_pow_two_le

/-! ### Decoding one side of a key into two arrays -/

/-- `for k < len do (d := y % B; A₁[k] := d / 3; A₂[k] := d % 3; y := y / B)`. -/
def decodeSide (len A₁ A₂ : String) : Com :=
  unpackLoop "y" "k" len (.var "B")
    (.assign "d" (Exp.var "y" % .var "B") ;;
     .store A₁ (.var "k") (Exp.var "d" / 3) ;;
     .store A₂ (.var "k") (Exp.var "d" % 3))

theorem runs_decodeSide {σ t : ℕ} (hp : ParamBounds W σ t) {len A₁ A₂ : String}
    (hA : A₁ ≠ A₂) (hl1 : len ≠ "y") (hl2 : len ≠ "k") (hl3 : len ≠ "d")
    (hA₁ : A₁ ∈ ["bu", "bl", "bv", "bt"]) (hA₂ : A₂ ∈ ["bu", "bl", "bv", "bt"])
    {s : State} {n Y : ℕ} (hctx : PreCtx σ t s) (hn : s.vars len = n) (hnt : n ≤ t)
    (hY : s.vars "y" = Y) (hYW : Y < W) :
    Runs W (decodeSide len A₁ A₂) s (fun s' => PreCtx σ t s' ∧
      (∀ k < n, (s'.arrs A₁).read k = digitF (3 * σ) Y k / 3 ∧
        (s'.arrs A₂).read k = digitF (3 * σ) Y k % 3) ∧
      ∀ A, A ≠ A₁ → A ≠ A₂ → s'.arrs A = s.arrs A) (n * 26 + 6) := by
  have hK := hp.K_lt
  have hP := hp.P_le
  have hB := hp.B_le
  have hσ := hp.σ_pos
  have hW4 := hp.W4
  have hBW : 3 * σ < W := by omega
  have hnW : n < W := by have := hp.t1_le; omega
  have hsz1 : (s.arrs A₁).size = t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA₁
    rcases hA₁ with rfl | rfl | rfl | rfl
    exacts [hctx.szu, hctx.szl, hctx.szv, hctx.szt]
  have hsz2 : (s.arrs A₂).size = t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA₂
    rcases hA₂ with rfl | rfl | rfl | rfl
    exacts [hctx.szu, hctx.szl, hctx.szv, hctx.szt]
  let J : ℕ → State → Prop := fun j s' => PreCtx σ t s' ∧ s'.vars len = n ∧
    (s'.arrs A₁).size = t ∧ (s'.arrs A₂).size = t ∧
    (∀ k < j, (s'.arrs A₁).read k = digitF (3 * σ) Y k / 3 ∧
      (s'.arrs A₂).read k = digitF (3 * σ) Y k % 3) ∧
    ∀ A, A ≠ A₁ → A ≠ A₂ → s'.arrs A = s.arrs A
  have h := runs_unpackLoop (W := W) (y := "y") (k := "k") (len := len) (B := .var "B")
    (wr := .assign "d" (Exp.var "y" % .var "B") ;;
     .store A₁ (.var "k") (Exp.var "d" / 3) ;;
     .store A₂ (.var "k") (Exp.var "d" % 3))
    (by decide) (Ne.symm hl2) (by simp [Com.mods]) (by simp [Com.mods])
    (by simp [Com.mods, hl3]) (Ne.symm hl1) (cB := 1) (cw := 14) J hn hnW (by omega) hBW
    hY hYW ?_ ⟨hctx, hn, hsz1, hsz2, fun k hk => absurd hk (by omega), fun _ _ _ => rfl⟩
    ?_ ?_
  · exact h.mono (fun s' hs => ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩) (by omega)
  · rintro j s' x v hx ⟨h1, h2, h3, h4, h5, h6⟩
    have hxn : x ∉ preRegs := by rcases hx with rfl | rfl <;> decide
    have hxl : len ≠ x := by rcases hx with rfl | rfl <;> assumption
    exact ⟨h1.setVar hxn v, by simp [hxl, h2], h3, h4, h5, h6⟩
  · rintro j s' ⟨h1, -⟩
    exact ⟨by simp [Exp.eval, h1.hB], by simp [Exp.cost]⟩
  · rintro j hj s' ⟨h1, h2, h3, h4, h5, h6⟩ hk hy
    have hjW : j < W := by omega
    have hdig : Y / (3 * σ) ^ j % (3 * σ) < 3 * σ := Nat.mod_lt _ (by omega)
    have hyle : Y / (3 * σ) ^ j ≤ Y := Nat.div_le_self _ _
    set dd := Y / (3 * σ) ^ j % (3 * σ) with hdd
    refine runs_seq (Q₁ := fun x => x = s'.setVar "d" dd) (T₁ := 4) (T₂ := 10)
      (runs_assign (by simp [Exp.eval, BinOp.eval, hy, h1.hB, hdd])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hy, h1.hB, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := fun x => x = (s'.setVar "d" dd).setArr A₁
        ((s'.arrs A₁).write j (dd / 3))) (T₁ := 5) (T₂ := 5)
      (runs_store (by simp [Exp.eval, BinOp.eval, hk])
        (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hk, words_of_lt])) ?_
    rintro _ rfl
    refine runs_store ?_ (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hk,
      words_of_lt])
    have hj1 : j < (s'.arrs A₁).size := by omega
    have hj2 : j < (s'.arrs A₂).size := by omega
    refine ⟨?_, by simp [hl3, h2], by simp [Ne.symm hA, h3, hA], ?_, ?_, ?_⟩
    · refine h1.frame (c := .store A₁ (.var "k") 0 ;; .store A₂ (.var "k") 0 ;; .assign "d" 0)
        ⟨fun x hx => ?_, fun A hA' => ?_, fun A _ => ?_⟩ (by simp [preRegs, Com.mods])
        (by simp [preArrs, Com.allocs])
      · simp only [Com.mods, List.nil_append, List.mem_singleton] at hx
        simp [hx]
      · simp only [Com.amods, List.mem_append, List.mem_singleton, not_or] at hA'
        simp [hA'.1, hA'.2]
      · simp only [State.setArr_arrs, State.setVar_arrs]
        split_ifs with e1 e2 <;> simp_all
    · simp [Ne.symm hA, h4]
    · intro k hk'
      simp only [Exp.eval, BinOp.eval, State.setArr_arrs, State.setVar_arrs,
        ite_true, ite_eq_right hA, ite_eq_right (Ne.symm hA)]
      rw [RArr.read_write, RArr.read_write]
      by_cases hkj : k = j
      · rw [hkj]; simp [hk, hj1, hj2, digitF, hdd]
      · simp only [State.setArr_vars, State.setVar_vars, String.reduceEq, ite_false, hk, hkj,
          false_and]
        exact h5 k (by omega)
    · intro A hA1 hA2
      simp [hA1, hA2, h6 A hA1 hA2]

theorem digitF_eq_dec {σ t x k : ℕ} :
    digitF (3 * σ) (keyU σ t x) k / 3 = decU σ t x k ∧
      digitF (3 * σ) (keyU σ t x) k % 3 = decL σ t x k ∧
      digitF (3 * σ) (keyV σ t x) k / 3 = decV σ t x k ∧
      digitF (3 * σ) (keyV σ t x) k % 3 = decT σ t x k := ⟨rfl, rfl, rfl, rfl⟩

/-! ### Processing one key -/

/-- Split key `x` into its packed sides and its dimensions. -/
def keyArith : Com :=
  .assign "vp" (Exp.var "x" % .var "P") ;;
  .assign "q" (Exp.var "x" / .var "P") ;;
  .assign "up" (Exp.var "q" % .var "P") ;;
  .assign "q" (Exp.var "q" / .var "P") ;;
  .assign "r" (Exp.var "q" / .var "t1") ;;
  .assign "c" (Exp.var "q" % .var "t1")

/-- Decode key `x` into the registers `r`, `c` and the arrays `bu`, `bl`, `bv`, `bt`. -/
def keyDecode : Com :=
  keyArith ;;
  .assign "y" (.var "up") ;;
  decodeSide "r" "bu" "bl" ;;
  .assign "y" (.var "vp") ;;
  decodeSide "c" "bv" "bt"

/-- Pack the block outputs and store them at `tab[x]`. -/
def keyOut : Com :=
  packLoop "o1" "pw" "k" "c" 3 (.load "bt" (.var "k")) ;;
  packLoop "o2" "pw" "k" "r" 3 (.load "bl" (.var "k")) ;;
  .store "tab" (.var "x") (Exp.var "o1" + Exp.var "T3" * Exp.var "o2")

/-- Everything done for one key. -/
def keyBody : Com := keyDecode ;; blockProg ;; keyOut

/-- Facts established by `keyDecode`. -/
structure Decoded (σ t x : ℕ) (s₀ s : State) : Prop where
  ctx : PreCtx σ t s
  hx : s.vars "x" = x
  hr : s.vars "r" = keyR σ t x
  hc : s.vars "c" = keyC σ t x
  bu : ∀ k < keyR σ t x, (s.arrs "bu").read k = decU σ t x k
  bl : ∀ k < keyR σ t x, (s.arrs "bl").read k = decL σ t x k
  bv : ∀ k < keyC σ t x, (s.arrs "bv").read k = decV σ t x k
  bt : ∀ k < keyC σ t x, (s.arrs "bt").read k = decT σ t x k
  tab : s.arrs "tab" = s₀.arrs "tab"

theorem runs_keyDecode {σ t : ℕ} (hp : ParamBounds W σ t) {s : State} {x : ℕ}
    (hctx : PreCtx σ t s) (hx : s.vars "x" = x) (hxK : x < tableSize σ t) :
    Runs W keyDecode s (Decoded σ t x s)
      (26 * (keyR σ t x + keyC σ t x) + 40) := by
  have hK := hp.K_lt
  have hP := hp.P_le
  have hB := hp.B_le
  have ht1 := hp.t1_le
  have hσ := hp.σ_pos
  have hPpos : 0 < (3 * σ) ^ t := pow_pos (by omega) t
  have hrt := keyR_le hσ hxK
  have hct := keyC_le σ t x
  have hxW : x < W := by omega
  have hPW : (3 * σ) ^ t < W := by omega
  have ht1W : t + 1 < W := by omega
  have hq1 : x / (3 * σ) ^ t ≤ x := Nat.div_le_self _ _
  have hq2 : keyQ σ t x ≤ x := by
    unfold keyQ; exact (Nat.div_le_self _ _).trans hq1
  have hkU : keyU σ t x < (3 * σ) ^ t := Nat.mod_lt _ hPpos
  have hkV : keyV σ t x < (3 * σ) ^ t := Nat.mod_lt _ hPpos
  -- the six arithmetic steps
  set s₆ := ((((((s.setVar "vp" (keyV σ t x)).setVar "q" (x / (3 * σ) ^ t)).setVar "up"
    (keyU σ t x)).setVar "q" (keyQ σ t x)).setVar "r" (keyR σ t x)).setVar "c" (keyC σ t x))
    with hs₆
  have h6 : Runs W keyArith s (· = s₆) (4 + (4 + (4 + (4 + (4 + 4))))) := by
    refine runs_seq (Q₁ := (· = s.setVar "vp" (keyV σ t x)))
      (runs_assign (by simp [Exp.eval, BinOp.eval, hx, hctx.hP, keyV])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hx, hctx.hP, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = (s.setVar "vp" (keyV σ t x)).setVar "q" (x / (3 * σ) ^ t)))
      (runs_assign (by simp [Exp.eval, BinOp.eval, hx, hctx.hP])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hx, hctx.hP, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = ((s.setVar "vp" (keyV σ t x)).setVar "q"
        (x / (3 * σ) ^ t)).setVar "up" (keyU σ t x)))
      (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.hP, keyU])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hctx.hP, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = (((s.setVar "vp" (keyV σ t x)).setVar "q"
        (x / (3 * σ) ^ t)).setVar "up" (keyU σ t x)).setVar "q" (keyQ σ t x)))
      (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.hP, keyQ])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hctx.hP, words_of_lt])) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = ((((s.setVar "vp" (keyV σ t x)).setVar "q"
        (x / (3 * σ) ^ t)).setVar "up" (keyU σ t x)).setVar "q" (keyQ σ t x)).setVar "r"
        (keyR σ t x)))
      (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.ht1, keyR])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hctx.ht1, words_of_lt])) ?_
    rintro _ rfl
    exact runs_assign (by simp [s₆, Exp.eval, BinOp.eval, hctx.ht1, keyC])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hctx.ht1, words_of_lt])
  have hc₆ : PreCtx σ t s₆ := by
    simp only [hs₆]
    exact (((((hctx.setVar (by decide) _).setVar (by decide) _).setVar (by decide) _).setVar
      (by decide) _).setVar (by decide) _).setVar (by decide) _
  refine (runs_seq (T₂ := 2 + ((keyR σ t x * 26 + 6) + (2 + (keyC σ t x * 26 + 6)))) h6 ?_).mono
    (fun _ h => h) (by omega)
  rintro _ rfl
  -- y := up; decode rows
  set s₇ := s₆.setVar "y" (keyU σ t x)
  refine runs_seq (Q₁ := (· = s₇)) (runs_assign (by simp [s₇, s₆, Exp.eval])
    (by simp [Exp.cost])) ?_
  rintro _ rfl
  have hc₇ : PreCtx σ t s₇ := hc₆.setVar (by decide) _
  refine runs_seq ((runs_decodeSide (Y := keyU σ t x) hp (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hc₇ (by simp [s₇, s₆]) hrt (by simp [s₇]) (by omega)).frame) ?_
  rintro s₈ ⟨⟨hc₈, hrows, harr₈⟩, hf₈⟩
  -- y := vp; decode columns
  have hvars₈ : ∀ z ∈ ["x", "r", "c", "vp"], s₈.vars z = s₇.vars z := by
    intro z hz
    have hz' : z ∉ (decodeSide "r" "bu" "bl").mods := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> decide
    exact hf₈.vars z hz'
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hvars₈
  obtain ⟨hx₈, hr₈, hc₈', hvp₈⟩ := hvars₈
  refine runs_seq (Q₁ := (· = s₈.setVar "y" (keyV σ t x)))
    (runs_assign (by simp [Exp.eval, hvp₈, s₇, s₆]) (by simp [Exp.cost])) ?_
  rintro _ rfl
  refine (runs_decodeSide (Y := keyV σ t x) hp (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hc₈.setVar (by decide) _) (by simp [hc₈', s₇, s₆]) hct
    (by simp) (by omega)).mono_frame ?_ le_rfl
  rintro s₉ ⟨hc₉, hcols, harr₉⟩ hf₉
  have hv : ∀ z ∈ ["x", "r", "c"], s₉.vars z = s₈.vars z := by
    intro z hz
    have hz' : z ∉ (decodeSide "c" "bv" "bt").mods := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> decide
    rw [hf₉.vars z hz']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨hx₉, hr₉, hc₉'⟩ := hv
  refine ⟨hc₉, by rw [hx₉, hx₈]; simp [s₇, s₆, hx], by rw [hr₉, hr₈]; simp [s₇, s₆],
    by rw [hc₉', hc₈']; simp [s₇, s₆], ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [harr₉ "bu" (by decide) (by decide)]
    exact (hrows k hk).1
  · intro k hk
    rw [harr₉ "bl" (by decide) (by decide)]
    exact (hrows k hk).2
  · intro k hk
    exact (hcols k hk).1
  · intro k hk
    exact (hcols k hk).2
  · rw [harr₉ "tab" (by decide) (by decide)]
    simp only [State.setVar_arrs]
    rw [harr₈ "tab" (by decide) (by decide)]
    simp [s₇, s₆]

theorem PreCtx.of_sameExcept {σ t : ℕ} {s s' : State} {xs : List Var} (h : PreCtx σ t s)
    (hs : SameExcept s s' xs) (hxs : ∀ x ∈ preRegs, x ∉ xs) : PreCtx σ t s' := by
  simp only [preRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hxs
  obtain ⟨ha, hv⟩ := hs
  exact ⟨by rw [hv _ hxs.1, h.hB], by rw [hv _ hxs.2.1, h.hP], by rw [hv _ hxs.2.2.1, h.hT3],
    by rw [hv _ hxs.2.2.2.1, h.ht], by rw [hv _ hxs.2.2.2.2.1, h.ht1],
    by rw [hv _ hxs.2.2.2.2.2, h.hK], by rw [ha, h.szu], by rw [ha, h.szl], by rw [ha, h.szv],
    by rw [ha, h.szt], by rw [ha, h.sztab]⟩

theorem runs_keyOut {σ t : ℕ} (hp : ParamBounds W σ t) {s : State} {x r c : ℕ}
    {bot right : ℕ → ℕ} (hctx : PreCtx σ t s) (hx : s.vars "x" = x)
    (hxK : x < tableSize σ t) (hr : s.vars "r" = r) (hc : s.vars "c" = c) (hrt : r ≤ t)
    (hct : c ≤ t) (hbot : ∀ k < c, (s.arrs "bt").read k = bot k)
    (hright : ∀ k < r, (s.arrs "bl").read k = right k)
    (hb3 : ∀ k < c, bot k < 3) (hr3 : ∀ k < r, right k < 3) :
    Runs W keyOut s (fun s' => PreCtx σ t s' ∧ s'.vars "x" = x ∧
      s'.arrs "tab" = (s.arrs "tab").write x (outCodeF t r c bot right))
      (r * 20 + c * 20 + 27) := by
  have hK := hp.K_lt
  have h3t := hp.three_pow_le
  have h32 := hp.three_pow_two_le
  have ht1 := hp.t1_le
  have hW4 := hp.W4
  have h3c : 3 ^ c ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hct
  have h3r : 3 ^ r ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hrt
  have hp1 := packF_le_pow (B := 3) (by norm_num) hb3 hct
  have hp2 := packF_le_pow (B := 3) (by norm_num) hr3 hrt
  have hout := outCodeF_lt hrt hct hb3 hr3
  have hout' : packF 3 bot c + 3 ^ t * packF 3 right r < W := by
    unfold outCodeF at hout; omega
  refine runs_seq (Q₁ := fun s₁ => s₁.vars "o1" = packF 3 bot c ∧ SameExcept s s₁ ["o1", "pw", "k"])
    (T₁ := c * (2 * 2 + 16) + 10) (T₂ := r * (2 * 2 + 16) + 10 + 7)
    (runs_packLoop (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc
      (by omega) (by norm_num) (by omega) hb3 (by omega)
      (fun s' _ => ⟨rfl, by simp [Exp.cost, words_of_lt (show 3 < W by omega)]⟩)
      (fun s' hs' hk => ⟨by simp [Exp.eval, hs'.1, hbot _ hk],
        by simp (disch := omega) [Exp.cost, Exp.eval, words_of_lt]⟩)) ?_ |>.mono (fun _ h => h)
      (by ring_nf; omega)
  rintro s₁ ⟨ho1, hs₁⟩
  have hc₁ : PreCtx σ t s₁ := hctx.of_sameExcept hs₁ (by decide)
  have hr₁ : s₁.vars "r" = r := by rw [hs₁.2 "r" (by decide), hr]
  refine runs_seq (Q₁ := fun s₂ => s₂.vars "o2" = packF 3 right r ∧
      SameExcept s₁ s₂ ["o2", "pw", "k"])
    (runs_packLoop (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hr₁
      (by omega) (by norm_num) (by omega) hr3 (by omega)
      (fun s' _ => ⟨rfl, by simp [Exp.cost, words_of_lt (show 3 < W by omega)]⟩)
      (fun s' hs' hk => ⟨by simp [Exp.eval, hs'.1, hs₁.1, hright _ hk],
        by simp (disch := omega) [Exp.cost, Exp.eval, words_of_lt]⟩)) ?_
  rintro s₂ ⟨ho2, hs₂⟩
  have hc₂ : PreCtx σ t s₂ := hc₁.of_sameExcept hs₂ (by decide)
  have ho1' : s₂.vars "o1" = packF 3 bot c := by rw [hs₂.2 "o1" (by decide), ho1]
  have hx₂ : s₂.vars "x" = x := by rw [hs₂.2 "x" (by decide), hs₁.2 "x" (by decide), hx]
  have htab : s₂.arrs "tab" = s.arrs "tab" := by rw [hs₂.1, hs₁.1]
  have hmul : 3 ^ t * packF 3 right r < W := by
    have : 3 ^ t * packF 3 right r ≤ outCodeF t r c bot right := by
      unfold outCodeF; omega
    omega
  refine runs_store ⟨?_, by simp [hx₂], ?_⟩ ?_
  · refine ⟨by simp [hc₂.hB], by simp [hc₂.hP], by simp [hc₂.hT3], by simp [hc₂.ht],
      by simp [hc₂.ht1], by simp [hc₂.hK], by simp [hc₂.szu], by simp [hc₂.szl],
      by simp [hc₂.szv], by simp [hc₂.szt], by simp [hc₂.sztab]⟩
  · simp [Exp.eval, BinOp.eval, hx₂, ho1', ho2, hc₂.hT3, htab, outCodeF]
  · simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hx₂, ho1', ho2, hc₂.hT3,
      words_of_lt]

theorem runs_keyBody {σ t : ℕ} (hp : ParamBounds W σ t) {s : State} {x : ℕ}
    (hctx : PreCtx σ t s) (hx : s.vars "x" = x) (hxK : x < tableSize σ t) :
    Runs W keyBody s (fun s' => PreCtx σ t s' ∧ s'.vars "x" = x ∧
      s'.arrs "tab" = (s.arrs "tab").write x (entryOf σ t x)) (150 * (t + 1) * (t + 1)) := by
  have hσ := hp.σ_pos
  have hK := hp.K_lt
  have ht1 := hp.t1_le
  have hrt := keyR_le hσ hxK
  have hct := keyC_le σ t x
  set r := keyR σ t x
  set c := keyC σ t x
  set U := decU σ t x
  set L := decL σ t x
  set V := decV σ t x
  set T := decT σ t x
  have hL2 : ∀ k < r, L k ≤ 2 := fun k _ => by
    show decL σ t x k ≤ 2; have := decL_lt σ t x k; omega
  have hT2 : ∀ k < c, T k ≤ 2 := fun k _ => by
    show decT σ t x k ≤ 2; have := decT_lt σ t x k; omega
  have hUW : ∀ k < r, U k < W := fun k _ => by
    have := digitF_lt (B := 3 * σ) (by omega) (keyU σ t x) k
    have hB := hp.B_le; have hP := hp.P_le
    show digitF (3 * σ) (keyU σ t x) k / 3 < W
    omega
  have hVW : ∀ k < c, V k < W := fun k _ => by
    have := digitF_lt (B := 3 * σ) (by omega) (keyV σ t x) k
    have hB := hp.B_le; have hP := hp.P_le
    show digitF (3 * σ) (keyV σ t x) k / 3 < W
    omega
  refine runs_seq (T₁ := 26 * (r + c) + 40) (T₂ := (r * (40 * c + 40) + 6) + (r * 20 + c * 20 + 27))
    (runs_keyDecode hp hctx hx hxK) ?_ |>.mono (fun _ h => h) (by nlinarith)
  intro s₁ hd
  refine runs_seq ((runs_blockProg (U := U) (L := L) (V := V) (T := T) hp.W4 hL2 hT2
    (by omega) (by omega) hUW hVW hd.hr hd.hc hd.bu hd.bl hd.bv hd.bt
    (by rw [hd.ctx.szl]; exact hrt) (by rw [hd.ctx.szt]; exact hct)).frame) ?_
  rintro s₂ ⟨⟨hbt, hbl⟩, hf⟩
  have hc₂ : PreCtx σ t s₂ := hd.ctx.frame hf (by decide) (by decide)
  refine (runs_keyOut (bot := fun k => hcode U V L T r k) (right := fun k => vcode U V L T k c)
    hp hc₂ (by rw [hf.vars "x" (by decide), hd.hx]) hxK
    (by rw [hf.vars "r" (by decide), hd.hr]) (by rw [hf.vars "c" (by decide), hd.hc]) hrt hct
    hbt hbl (fun k hk => by have := (hcode_cast U V L T hL2 hT2 le_rfl hk).2; omega)
    (fun k hk => by have := (vcode_cast U V L T hL2 hT2 hk le_rfl).2; omega)).mono ?_ le_rfl
  rintro s₃ ⟨hc₃, hx₃, htab₃⟩
  refine ⟨hc₃, hx₃, ?_⟩
  rw [htab₃, hf.arrs "tab" (by decide), hd.tab]
  rfl

/-! ### The preprocessing program -/

/-- Allocate the table and the block arrays. -/
def preAllocs : Com :=
  .alloc "tab" (.var "K") 0 ;;
  .alloc "bu" (.var "t") 0 ;; .alloc "bl" (.var "t") 0 ;;
  .alloc "bv" (.var "t") 0 ;; .alloc "bt" (.var "t") 0

/-- Allocate the table and the block arrays, then fill every table entry. -/
def preprocess : Com := preAllocs ;; forUp "x" "K" keyBody

/-- Cost bound of the preprocessing phase. -/
def preCost (σ t : ℕ) : ℕ := tableSize σ t * (150 * (t + 1) * (t + 1) + 9) + 4 * t + 21

/-- **Preprocessing correctness and cost**: every table entry is the packed block output of its
key. -/
theorem runs_preprocess {σ t : ℕ} (hp : ParamBounds W σ t) {s : State}
    (hB : s.vars "B" = 3 * σ) (hP : s.vars "P" = (3 * σ) ^ t) (hT3 : s.vars "T3" = 3 ^ t)
    (ht : s.vars "t" = t) (ht1 : s.vars "t1" = t + 1) (hK : s.vars "K" = tableSize σ t) :
    Runs W preprocess s (fun s' => PreCtx σ t s' ∧
      ∀ y < tableSize σ t, (s'.arrs "tab").read y = entryOf σ t y) (preCost σ t) := by
  have hKW := hp.K_lt
  have ht1K := hp.t1_le
  set s₅ := ((((s.setArr "tab" (RArr.replicate (tableSize σ t) 0)).setArr "bu"
    (RArr.replicate t 0)).setArr "bl" (RArr.replicate t 0)).setArr "bv"
    (RArr.replicate t 0)).setArr "bt" (RArr.replicate t 0) with hs₅
  have hc₅ : PreCtx σ t s₅ := ⟨by simp [s₅, hB], by simp [s₅, hP], by simp [s₅, hT3],
    by simp [s₅, ht], by simp [s₅, ht1], by simp [s₅, hK], by simp [s₅], by simp [s₅],
    by simp [s₅], by simp [s₅], by simp [s₅]⟩
  have hallocs : Runs W preAllocs s (· = s₅)
      ((tableSize σ t + 3) + ((t + 3) + ((t + 3) + ((t + 3) + (t + 3))))) := by
    refine runs_seq (Q₁ := (· = s.setArr "tab" (RArr.replicate (tableSize σ t) 0)))
      (runs_alloc (by simp [Exp.eval, hK])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hK, words_of_lt]; omega)) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = (s.setArr "tab" (RArr.replicate (tableSize σ t) 0)).setArr "bu"
        (RArr.replicate t 0)))
      (runs_alloc (by simp [Exp.eval, ht])
        (by simp (disch := omega) [Exp.cost, Exp.eval, ht, words_of_lt]; omega)) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = ((s.setArr "tab" (RArr.replicate (tableSize σ t) 0)).setArr "bu"
        (RArr.replicate t 0)).setArr "bl" (RArr.replicate t 0)))
      (runs_alloc (by simp [Exp.eval, ht])
        (by simp (disch := omega) [Exp.cost, Exp.eval, ht, words_of_lt]; omega)) ?_
    rintro _ rfl
    refine runs_seq (Q₁ := (· = (((s.setArr "tab" (RArr.replicate (tableSize σ t) 0)).setArr "bu"
        (RArr.replicate t 0)).setArr "bl" (RArr.replicate t 0)).setArr "bv" (RArr.replicate t 0)))
      (runs_alloc (by simp [Exp.eval, ht])
        (by simp (disch := omega) [Exp.cost, Exp.eval, ht, words_of_lt]; omega)) ?_
    rintro _ rfl
    exact runs_alloc (by simp [Exp.eval, ht, s₅])
      (by simp (disch := omega) [Exp.cost, Exp.eval, ht, words_of_lt]; omega)
  refine (runs_seq (T₂ := tableSize σ t * (150 * (t + 1) * (t + 1) + 8) + 6) hallocs ?_).mono
    (fun _ h => h) (show _ ≤ preCost σ t by unfold preCost; ring_nf; omega)
  rintro _ rfl
  refine (runs_forUp (W := W) (i := "x") (hi := "K") (body := keyBody) (by decide)
    (by decide) (by decide) (c := 150 * (t + 1) * (t + 1))
    (fun y s' => PreCtx σ t s' ∧ ∀ z < y, (s'.arrs "tab").read z = entryOf σ t z)
    hc₅.hK hKW (by have := hp.W4; omega) ?_ ⟨hc₅, fun z hz => absurd hz (by omega)⟩ ?_).mono
    (fun s' h => h.1) le_rfl
  · rintro y s' v ⟨h1, h2⟩
    exact ⟨h1.setVar (by decide) v, by simpa using h2⟩
  · rintro y hy s' ⟨h1, h2⟩ hx _
    refine (runs_keyBody hp h1 hx hy).mono ?_ le_rfl
    rintro s'' ⟨h1', -, htab⟩
    refine ⟨h1', fun z hz => ?_⟩
    rw [htab, RArr.read_write]
    by_cases hzy : z = y
    · rw [ite_eq_left ⟨hzy, by rw [h1.sztab]; omega⟩, hzy]
    · rw [ite_eq_right (fun h => hzy h.1)]
      exact h2 z (by omega)

end MasekPaterson.WRAM
