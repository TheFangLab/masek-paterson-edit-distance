/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Loops
import MasekPaterson.WRAM.BlockDP

/-!
# The Block DP Program on Difference Codes

`blockProg` evaluates the anchored DP of one `r × c` block **directly on difference codes**
(`{0, 1, 2}`), using arrays `bu` (row characters), `bl` (left codes), `bv` (column characters),
`bt` (top codes). For each cell it computes `e = min (min h v) cost`, writes the new horizontal code
`e + 2 - v` into `bt[j]` and keeps the new vertical code `e + 2 - h` in register `vr`. Afterwards
`bt` holds the bottom codes and `bl` the right codes of the block (`runs_blockProg`), in time
`r * (40 c + 40) + 6`.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-- One DP cell. -/
def cellBody : Com :=
  .assign "h" (.load "bt" (.var "j")) ;;
  .assign "e" (Exp.min (Exp.min (.var "h") (.var "vr"))
    (1 - Exp.eq (.load "bu" (.var "i")) (.load "bv" (.var "j")))) ;;
  .store "bt" (.var "j") (Exp.var "e" + 2 - .var "vr") ;;
  .assign "vr" (Exp.var "e" + 2 - .var "h")

/-- One DP row. -/
def rowBody : Com :=
  .assign "vr" (.load "bl" (.var "i")) ;;
  forUp "j" "c" cellBody ;;
  .store "bl" (.var "i") (.var "vr")

/-- The whole block. -/
def blockProg : Com := forUp "i" "r" rowBody

theorem one_sub_eq_cellCost (U V : ℕ → ℕ) (i j : ℕ) :
    1 - (if U i = V j then 1 else 0) = cellCost U V i j := by
  unfold cellCost; split_ifs <;> rfl

section

variable {U V L T : ℕ → ℕ} {r c : ℕ}

theorem runs_cellBody (hW : 4 ≤ W) (hL2 : ∀ k < r, L k ≤ 2) (hT2 : ∀ k < c, T k ≤ 2)
    {i j : ℕ} (hi : i < r) (hj : j < c) (hiW : i < W) (hcW : c < W) (hUW : U i < W)
    (hVW : V j < W)
    {s : State} (hsi : s.vars "i" = i) (hsj : s.vars "j" = j)
    (hvr : s.vars "vr" = vcode U V L T i j) (hbt : (s.arrs "bt").read j = hcode U V L T i j)
    (hbu : (s.arrs "bu").read i = U i) (hbv : (s.arrs "bv").read j = V j) :
    Runs W cellBody s (fun s' => s'.vars "vr" = vcode U V L T i (j + 1) ∧
      s'.arrs "bt" = (s.arrs "bt").write j (hcode U V L T (i + 1) j)) 28 := by
  have hh2 := (hcode_cast U V L T hL2 hT2 hi.le hj).2
  have hv2 := (vcode_cast U V L T hL2 hT2 hi hj.le).2
  obtain ⟨hnew, hnewv⟩ := cell_codes U V L T hL2 hT2 hi hj
  have hcc : cellCost U V i j ≤ 1 := by unfold cellCost; split_ifs <;> omega
  have hjW : j < W := by omega
  refine runs_seq (Q₁ := fun x => x = s.setVar "h" (hcode U V L T i j)) (T₁ := 3) (T₂ := 25)
    (runs_assign (by simp [Exp.eval, hsj, hbt])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hsj, words_of_lt])) ?_
  rintro _ rfl
  refine runs_seq (Q₁ := fun x => x = (s.setVar "h" (hcode U V L T i j)).setVar "e"
      (min (min (hcode U V L T i j) (vcode U V L T i j)) (cellCost U V i j)))
    (T₁ := 12) (T₂ := 13) (runs_assign ?_ ?_) ?_
  · simp [Exp.eval, BinOp.eval, hsi, hsj, hvr, hbu, hbv, one_sub_eq_cellCost]
  · simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hsi, hsj, hvr, hbu, hbv,
      one_sub_eq_cellCost, words_of_lt]
  rintro _ rfl
  refine runs_seq (Q₁ := fun x => x = ((s.setVar "h" (hcode U V L T i j)).setVar "e"
      (min (min (hcode U V L T i j) (vcode U V L T i j)) (cellCost U V i j))).setArr "bt"
      ((s.arrs "bt").write j (hcode U V L T (i + 1) j))) (T₁ := 7) (T₂ := 6)
    (runs_store ?_ ?_) ?_
  · simp [Exp.eval, BinOp.eval, hsj, hvr, hnew]
  · simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hsj, hvr, words_of_lt]
  rintro _ rfl
  refine runs_assign ⟨by simp [Exp.eval, BinOp.eval, hnewv], by simp⟩ ?_
  simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, words_of_lt]

/-- Invariant of the inner (column) loop of row `i`, relative to the row's start state `s₀`. -/
def InnerInv (U V L T : ℕ → ℕ) (c i : ℕ) (s₀ : State) (j : ℕ) (s : State) : Prop :=
  s.vars "vr" = vcode U V L T i j ∧ s.vars "i" = i ∧
    (∀ k < c, k < j → (s.arrs "bt").read k = hcode U V L T (i + 1) k) ∧
    (∀ k < c, j ≤ k → (s.arrs "bt").read k = hcode U V L T i k) ∧
    (s.arrs "bt").size = (s₀.arrs "bt").size ∧
    ∀ A, A ≠ "bt" → s.arrs A = s₀.arrs A

theorem runs_rowBody (hW : 4 ≤ W) (hL2 : ∀ k < r, L k ≤ 2) (hT2 : ∀ k < c, T k ≤ 2)
    {i : ℕ} (hi : i < r) (hiW : i < W) (hcW : c < W) (hUW : U i < W) (hVW : ∀ k < c, V k < W)
    {s : State} (hsi : s.vars "i" = i) (hsc : s.vars "c" = c)
    (hbt : ∀ k < c, (s.arrs "bt").read k = hcode U V L T i k)
    (hbl : (s.arrs "bl").read i = L i) (hbu : (s.arrs "bu").read i = U i)
    (hbv : ∀ k < c, (s.arrs "bv").read k = V k) (hsz : c ≤ (s.arrs "bt").size) :
    Runs W rowBody s (fun s' =>
      (∀ k < c, (s'.arrs "bt").read k = hcode U V L T (i + 1) k) ∧
      s'.arrs "bl" = (s.arrs "bl").write i (vcode U V L T i c) ∧
      (s'.arrs "bt").size = (s.arrs "bt").size ∧
      ∀ A, A ≠ "bt" → A ≠ "bl" → s'.arrs A = s.arrs A) (36 * c + 12) := by
  have hrW : L i < W := by have := hL2 i hi; omega
  set s₁ := s.setVar "vr" (L i)
  have hinner : Runs W (forUp "j" "c" cellBody) s₁
      (fun s' => InnerInv U V L T c i s₁ c s' ∧ s'.vars "j" = c ∧ s'.vars "c" = c)
      (c * (28 + 8) + 6) := by
    refine runs_forUp (by decide) (by decide) (by decide) (InnerInv U V L T c i s₁)
      (by simp [s₁, hsc]) hcW (by omega) ?_ ?_ ?_
    · rintro j s' v ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by simp [h1], by simp [h2], by simpa using h3, by simpa using h4, by simpa using h5,
        by simpa using h6⟩
    · refine ⟨by simp [s₁, vcode_zero], by simp [s₁, hsi], fun k _ hk => absurd hk (by omega),
        fun k hk _ => by simp [s₁, hbt k hk], rfl, fun _ _ => rfl⟩
    · rintro j hj s' ⟨hvr, hsi', hlt, hge, hsz', harr⟩ hsj _
      have hbu' : (s'.arrs "bu").read i = U i := by rw [harr "bu" (by decide)]; simp [s₁, hbu]
      have hbv' : (s'.arrs "bv").read j = V j := by
        rw [harr "bv" (by decide)]; simp [s₁, hbv j hj]
      have hjsz : j < (s'.arrs "bt").size := by
        rw [hsz']; simp only [s₁, State.setVar_arrs]; omega
      refine (runs_cellBody hW hL2 hT2 hi hj hiW hcW hUW (hVW j hj) hsi' hsj hvr
        (hge j hj le_rfl) hbu' hbv').mono_frame ?_ le_rfl
      rintro s'' ⟨hvr'', hbt''⟩ hf
      refine ⟨hvr'', by rw [hf.vars "i" (by decide), hsi'], ?_, ?_, ?_, ?_⟩
      · intro k hk hkj
        rw [hbt'', RArr.read_write]
        by_cases hkj' : k = j
        · subst hkj'; simp [hjsz]
        · simp [hkj']; exact hlt k hk (by omega)
      · intro k hk hkj
        rw [hbt'', RArr.read_write_ne _ _ (by omega)]
        exact hge k hk (by omega)
      · rw [hbt'', RArr.size_write, hsz']
      · intro A hA
        rw [hf.arrs A (by simp [cellBody, Com.amods, hA]), harr A hA]
  refine runs_seq (Q₁ := fun x => x = s₁) (T₁ := 3) (T₂ := c * (28 + 8) + 6 + 3)
    (runs_assign (by simp [s₁, Exp.eval, hsi, hbl])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hsi, words_of_lt])) ?_ |>.mono (fun _ h => h)
      (by ring_nf; omega)
  rintro _ rfl
  refine runs_seq hinner ?_
  rintro s' ⟨⟨hvr, hsi', hlt, -, hsz', harr⟩, -, -⟩
  refine runs_store ⟨?_, ?_, ?_, ?_⟩ ?_
  · intro k hk
    simp only [State.setArr_arrs, String.reduceEq, ite_false]
    exact hlt k hk hk
  · simp [Exp.eval, hsi', hvr, harr "bl" (by decide), s₁]
  · simp [hsz', s₁]
  · intro A hA hA'
    simp [hA', harr A hA, s₁]
  · have hv2 := (vcode_cast U V L T hL2 hT2 hi le_rfl).2
    simp (disch := omega) [Exp.cost, Exp.eval, hsi', hvr, words_of_lt]

/-- **Block program correctness and cost.** -/
theorem runs_blockProg (hW : 4 ≤ W) (hL2 : ∀ k < r, L k ≤ 2) (hT2 : ∀ k < c, T k ≤ 2)
    (hrW : r < W) (hcW : c < W) (hUW : ∀ k < r, U k < W) (hVW : ∀ k < c, V k < W)
    {s : State} (hr : s.vars "r" = r) (hc : s.vars "c" = c)
    (hbu : ∀ k < r, (s.arrs "bu").read k = U k) (hbl : ∀ k < r, (s.arrs "bl").read k = L k)
    (hbv : ∀ k < c, (s.arrs "bv").read k = V k) (hbt : ∀ k < c, (s.arrs "bt").read k = T k)
    (hszl : r ≤ (s.arrs "bl").size) (hszt : c ≤ (s.arrs "bt").size) :
    Runs W blockProg s (fun s' =>
      (∀ k < c, (s'.arrs "bt").read k = hcode U V L T r k) ∧
      (∀ k < r, (s'.arrs "bl").read k = vcode U V L T k c)) (r * (40 * c + 40) + 6) := by
  let I : ℕ → State → Prop := fun i s' =>
    (∀ k < c, (s'.arrs "bt").read k = hcode U V L T i k) ∧
    (∀ k < r, k < i → (s'.arrs "bl").read k = vcode U V L T k c) ∧
    (∀ k < r, i ≤ k → (s'.arrs "bl").read k = L k) ∧
    (s'.arrs "bt").size = (s.arrs "bt").size ∧ (s'.arrs "bl").size = (s.arrs "bl").size ∧
    s'.arrs "bu" = s.arrs "bu" ∧ s'.arrs "bv" = s.arrs "bv" ∧ s'.vars "c" = c
  have h := runs_forUp (W := W) (i := "i") (hi := "r") (body := rowBody) (by decide)
    (by decide) (by decide) (c := 36 * c + 12) I hr hrW (by omega) ?_ ?_ ?_
  · refine h.mono (fun s' hs => ⟨hs.1.1, fun k hk => hs.1.2.1 k hk hk⟩) ?_
    nlinarith
  · rintro i s' v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5, by simpa using h6, by simpa using h7, by simp [h8]⟩
  · exact ⟨fun k hk => by rw [hbt k hk, hcode_zero], fun k _ hk => absurd hk (by omega),
      fun k hk _ => hbl k hk, rfl, rfl, rfl, rfl, hc⟩
  · rintro i hi s' ⟨hbt', hlt, hge, hszt', hszl', hbu', hbv', hc'⟩ hsi _
    have hisz : i < (s'.arrs "bl").size := by rw [hszl']; omega
    refine (runs_rowBody hW hL2 hT2 hi (by omega) hcW (hUW i hi) hVW hsi hc' hbt'
      (hge i hi le_rfl) (by rw [hbu']; exact hbu i hi) (fun k hk => by rw [hbv']; exact hbv k hk)
      (by rw [hszt']; exact hszt)).mono_frame ?_ le_rfl
    rintro s'' ⟨hbt'', hbl'', hszt'', hrest⟩ hf
    refine ⟨hbt'', ?_, ?_, by rw [hszt'', hszt'], ?_, by rw [hrest "bu" (by decide) (by decide),
      hbu'], by rw [hrest "bv" (by decide) (by decide), hbv'],
      by rw [hf.vars "c" (by decide), hc']⟩
    · intro k hk hki
      rw [hbl'', RArr.read_write]
      by_cases hk' : k = i
      · subst hk'; simp [hisz]
      · simp [hk']; exact hlt k hk (by omega)
    · intro k hk hki
      rw [hbl'', RArr.read_write_ne _ _ (by omega)]
      exact hge k hk (by omega)
    · rw [hbl'', RArr.size_write, hszl']

end

end MasekPaterson.WRAM
