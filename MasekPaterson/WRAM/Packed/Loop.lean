/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Packed.Init

/-!
# Packed Variant: the Main Loop in `O(1)` per Block

Inside a block row `[R0, R0 + r)` the registers `ur` and `lp` hold the packed row characters and
the packed left boundary codes, and `hp[j]` holds the packed top boundary codes of block column
`j`. One block (`pBlock`) then costs a constant number of operations:

1. `key := (3 vc[j] + hp[j]) + P ((3 ur + lp) + P (c + (t+1) r))` (this is `keyOf`, by
   `sideF_eq`);
2. `z := tab[key]`;
3. `hp[j] := cv[z % 3^t]` and `lp := cv[z / 3^t]` (bottom and right codes, converted to base `B`).

Finally `pSum` adds up the base-`B` digits of the last block row's `hp` words.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-- Packed top codes of block column `j` on row `i` of the DP table. -/
noncomputable def hpRow (σ t : ℕ) (u v : List ℕ) (i j : ℕ) : ℕ :=
  packF (3 * σ) (fun k => ghcode u v i (j * t + k)) (cwid t v.length j)

theorem PCtx.writeHp {σ t : ℕ} {u v : List ℕ} {s : State} (h : PCtx σ t u v s) (i x : ℕ) :
    PCtx σ t u v (s.setArr "hp" ((s.arrs "hp").write i x)) :=
  ⟨h.base.setArr (by decide) _, by simpa using h.cv, by simpa using h.vc, by simpa using h.szhp⟩

/-! ### One block -/

/-- The key, assembled from four packed words. -/
def pKeyExp : Exp :=
  (3 * Exp.load "vc" (.var "bj") + Exp.load "hp" (.var "bj")) +
    Exp.var "P" * ((3 * Exp.var "ur" + Exp.var "lp") +
      Exp.var "P" * (Exp.var "c" + Exp.var "t1" * Exp.var "r"))

/-- One block in `O(1)`. -/
def pBlock : Com :=
  .assign "c" (Exp.min (.var "t") (Exp.var "n" - Exp.var "bj" * .var "t")) ;;
  .assign "key" pKeyExp ;;
  .assign "z" (.load "tab" (.var "key")) ;;
  .store "hp" (.var "bj") (Exp.load "cv" (Exp.var "z" % .var "T3")) ;;
  .assign "lp" (Exp.load "cv" (Exp.var "z" / .var "T3"))

/-- Invariant of the column loop in the block row `[R0, R0 + r)`, after `bj` blocks. -/
def PColInv (σ t : ℕ) (u v : List ℕ) (R0 r bj : ℕ) (s : State) : Prop :=
  PCtx σ t u v s ∧ s.vars "R0" = R0 ∧ s.vars "r" = r ∧
  s.vars "ur" = packF (3 * σ) (fun k => u.getD (R0 + k) 0) r ∧
  s.vars "lp" = packF (3 * σ) (fun k => gvcode u v (R0 + k) (min (bj * t) v.length)) r ∧
  ∀ j < (v.length + t - 1) / t, (s.arrs "hp").read j = hpRow σ t u v (if j < bj then R0 + r else R0) j

theorem runs_pBlock {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {R0 r bj : ℕ}
    (hrm : R0 + r ≤ u.length) (hrt : r ≤ t) (hbj : bj < (v.length + t - 1) / t) {s : State}
    (hJ : PColInv σ t u v R0 r bj s) (hbjv : s.vars "bj" = bj) :
    Runs W pBlock s (PColInv σ t u v R0 r (bj + 1)) 60 := by
  obtain ⟨hctx, hR0, hr, hur, hlp, hhp⟩ := hJ
  have hp := hb.pb
  have hσ := hp.σ_pos
  have ht := hp.t_pos
  have hK := hp.K_lt
  have hPl := hp.P_le
  have ht1 := hp.t1_le
  have h32 := hp.three_pow_two_le
  have h3 := hp.three_pow_le
  have hmn := hb.mn
  have hW4 := hp.W4
  have hC := ceil_lt ht hbj
  have hnb := ceil_le (n := v.length) ht
  set C0 := bj * t with hC0
  set c := cwid t v.length bj with hcdef
  have hct : c ≤ t := min_le_left _ _
  have hcn : C0 + c ≤ v.length := by simp only [hcdef, cwid]; omega
  have hmin0 : min (bj * t) v.length = C0 := by omega
  have hmin1 : min ((bj + 1) * t) v.length = C0 + c := by
    simp only [hcdef, cwid, C0]; rw [Nat.add_mul, one_mul]; omega
  set U : ℕ → ℕ := fun k => u.getD (R0 + k) 0
  set L : ℕ → ℕ := fun k => gvcode u v (R0 + k) C0
  set V : ℕ → ℕ := fun k => v.getD (C0 + k) 0
  set T : ℕ → ℕ := fun k => ghcode u v R0 (C0 + k)
  set bot : ℕ → ℕ := fun k => ghcode u v (R0 + r) (C0 + k)
  set right : ℕ → ℕ := fun k => gvcode u v (R0 + k) (C0 + c)
  have hU : ∀ k < r, U k < σ := fun k hk => getD_lt_of_mem_lt hu (by omega)
  have hV : ∀ k < c, V k < σ := fun k hk => getD_lt_of_mem_lt hv (by omega)
  have hL : ∀ k < r, L k < 3 := fun k hk => by
    have := (gvcode_cast u v (i := R0 + k) (j := C0) (by omega) (by omega)).2; simp only [L]; omega
  have hT : ∀ k < c, T k < 3 := fun k hk => by
    have := (ghcode_cast u v (i := R0) (j := C0 + k) (by omega) (by omega)).2; simp only [T]; omega
  have hbot : ∀ k < c, bot k < 3 := fun k hk => by
    have := (ghcode_cast u v (i := R0 + r) (j := C0 + k) (by omega) (by omega)).2
    simp only [bot]; omega
  have hright : ∀ k < r, right k < 3 := fun k hk => by
    have := (gvcode_cast u v (i := R0 + k) (j := C0 + c) (by omega) (by omega)).2
    simp only [right]; omega
  have hval : ValidBlock σ t r c U L V T := ⟨hσ, hrt, hct, hU, hL, hV, hT⟩
  -- the four packed words
  have hvc : (s.arrs "vc").read bj = packF (3 * σ) V c := hctx.vc bj hbj
  have hhpb : (s.arrs "hp").read bj = packF (3 * σ) T c := by
    rw [hhp bj hbj, ite_eq_right (lt_irrefl _)]; rfl
  have hur' : s.vars "ur" = packF (3 * σ) U r := hur
  have hlp' : s.vars "lp" = packF (3 * σ) L r := by rw [hlp, hmin0]
  have hsV := sideF_eq σ V T c
  have hsU := sideF_eq σ U L r
  have hsVlt := sideF_lt hσ hV hT hct
  have hsUlt := sideF_lt hσ hU hL hrt
  set key := keyOf σ t r c U L V T with hkeydef
  have hkey : key < tableSize σ t := keyOf_lt hval
  have hPpos : 0 < (3 * σ) ^ t := pow_pos (by omega) t
  have e1 : c + (t + 1) * r ≤ (3 * σ) ^ t * (c + (t + 1) * r) := Nat.le_mul_of_pos_left _ hPpos
  have e2 : sideF σ U L r + (3 * σ) ^ t * (c + (t + 1) * r) ≤
      (3 * σ) ^ t * (sideF σ U L r + (3 * σ) ^ t * (c + (t + 1) * r)) :=
    Nat.le_mul_of_pos_left _ hPpos
  have e3 : key = sideF σ V T c +
      (3 * σ) ^ t * (sideF σ U L r + (3 * σ) ^ t * (c + (t + 1) * r)) := rfl
  have e4 : (3 * σ) ^ t * (3 * packF (3 * σ) U r + packF (3 * σ) L r +
      (3 * σ) ^ t * (c + (t + 1) * r)) < W := by rw [← hsU]; omega
  -- the table entry
  have hentry : entryOf σ t key = outCodeF t r c bot right :=
    entry_out hσ hrt hct ⟨hrm, hcn, hu, hv⟩
  have hE : outCodeF t r c bot right < 3 ^ (2 * t) := outCodeF_lt hrt hct hbot hright
  have hmod := outCodeF_mod (r := r) (right := right) hct hbot
  have hdiv := outCodeF_div (r := r) (right := right) hct hbot
  have hbl : packF 3 bot c < 3 ^ t := packF_le_pow (by norm_num) hbot hct
  have hrl : packF 3 right r < 3 ^ t := packF_le_pow (by norm_num) hright hrt
  have hcvb : (s.arrs "cv").read (packF 3 bot c) = packF (3 * σ) bot c := by
    rw [hctx.cv _ hbl, conv3_packF _ _ _ hbot]
  have hcvr : (s.arrs "cv").read (packF 3 right r) = packF (3 * σ) right r := by
    rw [hctx.cv _ hrl, conv3_packF _ _ _ hright]
  have hbW : packF (3 * σ) bot c < W := by
    have := hb.packB_lt (d := bot) hct (fun k hk => by have := hbot k hk; omega); omega
  have hrW : packF (3 * σ) right r < W := by
    have := hb.packB_lt (d := right) hrt (fun k hk => by have := hright k hk; omega); omega
  have hB := hctx.base.pre.hB
  have hP := hctx.base.pre.hP
  have hT3 := hctx.base.pre.hT3
  have ht' := hctx.base.pre.ht
  have ht1' := hctx.base.pre.ht1
  have hn' := hctx.base.hn
  -- c
  refine runs_seq (T₁ := 8) (T₂ := 30 + (3 + (6 + 6)))
    (Q₁ := fun s₁ => s₁ = s.setVar "c" c)
    (runs_assign (by simp [Exp.eval, BinOp.eval, ht', hn', hbjv, c, cwid])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, ht', hn', hbjv, words_of_lt]))
    ?_ |>.mono (fun _ h => h) (by omega)
  rintro _ rfl
  -- key
  refine runs_seq (T₁ := 30) (Q₁ := fun s₂ => s₂ = (s.setVar "c" c).setVar "key" key)
    (runs_assign (by simp [pKeyExp, Exp.eval, BinOp.eval, hbjv, hvc, hhpb, hur', hlp', hP, ht1',
        hr, e3, hsV, hsU])
      (by simp (disch := omega) [pKeyExp, Exp.cost, Exp.eval, BinOp.eval, hbjv, hvc, hhpb, hur',
        hlp', hP, ht1', hr, words_of_lt])) ?_
  rintro _ rfl
  -- z
  refine runs_seq (T₁ := 3)
    (Q₁ := fun s₃ => s₃ = ((s.setVar "c" c).setVar "key" key).setVar "z" (outCodeF t r c bot right))
    (runs_assign (by simp [Exp.eval, hctx.base.tab key hkey, hentry])
      (by simp (disch := omega) [Exp.cost, Exp.eval, words_of_lt])) ?_
  rintro _ rfl
  set s₃ := ((s.setVar "c" c).setVar "key" key).setVar "z" (outCodeF t r c bot right)
  have hjsz : bj < (s₃.arrs "hp").size := by simp [s₃, hctx.szhp, hbj]
  -- hp[bj]
  refine runs_seq (T₁ := 6)
    (Q₁ := fun s₄ => s₄ = s₃.setArr "hp" ((s₃.arrs "hp").write bj (packF (3 * σ) bot c)))
    (runs_store (by simp [Exp.eval, BinOp.eval, s₃, hbjv, hT3, hmod, hcvb])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, s₃, hbjv, hT3, hmod, hcvb,
        words_of_lt])) ?_
  rintro _ rfl
  -- lp
  refine runs_assign ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
  · exact (((((hctx.setVar (by decide) _).setVar (by decide) _).setVar (by decide) _).writeHp
      _ _).setVar (by decide) _)
  · simp [s₃, hR0]
  · simp [s₃, hr]
  · simp [s₃, hur]; rfl
  · rw [hmin1]
    simp [s₃, Exp.eval, BinOp.eval, hT3, hdiv, hcvr]; rfl
  · intro j hj
    simp only [State.setVar_arrs, State.setArr_arrs, ite_true, RArr.read_write, s₃]
    rw [hhp j hj]
    by_cases e : j = bj
    · subst e; simp [hctx.szhp, not_le.mpr hj, hpRow, bot, C0, c]
    · rw [ite_eq_right (by simp [e])]
      congr 1
      by_cases hlt : j < bj
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]
  · simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, s₃, hT3, hdiv, words_of_lt]

/-! ### One block row -/

/-- One block row: set `R0`, `r`, pack the row characters and the left boundary, run the
blocks. -/
def pRow : Com :=
  .assign "R0" (Exp.var "bi" * .var "t") ;;
  .assign "r" (Exp.min (.var "t") (Exp.var "m" - .var "R0")) ;;
  packLoop "ur" "pw" "k" "r" (.var "B") (Exp.load "u" (Exp.var "R0" + Exp.var "k")) ;;
  packLoop "lp" "pw" "k" "r" (.var "B") 2 ;;
  forUp "bj" "nbc" pBlock

/-- Invariant of the row loop after `bi` block rows. -/
def PRowInv (σ t : ℕ) (u v : List ℕ) (bi : ℕ) (s : State) : Prop :=
  PCtx σ t u v s ∧ ∀ j < (v.length + t - 1) / t,
    (s.arrs "hp").read j = hpRow σ t u v (min (bi * t) u.length) j

/-- Cost of one block row. -/
def pRowCost (t n : ℕ) : ℕ := (n + t - 1) / t * 68 + 48 * t + 36

theorem runs_pRow {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {bi : ℕ}
    (hbi : bi < (u.length + t - 1) / t) {s : State}
    (hI : PRowInv σ t u v bi s) (hbiv : s.vars "bi" = bi) :
    Runs W pRow s (PRowInv σ t u v (bi + 1)) (pRowCost t v.length) := by
  obtain ⟨hctx, hhp⟩ := hI
  have hp := hb.pb
  have hσ := hp.σ_pos
  have ht := hp.t_pos
  have hK := hp.K_lt
  have hPl := hp.P_le
  have ht1 := hp.t1_le
  have hmn := hb.mn
  have hW4 := hp.W4
  have hR := ceil_lt ht hbi
  have hmb := ceil_le (n := u.length) ht
  have hnb := ceil_le (n := v.length) ht
  set R0 := bi * t with hR0def
  set r := min t (u.length - R0) with hrdef
  have hrt : r ≤ t := min_le_left _ _
  have hrm : R0 + r ≤ u.length := by omega
  have hmin0 : min R0 u.length = R0 := by omega
  have hmin1 : min ((bi + 1) * t) u.length = R0 + r := by
    rw [Nat.add_mul, one_mul]; omega
  have hpr : (3 * σ) ^ r ≤ (3 * σ) ^ t := Nat.pow_le_pow_right (by omega) hrt
  have hpos : 0 < 3 * σ := by omega
  -- R0 and r
  refine runs_seq (T₁ := 4) (T₂ := 6 + ((r * (2 * 4 + 16) + 10) + ((r * (2 * 4 + 16) + 10) +
      ((v.length + t - 1) / t * (60 + 8) + 6))))
    (Q₁ := fun s₁ => s₁ = s.setVar "R0" R0)
    (runs_assign (by simp [Exp.eval, BinOp.eval, hbiv, hctx.base.pre.ht, R0])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hbiv, hctx.base.pre.ht, words_of_lt])) ?_
    |>.mono (fun _ h => h) (by unfold pRowCost; nlinarith)
  rintro _ rfl
  refine runs_seq (T₁ := 6) (Q₁ := fun s₂ => s₂ = (s.setVar "R0" R0).setVar "r" r)
    (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.base.pre.ht, hctx.base.hm, r, R0])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hctx.base.pre.ht, hctx.base.hm,
        words_of_lt])) ?_
  rintro _ rfl
  set s₂ := (s.setVar "R0" R0).setVar "r" r
  have hc₂ : PCtx σ t u v s₂ := (hctx.setVar (by decide) _).setVar (by decide) _
  -- pack the row characters
  refine runs_seq (T₁ := r * (2 * 4 + 16) + 10)
    (Q₁ := fun s₃ => s₃.vars "ur" = packF (3 * σ) (fun k => u.getD (R0 + k) 0) r ∧
      SameExcept s₂ s₃ ["ur", "pw", "k"])
    (runs_packLoop (d := fun k => u.getD (R0 + k) 0) (cd := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp [s₂]) (by omega) hpos
      (by omega) (fun k hk => by have := getD_lt_of_mem_lt hu (i := R0 + k) (by omega); omega)
      (by omega)
      (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hc₂.base.pre.hB],
        by simp [Exp.cost]⟩)
      (fun s' hs' hk => by
        have hR0' : s'.vars "R0" = R0 := by rw [hs'.2 "R0" (by decide)]; simp [s₂]
        refine ⟨by simp [Exp.eval, BinOp.eval, hs'.1, hc₂.base.hu, hR0', s₂], ?_⟩
        simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hR0', words_of_lt])) ?_
  rintro s₃ ⟨hur₃, hs₃⟩
  have hc₃ : PCtx σ t u v s₃ :=
    hc₂.frame (c := packLoop "ur" "pw" "k" "r" (.var "B") 2) ⟨fun x hx =>
      hs₃.2 x (by simpa [mem_packLoop_mods] using hx), fun A _ => by rw [hs₃.1],
      fun A _ => by rw [hs₃.1]⟩ (by decide) (by decide) (by decide)
  have hr₃ : s₃.vars "r" = r := by rw [hs₃.2 "r" (by decide)]; simp [s₂]
  -- pack the left boundary (all 2)
  refine runs_seq (T₁ := r * (2 * 4 + 16) + 10)
    (Q₁ := fun s₄ => s₄.vars "lp" = twos σ r ∧ SameExcept s₃ s₄ ["lp", "pw", "k"])
    (runs_packLoop (d := fun _ => 2) (cd := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hr₃ (by omega) hpos
      (by omega) (fun k hk => by omega) (by omega)
      (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hc₃.base.pre.hB],
        by simp [Exp.cost]⟩)
      (fun s' hs' hk => ⟨by simp [Exp.eval],
        by simp (disch := omega) [Exp.cost, words_of_lt]⟩)) ?_
  rintro s₄ ⟨hlp₄, hs₄⟩
  have hc₄ : PCtx σ t u v s₄ :=
    hc₃.frame (c := packLoop "lp" "pw" "k" "r" (.var "B") 2) ⟨fun x hx =>
      hs₄.2 x (by simpa [mem_packLoop_mods] using hx), fun A _ => by rw [hs₄.1],
      fun A _ => by rw [hs₄.1]⟩ (by decide) (by decide) (by decide)
  have hvars : ∀ x ∈ ["R0", "r", "ur"], s₄.vars x = s₃.vars x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact hs₄.2 _ (by decide)
  -- the column loop
  refine (runs_forUp (W := W) (i := "bj") (hi := "nbc") (body := pBlock) (c := 60)
    (by decide) (by decide) (by decide) (PColInv σ t u v R0 r) hc₄.base.hnbc (by omega)
    (by omega) ?_ ?_ ?_).mono ?_ le_rfl
  · rintro k s' val ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1.setVar (by decide) val, by simp [h2], by simp [h3], by simp [h4], by simp [h5],
      by simpa using h6⟩
  · refine ⟨hc₄, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
    · rw [hvars "R0" (by simp), hs₃.2 "R0" (by decide)]; simp [s₂]
    · rw [hvars "r" (by simp), hr₃]
    · rw [hvars "ur" (by simp), hur₃]
    · rw [hlp₄, twos]
      refine packF_congr (fun k hk => ?_)
      simp [gvcode_zero_col u v (show R0 + k < u.length by omega)]
    · rw [hs₄.1, hs₃.1]
      simp only [s₂, State.setVar_arrs]
      rw [hhp j hj, hmin0]
      simp
  · rintro k hk s' hJ hkv -
    exact runs_pBlock hb hu hv hrm hrt hk hJ hkv
  · rintro s' ⟨⟨h1, -, -, -, -, h6⟩, -, -⟩
    refine ⟨h1, fun j hj => ?_⟩
    rw [h6 j hj, ite_eq_left hj, hmin1]

/-! ### The final sum -/

/-- Add the base-`B` digits of `hp[bj]` (the bottom-row codes of block column `bj`) to `res`. -/
def pSumBody : Com :=
  .assign "c" (Exp.min (.var "t") (Exp.var "n" - Exp.var "bj" * .var "t")) ;;
  .assign "y" (Exp.load "hp" (.var "bj")) ;;
  unpackLoop "y" "k" "c" (.var "B") (.assign "res" (Exp.var "res" + Exp.var "y" % .var "B"))

/-- `res := m + Σ (bottom-row codes) - n`, i.e. `D(m, n)`. -/
def pSum : Com :=
  .assign "res" (.var "m") ;;
  forUp "bj" "nbc" pSumBody ;;
  .assign "res" (Exp.var "res" - .var "n")

/-- Cost of `pSum`. -/
def pSumCost (t n : ℕ) : ℕ := (n + t - 1) / t * (20 * t + 28) + 14

theorem runs_pSum {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    {s : State} (hctx : PCtx σ t u v s)
    (hhp : ∀ j < (v.length + t - 1) / t, (s.arrs "hp").read j = hpRow σ t u v u.length j) :
    Runs W pSum s (fun s' => s'.vars "res" = editDist u v) (pSumCost t v.length) := by
  have hp := hb.pb
  have hσ := hp.σ_pos
  have ht := hp.t_pos
  have hK := hp.K_lt
  have hPl := hp.P_le
  have hBl := hp.B_le
  have ht1 := hp.t1_le
  have hmn := hb.mn
  have hW4 := hp.W4
  have hnb := ceil_le (n := v.length) ht
  have hB := hctx.base.pre.hB
  have ht' := hctx.base.pre.ht
  have hn' := hctx.base.hn
  -- the outer invariant
  let I : ℕ → State → Prop := fun bj s' =>
    s'.arrs = s.arrs ∧ s'.vars "n" = v.length ∧ s'.vars "t" = t ∧ s'.vars "B" = 3 * σ ∧
      ((s'.vars "res" : ℕ) : ℤ) = globalD u v u.length (min (bj * t) v.length) +
        (min (bj * t) v.length : ℕ) ∧
      s'.vars "res" ≤ u.length + 2 * min (bj * t) v.length
  refine runs_seq (T₁ := 2) (T₂ := ((v.length + t - 1) / t * (20 * t + 20 + 8) + 6) + 4)
    (Q₁ := fun s₁ => s₁ = s.setVar "res" u.length)
    (runs_assign (by simp [Exp.eval, hctx.base.hm]) (by simp [Exp.cost])) ?_ |>.mono
    (fun _ h => h) (by unfold pSumCost; rw [show 20 * t + 20 + 8 = 20 * t + 28 by ring]; omega)
  rintro _ rfl
  refine runs_seq (runs_forUp (W := W) (i := "bj") (hi := "nbc") (c := 20 * t + 20)
    (body := pSumBody) (by decide) (by decide) (by decide) I (by simp [hctx.base.hnbc])
    (by omega) (by omega) ?_ ?_ ?_) ?_
  · rintro k s' val ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simpa using h5,
      by simpa using h6⟩
  · refine ⟨by simp, by simp [hn'], by simp [ht'], by simp [hB], ?_, by simp⟩
    simp [globalD_length_zero]
  · rintro bj hbj s' ⟨h1, h2, h3, h4, h5, h6⟩ hbjv -
    have hC := ceil_lt ht hbj
    set C0 := bj * t with hC0
    set c := cwid t v.length bj with hcdef
    have hct : c ≤ t := min_le_left _ _
    have hcn : C0 + c ≤ v.length := by simp only [hcdef, cwid]; omega
    have hmin0 : min (bj * t) v.length = C0 := by omega
    have hmin1 : min ((bj + 1) * t) v.length = C0 + c := by
      simp only [hcdef, cwid, C0]; rw [Nat.add_mul, one_mul]; omega
    set bot : ℕ → ℕ := fun k => ghcode u v u.length (C0 + k)
    have hbot : ∀ k < c, bot k < 3 * σ := fun k hk => by
      have := (ghcode_cast u v (i := u.length) (j := C0 + k) le_rfl (by omega)).2
      simp only [bot]; omega
    set Y := packF (3 * σ) bot c
    have hY : (s'.arrs "hp").read bj = Y := by rw [h1, hhp bj hbj]; rfl
    have hYW : Y < W := by have := hb.packB_lt hct hbot; omega
    -- c
    refine runs_seq (T₁ := 8) (T₂ := 3 + (c * (6 + 1 + 11) + 6))
      (Q₁ := fun s₁ => s₁ = s'.setVar "c" c)
      (runs_assign (by simp [Exp.eval, BinOp.eval, h2, h3, hbjv, c, cwid])
        (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, h2, h3, hbjv, words_of_lt]))
      ?_ |>.mono (fun _ h => h) (by nlinarith)
    rintro _ rfl
    -- y
    refine runs_seq (T₁ := 3) (Q₁ := fun s₂ => s₂ = (s'.setVar "c" c).setVar "y" Y)
      (runs_assign (by simp [Exp.eval, hbjv, hY])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hbjv, words_of_lt])) ?_
    rintro _ rfl
    -- the digit loop
    let J : ℕ → State → Prop := fun k s'' =>
      s''.arrs = s.arrs ∧ s''.vars "n" = v.length ∧ s''.vars "t" = t ∧
        s''.vars "B" = 3 * σ ∧ s''.vars "c" = c ∧
        ((s''.vars "res" : ℕ) : ℤ) = globalD u v u.length (C0 + k) + (C0 + k : ℕ) ∧
        s''.vars "res" ≤ u.length + 2 * (C0 + k)
    refine (runs_unpackLoop (W := W) (y := "y") (k := "k") (len := "c") (B := .var "B")
      (wr := .assign "res" (Exp.var "res" + Exp.var "y" % .var "B")) (by decide) (by decide)
      (by simp [Com.mods]) (by simp [Com.mods]) (by simp [Com.mods]) (by decide)
      (n := c) (Bv := 3 * σ) (Y := Y) (cB := 1) (cw := 6) J (by simp) (by omega) (by omega)
      (by omega) (by simp) hYW ?_ ?_ ?_ ?_).mono ?_ le_rfl
    · rintro k s'' x val hx ⟨g1, g2, g3, g4, g5, g6, g7⟩
      have hx1 : ("n" : String) ≠ x := by rcases hx with rfl | rfl <;> decide
      have hx2 : ("t" : String) ≠ x := by rcases hx with rfl | rfl <;> decide
      have hx3 : ("B" : String) ≠ x := by rcases hx with rfl | rfl <;> decide
      have hx4 : ("c" : String) ≠ x := by rcases hx with rfl | rfl <;> decide
      have hx5 : ("res" : String) ≠ x := by rcases hx with rfl | rfl <;> decide
      exact ⟨by simp [g1], by simp [hx1, g2], by simp [hx2, g3], by simp [hx3, g4],
        by simp [hx4, g5], by simp [hx5, g6], by simp [hx5, g7]⟩
    · refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp, ?_, ?_⟩
      · simp only [State.setVar_vars, show ("res" : String) ≠ "y" by decide,
          show ("res" : String) ≠ "c" by decide, ite_false, Nat.add_zero]
        rw [h5, hmin0]
      · simp only [State.setVar_vars, show ("res" : String) ≠ "y" by decide,
          show ("res" : String) ≠ "c" by decide, ite_false, Nat.add_zero]
        rw [hmin0] at h6; exact h6
    · rintro k s'' ⟨-, -, -, g4, -, -, -⟩
      exact ⟨by simp [Exp.eval, g4], by simp [Exp.cost]⟩
    · rintro k hk s'' ⟨g1, g2, g3, g4, g5, g6, g7⟩ hkv hyv
      have hdig : Y / (3 * σ) ^ k % (3 * σ) = ghcode u v u.length (C0 + k) :=
        digitF_packF hbot k hk
      have hg := (ghcode_cast u v (i := u.length) (j := C0 + k) le_rfl (by omega)).2
      have hrow := globalD_row_sum u v (k := C0 + k) (by omega)
      have hYk : Y / (3 * σ) ^ k ≤ Y := Nat.div_le_self _ _
      refine runs_assign ⟨by simp [g1], by simp [g2], by simp [g3], by simp [g4], by simp [g5],
        ?_, ?_⟩ ?_
      · simp only [State.setVar_vars, ite_true, Exp.eval, BinOp.eval, hyv, g4, hdig]
        push_cast at hrow ⊢
        rw [show C0 + (k + 1) = C0 + k + 1 by omega]
        omega
      · simp only [State.setVar_vars, ite_true, Exp.eval, BinOp.eval, hyv, g4, hdig]
        omega
      · simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hyv, g4, hdig, words_of_lt]
    · rintro s'' ⟨g1, g2, g3, g4, -, g6, g7⟩
      refine ⟨g1, g2, g3, g4, ?_, ?_⟩ <;> rw [hmin1]
      · exact g6
      · exact g7
  -- res - n
  rintro s₂ ⟨⟨-, h2, -, -, h5, h6⟩, -, -⟩
  have hfull : min ((v.length + t - 1) / t * t) v.length = v.length := by
    have := le_ceil_mul (n := v.length) ht; omega
  rw [hfull, globalD_full] at h5
  rw [hfull] at h6
  refine runs_assign ?_ ?_
  · simp only [State.setVar_vars, ite_true, Exp.sub_def, Exp.eval, BinOp.eval, h2]
    omega
  · simp (disch := omega) [Exp.cost, Exp.eval, h2, words_of_lt]

end MasekPaterson.WRAM
