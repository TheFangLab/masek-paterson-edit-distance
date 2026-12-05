/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Packed.Codes

/-!
# Packed Variant: Context and Initialisation

Arrays of the packed main phase (with `B = 3σ` and `nbc` block columns):

* `cv[y] = conv3 B y` for `y < 3^t` (base-`3` to base-`B` conversion table, `convInit`);
* `vc[j]` = the characters of block column `j`, packed in base `B` (`colInit`);
* `hp[j]` = the top boundary codes of block column `j` in the current block row, packed in
  base `B` (initially all `2`, `colInit`).

`PCtx` collects the facts that stay true during the main loop.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-! ### Block columns -/

/-- Width of block column `j`. -/
def cwid (t n j : ℕ) : ℕ := min t (n - j * t)

/-- Packed characters of block column `j`. -/
def vPack (σ t : ℕ) (v : List ℕ) (j : ℕ) : ℕ :=
  packF (3 * σ) (fun k => v.getD (j * t + k) 0) (cwid t v.length j)

/-- Packed all-`2` boundary of length `len` (the boundary of the empty prefix). -/
def twos (σ len : ℕ) : ℕ := packF (3 * σ) (fun _ => 2) len

/-! ### Frame lemmas for `MainPre` -/

theorem MainPre.frame {σ t : ℕ} {u v : List ℕ} {s s' : State} {c : Com}
    (h : MainPre σ t u v s) (hf : Frame c s s')
    (hm : ∀ x ∈ mainRegs, x ∉ c.mods) (ha : ∀ A ∈ ["tab", "u", "v"], A ∉ c.amods)
    (hal : ∀ A ∈ preArrs, A ∉ c.allocs) : MainPre σ t u v s' := by
  simp only [mainRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hm ha
  refine ⟨h.pre.frame hf (by simp [preRegs, hm]) hal, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy; rw [hf.arrs _ ha.1]; exact h.tab y hy
  · rw [hf.vars _ hm.2.2.2.2.2.2.1, h.hm]
  · rw [hf.vars _ hm.2.2.2.2.2.2.2.1, h.hn]
  · rw [hf.vars _ hm.2.2.2.2.2.2.2.2.1, h.hnbr]
  · rw [hf.vars _ hm.2.2.2.2.2.2.2.2.2, h.hnbc]
  · rw [hf.arrs _ ha.2.1, h.hu]
  · rw [hf.arrs _ ha.2.2, h.hv]

theorem MainPre.setVar {σ t : ℕ} {u v : List ℕ} {s : State} (h : MainPre σ t u v s) {x : Var}
    (hx : x ∉ mainRegs) (val : ℕ) : MainPre σ t u v (s.setVar x val) :=
  h.frame (c := .assign x 0)
    ⟨fun y hy => by simp only [Com.mods, List.mem_singleton] at hy; simp [hy],
      fun _ _ => rfl, fun _ _ => rfl⟩
    (fun y hy hy' => by
      simp only [Com.mods, List.mem_singleton] at hy'; exact hx (hy' ▸ hy))
    (by simp [Com.amods]) (by simp [Com.allocs])

/-- `MainPre` survives replacing an array it does not mention. -/
theorem MainPre.setArr {σ t : ℕ} {u v : List ℕ} {s : State} (h : MainPre σ t u v s)
    {A : ArrName} (hA : A ∉ ["tab", "u", "v", "bu", "bl", "bv", "bt"]) (a : RArr) :
    MainPre σ t u v (s.setArr A a) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hA
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hA
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
      h.pre.hB, h.pre.hP, h.pre.hT3, h.pre.ht, h.pre.ht1, h.pre.hK, h.pre.szu, h.pre.szl,
      h.pre.szv, h.pre.szt, h.pre.sztab, h.hm, h.hn, h.hnbr, h.hnbc, h.hu, h.hv]
  exact h.tab

/-! ### The context of the packed main loop -/

/-- Facts fixed during the packed main loop. -/
structure PCtx (σ t : ℕ) (u v : List ℕ) (s : State) : Prop where
  base : MainPre σ t u v s
  cv : ∀ y < 3 ^ t, (s.arrs "cv").read y = conv3 (3 * σ) y
  vc : ∀ j < (v.length + t - 1) / t, (s.arrs "vc").read j = vPack σ t v j
  szhp : (s.arrs "hp").size = (v.length + t - 1) / t

theorem PCtx.frame {σ t : ℕ} {u v : List ℕ} {s s' : State} {c : Com}
    (h : PCtx σ t u v s) (hf : Frame c s s')
    (hm : ∀ x ∈ mainRegs, x ∉ c.mods) (ha : ∀ A ∈ ["tab", "u", "v", "cv", "vc"], A ∉ c.amods)
    (hal : ∀ A ∈ ["bu", "bl", "bv", "bt", "tab", "hp"], A ∉ c.allocs) : PCtx σ t u v s' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ha hal
  refine ⟨h.base.frame hf hm (by simp [ha]) (by simp [preArrs, hal]), ?_, ?_, ?_⟩
  · intro y hy; rw [hf.arrs _ ha.2.2.2.1]; exact h.cv y hy
  · intro j hj; rw [hf.arrs _ ha.2.2.2.2]; exact h.vc j hj
  · rw [hf.sizes _ hal.2.2.2.2.2, h.szhp]

theorem PCtx.setVar {σ t : ℕ} {u v : List ℕ} {s : State} (h : PCtx σ t u v s) {x : Var}
    (hx : x ∉ mainRegs) (val : ℕ) : PCtx σ t u v (s.setVar x val) :=
  ⟨h.base.setVar hx val, h.cv, h.vc, h.szhp⟩

theorem mem_packLoop_mods {acc pw k len : Var} {B digit : Exp} {x : Var} :
    x ∈ (packLoop acc pw k len B digit).mods ↔ x = acc ∨ x = pw ∨ x = k := by
  simp only [packLoop, forUp_mods, Com.mods, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false]
  tauto

/-! ### Word-size facts -/

theorem MainBounds.conv3_lt_W {σ t m n : ℕ} (hb : MainBounds W σ t m n) {y : ℕ}
    (hy : y < 3 ^ t) : conv3 (3 * σ) y < W := by
  have := WRAM.conv3_lt (B := 3 * σ) (by have := hb.pb.σ_pos; omega) t y hy
  have := hb.pb.P_le; have := hb.pb.K_lt; omega

theorem MainBounds.packB_lt {σ t m n : ℕ} (hb : MainBounds W σ t m n) {d : ℕ → ℕ} {len : ℕ}
    (hlen : len ≤ t) (hd : ∀ k < len, d k < 3 * σ) : packF (3 * σ) d len < (3 * σ) ^ t := by
  exact packF_le_pow (by have := hb.pb.σ_pos; omega) hd hlen

/-! ### The conversion table -/

/-- `cv[y] := y % 3 + B * cv[y / 3]` for `y < 3^t` (`cv[y / 3]` is already known). -/
def convInit : Com :=
  .alloc "cv" (.var "T3") 0 ;;
  forUp "y" "T3"
    (.store "cv" (.var "y") (Exp.var "y" % 3 + Exp.var "B" * Exp.load "cv" (Exp.var "y" / 3)))

/-- Cost of `convInit`. -/
def convCost (t : ℕ) : ℕ := 3 ^ t * 24 + 12

theorem runs_convInit {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    {s : State} (hpre : MainPre σ t u v s) :
    Runs W convInit s (fun s' => MainPre σ t u v s' ∧
      (∀ y < 3 ^ t, (s'.arrs "cv").read y = conv3 (3 * σ) y) ∧
      ∀ A, A ≠ "cv" → s'.arrs A = s.arrs A) (convCost t) := by
  have hp := hb.pb
  have hσ := hp.σ_pos
  have hK := hp.K_lt
  have h3 := hp.three_pow_le
  have hBl := hp.B_le
  have hPl := hp.P_le
  have hW4 := hp.W4
  have hT3 := hpre.pre.hT3
  have hB := hpre.pre.hB
  set N := 3 ^ t
  set s₁ := s.setArr "cv" (RArr.replicate N 0)
  have hc₁ : MainPre σ t u v s₁ := hpre.setArr (by decide) _
  refine runs_seq (T₁ := N + 3) (T₂ := N * (12 + 8) + 6) (Q₁ := (· = s₁))
    (runs_alloc (by simp [Exp.eval, hT3, s₁])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hT3, words_of_lt]; omega)) ?_ |>.mono
    (fun _ h => h) (by unfold convCost; omega)
  rintro _ rfl
  refine (runs_forUp (W := W) (i := "y") (hi := "T3") (c := 12) (by decide) (by decide)
    (by decide)
    (fun k s' => MainPre σ t u v s' ∧ (∀ A, A ≠ "cv" → s'.arrs A = s.arrs A) ∧
      (s'.arrs "cv").size = N ∧
      ∀ y < N, (s'.arrs "cv").read y = if y < k then conv3 (3 * σ) y else 0)
    (by simp [s₁, hT3]) (by omega) (by omega) ?_ ?_ ?_).mono ?_ le_rfl
  · rintro k s' val ⟨h1, h2, h3, h4⟩
    exact ⟨h1.setVar (by decide) val, by simpa using h2, by simpa using h3, by simpa using h4⟩
  · refine ⟨hc₁, fun A hA => by simp [s₁, hA], by simp [s₁], fun y hy => ?_⟩
    simp [s₁, RArr.read_replicate, hy]
  · rintro k hk s' ⟨h1, h2, h3, h4⟩ hkv -
    have hk3 : k / 3 < N := by omega
    have hread : (s'.arrs "cv").read (k / 3) = conv3 (3 * σ) (k / 3) := by
      rw [h4 _ hk3]
      split_ifs with hlt
      · rfl
      · obtain rfl : k = 0 := by omega
        simp
    have heq := conv3_eq (3 * σ) k
    have hcl := hb.conv3_lt_W (y := k) hk
    have hcl3 := hb.conv3_lt_W (y := k / 3) hk3
    have hB' : s'.vars "B" = 3 * σ := h1.pre.hB
    have hksz : k < (s'.arrs "cv").size := by rw [h3]; exact hk
    refine runs_store ⟨h1.setArr (by decide) _, fun A hA => by simp [hA, h2 A hA],
      by simp [h3], fun y hy => ?_⟩ ?_
    · simp only [State.setArr_arrs, ite_true, RArr.read_write, Exp.eval, hkv, hksz, and_true]
      by_cases hyk : y = k
      · subst hyk
        simp only [ite_true, show y < y + 1 by omega]
        simp [Exp.eval, BinOp.eval, hkv, hB', hread, heq]
      · rw [ite_eq_right hyk, h4 y hy]
        by_cases hlt : y < k
        · rw [ite_eq_left hlt, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    · have hBc : 3 * σ * conv3 (3 * σ) (k / 3) ≤ conv3 (3 * σ) k := by omega
      simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hkv, hB', hread, words_of_lt]
  · rintro s' ⟨⟨h1, h2, -, h4⟩, -, -⟩
    refine ⟨h1, fun y hy => ?_, h2⟩
    rw [h4 y hy, ite_eq_left hy]

/-! ### Column initialisation -/

/-- `C0 := j t; c := width; vc[j] := packed v block; hp[j] := packed all-2 boundary`. -/
def colInitBody : Com :=
  .assign "C0" (Exp.var "bj" * .var "t") ;;
  .assign "c" (Exp.min (.var "t") (Exp.var "n" - .var "C0")) ;;
  packLoop "a" "pw" "k" "c" (.var "B") (Exp.load "v" (Exp.var "C0" + Exp.var "k")) ;;
  .store "vc" (.var "bj") (.var "a") ;;
  packLoop "a" "pw" "k" "c" (.var "B") 2 ;;
  .store "hp" (.var "bj") (.var "a")

/-- Allocate `vc` and `hp` and fill them. -/
def colInit : Com :=
  .alloc "vc" (.var "nbc") 0 ;; .alloc "hp" (.var "nbc") 0 ;; forUp "bj" "nbc" colInitBody

/-- Invariant of the column initialisation after `j` block columns. -/
def ColInitInv (σ t : ℕ) (u v : List ℕ) (s₀ : State) (j : ℕ) (s : State) : Prop :=
  MainPre σ t u v s ∧ s.arrs "cv" = s₀.arrs "cv" ∧
    (s.arrs "vc").size = (v.length + t - 1) / t ∧ (s.arrs "hp").size = (v.length + t - 1) / t ∧
    ∀ j' < j, (s.arrs "vc").read j' = vPack σ t v j' ∧
      (s.arrs "hp").read j' = twos σ (cwid t v.length j')

theorem runs_colInitBody {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hv : ∀ a ∈ v, a < σ) {s₀ s : State} {j : ℕ} (hj : j < (v.length + t - 1) / t)
    (hI : ColInitInv σ t u v s₀ j s) (hjv : s.vars "bj" = j) :
    Runs W colInitBody s (ColInitInv σ t u v s₀ (j + 1)) (48 * t + 40) := by
  obtain ⟨hctx, hcv, hszv, hszh, hold⟩ := hI
  have hp := hb.pb
  have hσ := hp.σ_pos
  have ht := hp.t_pos
  have hK := hp.K_lt
  have hPl := hp.P_le
  have ht1 := hp.t1_le
  have hmn := hb.mn
  have hW4 := hp.W4
  have hC := ceil_lt ht hj
  have hnb := ceil_le (n := v.length) ht
  set C0 := j * t
  set c := cwid t v.length j with hcdef
  have hct : c ≤ t := min_le_left _ _
  have hcn : C0 + c ≤ v.length := by simp only [hcdef, cwid]; omega
  have hpc : (3 * σ) ^ c ≤ (3 * σ) ^ t := Nat.pow_le_pow_right (by omega) hct
  have hpos : 0 < 3 * σ := by omega
  -- C0 and c
  refine runs_seq (T₁ := 4) (T₂ := 6 + ((c * (2 * 4 + 16) + 10) + (3 + ((c * (2 * 4 + 16) + 10)
      + 3)))) (Q₁ := fun s₁ => s₁ = s.setVar "C0" C0)
    (runs_assign (by simp [Exp.eval, BinOp.eval, hjv, hctx.pre.ht, C0])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hjv, hctx.pre.ht, words_of_lt])) ?_ |>.mono
    (fun _ h => h) (by nlinarith)
  rintro _ rfl
  refine runs_seq (T₁ := 6) (Q₁ := fun s₂ => s₂ = (s.setVar "C0" C0).setVar "c" c)
    (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.pre.ht, hctx.hn, c, cwid, C0])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hctx.pre.ht, hctx.hn,
        words_of_lt])) ?_
  rintro _ rfl
  set s₂ := (s.setVar "C0" C0).setVar "c" c
  have hc₂ : MainPre σ t u v s₂ := (hctx.setVar (by decide) _).setVar (by decide) _
  -- pack the characters
  refine runs_seq (T₁ := c * (2 * 4 + 16) + 10)
    (Q₁ := fun s₃ => s₃.vars "a" = vPack σ t v j ∧ SameExcept s₂ s₃ ["a", "pw", "k"])
    ((runs_packLoop (d := fun k => v.getD (C0 + k) 0) (cd := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by simp [s₂]) (by omega) hpos
      (by omega) (fun k hk => by have := getD_lt_of_mem_lt hv (i := C0 + k) (by omega); omega)
      (by omega)
      (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hc₂.pre.hB], by simp [Exp.cost]⟩)
      (fun s' hs' hk => by
        have hC0' : s'.vars "C0" = C0 := by rw [hs'.2 "C0" (by decide)]; simp [s₂]
        refine ⟨by simp [Exp.eval, BinOp.eval, hs'.1, hc₂.hv, hC0', s₂], ?_⟩
        simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hC0', words_of_lt])).mono
      (fun s' h => ⟨by rw [h.1]; rfl, h.2⟩) le_rfl) ?_
  rintro s₃ ⟨ha₃, hs₃⟩
  have hc₃ : MainPre σ t u v s₃ := by
    refine hc₂.frame (c := packLoop "a" "pw" "k" "c" (.var "B") 2) ⟨fun x hx => ?_,
      fun A _ => by rw [hs₃.1], fun A _ => by rw [hs₃.1]⟩ (by decide) (by decide) (by decide)
    exact hs₃.2 x (by simpa [mem_packLoop_mods] using hx)
  have hbj₃ : s₃.vars "bj" = j := by rw [hs₃.2 "bj" (by decide)]; simp [s₂, hjv]
  have hvP := hb.packB_lt (d := fun k => v.getD (C0 + k) 0) hct
    (fun k hk => by have := getD_lt_of_mem_lt hv (i := C0 + k) (by omega); omega)
  have hjsz : j < (s₃.arrs "vc").size := by rw [hs₃.1]; simp [s₂, hszv, hj]
  have hvW : vPack σ t v j < W := by
    have : vPack σ t v j < (3 * σ) ^ t := hb.packB_lt hct
      (fun k hk => by have := getD_lt_of_mem_lt hv (i := j * t + k) (by omega); omega)
    omega
  -- store vc[j]
  refine runs_seq (T₁ := 3) (Q₁ := fun s₄ => s₄ = s₃.setArr "vc"
      ((s₃.arrs "vc").write j (vPack σ t v j)))
    (runs_store (by simp [Exp.eval, hbj₃, ha₃])
      (by simp [Exp.cost, Exp.eval, hbj₃, ha₃, words_of_lt hvW,
        words_of_lt (show j < W by omega)])) ?_
  rintro _ rfl
  set s₄ := s₃.setArr "vc" ((s₃.arrs "vc").write j (vPack σ t v j))
  have hc₄ : MainPre σ t u v s₄ := hc₃.setArr (by decide) _
  have hc₄' : s₄.vars "c" = c := by
    simp only [s₄, State.setArr_vars]; rw [hs₃.2 "c" (by decide)]; simp [s₂]
  -- pack the all-2 boundary
  have h2P := hb.packB_lt (d := fun _ => 2) hct (fun k hk => by omega)
  refine runs_seq (T₁ := c * (2 * 4 + 16) + 10)
    (Q₁ := fun s₅ => s₅.vars "a" = twos σ c ∧ SameExcept s₄ s₅ ["a", "pw", "k"])
    ((runs_packLoop (d := fun _ => 2) (cd := 4) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hc₄' (by omega) hpos
      (by omega) (fun k hk => by omega) (by omega)
      (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hc₄.pre.hB], by simp [Exp.cost]⟩)
      (fun s' hs' hk => ⟨by simp [Exp.eval],
        by simp (disch := omega) [Exp.cost, words_of_lt]⟩)).mono
      (fun s' h => ⟨h.1, h.2⟩) le_rfl) ?_
  rintro s₅ ⟨ha₅, hs₅⟩
  have hbj₅ : s₅.vars "bj" = j := by
    rw [hs₅.2 "bj" (by decide)]; simp only [s₄, State.setArr_vars]; exact hbj₃
  have hjsz' : j < (s₅.arrs "hp").size := by
    rw [hs₅.1]; simp only [s₄, State.setArr_arrs]; rw [hs₃.1]; simp [s₂, hszh, hj]
  -- store hp[j]
  refine runs_store ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
  · refine (hc₄.frame (c := packLoop "a" "pw" "k" "c" (.var "B") 2) ⟨fun x hx => ?_,
      fun A _ => by rw [hs₅.1], fun A _ => by rw [hs₅.1]⟩ (by decide) (by decide)
      (by decide)).setArr (by decide) _
    exact hs₅.2 x (by simpa [mem_packLoop_mods] using hx)
  · simp only [State.setArr_arrs]; rw [hs₅.1]; simp only [s₄, State.setArr_arrs]
    rw [hs₃.1]; simp [s₂, hcv]
  · simp only [State.setArr_arrs]; rw [hs₅.1]; simp [s₄, hs₃.1, s₂, hszv]
  · simp [hs₅.1, s₄, hs₃.1, s₂, hszh]
  · intro j' hj'
    simp only [State.setArr_arrs, ite_true, Exp.eval, hbj₅, ha₅, RArr.read_write, hjsz',
      and_true]
    rw [hs₅.1]
    simp only [s₄, State.setArr_arrs, ite_true, ite_false, show ("vc" : String) ≠ "hp" by decide,
      RArr.read_write]
    rw [hs₃.1]
    simp only [s₂, State.setVar_arrs]
    have hjsz₀ : j < (s.arrs "vc").size := by rw [hszv]; exact hj
    simp only [hjsz₀, and_true]
    by_cases e : j' = j
    · subst e; simp [twos, cwid, c]
    · rw [ite_eq_right e, ite_eq_right e]; exact hold j' (by omega)
  · simp (disch := omega) [Exp.cost, Exp.eval, hbj₅, ha₅, twos, words_of_lt]

/-- Cost of `colInit`. -/
def colInitCost (t n : ℕ) : ℕ := (n + t - 1) / t * (48 * t + 48) + 2 * n + 12

theorem runs_colInit {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hv : ∀ a ∈ v, a < σ) {s : State} (hpre : MainPre σ t u v s) :
    Runs W colInit s (fun s' => MainPre σ t u v s' ∧ s'.arrs "cv" = s.arrs "cv" ∧
      (s'.arrs "hp").size = (v.length + t - 1) / t ∧
      ∀ j < (v.length + t - 1) / t, (s'.arrs "vc").read j = vPack σ t v j ∧
        (s'.arrs "hp").read j = twos σ (cwid t v.length j)) (colInitCost t v.length) := by
  have hp := hb.pb
  have ht := hp.t_pos
  have hmn := hb.mn
  have hnb := ceil_le (n := v.length) ht
  set N := (v.length + t - 1) / t with hN
  have hnbc : s.vars "nbc" = N := hpre.hnbc
  set s₁ := s.setArr "vc" (RArr.replicate N 0)
  set s₂ := s₁.setArr "hp" (RArr.replicate N 0)
  have hc₂ : MainPre σ t u v s₂ := (hpre.setArr (by decide) _).setArr (by decide) _
  refine runs_seq (T₁ := N + 3) (T₂ := (N + 3) + (N * (48 * t + 40 + 8) + 6))
    (Q₁ := (· = s₁))
    (runs_alloc (by simp [Exp.eval, hnbc, s₁])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hnbc, words_of_lt]; omega)) ?_ |>.mono
    (fun _ h => h)
    (by unfold colInitCost; rw [← hN, show 48 * t + 40 + 8 = 48 * t + 48 by ring]; omega)
  rintro _ rfl
  refine runs_seq (T₁ := N + 3) (Q₁ := (· = s₂))
    (runs_alloc (by simp [Exp.eval, hnbc, s₂, s₁])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hnbc, s₁, words_of_lt]; omega)) ?_
  rintro _ rfl
  refine (runs_forUp (W := W) (i := "bj") (hi := "nbc") (body := colInitBody)
    (c := 48 * t + 40) (by decide) (by decide) (by decide) (ColInitInv σ t u v s₂)
    hc₂.hnbc (by omega) (by omega) ?_ ?_ ?_).mono ?_ le_rfl
  · rintro k s' val ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.setVar (by decide) val, by simpa using h2, by simpa using h3, by simpa using h4,
      by simpa using h5⟩
  · exact ⟨hc₂, rfl, by simp [s₂, s₁, N], by simp [s₂, N], fun j hj => absurd hj (by omega)⟩
  · rintro k hk s' hI hkv -
    exact runs_colInitBody hb hv hk hI hkv
  · rintro s' ⟨⟨h1, h2, -, h4, h5⟩, -, -⟩
    exact ⟨h1, by rw [h2]; simp [s₂, s₁], h4, h5⟩

end MasekPaterson.WRAM
