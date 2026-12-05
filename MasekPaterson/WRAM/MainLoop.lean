/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Preprocess

/-!
# The Main Masek–Paterson Loop

The strings are stored as code arrays `u` (length `m`) and `v` (length `n`). The array `hor`
holds the horizontal difference codes of the current block-row boundary and `ver` the vertical
codes of the current block-column boundary inside a block row. For every block, the main loop

1. packs the block input (characters and boundary codes) into a key,
2. reads `tab[key]`, and
3. unpacks the bottom codes into `hor` and the right codes into `ver`,

so each block costs `O(t)` instead of `O(t²)`. Finally the distance is `m + Σ hor[j] - n`.

* `entry_block`: the pure fact that a table lookup yields the global difference codes.
* `runs_blockStepProg`, `runs_rowProg`, `runs_mainLoop`: correctness and cost of the loops.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-! ### Pure lemma: table lookups give global difference codes -/

theorem gvcode_zero_col (u v : List ℕ) {i : ℕ} (hi : i < u.length) : gvcode u v i 0 = 2 := by
  unfold gvcode globalD
  simp only [List.take_zero, editDist_nil_right, List.length_take]
  omega

theorem ghcode_zero_row (u v : List ℕ) {j : ℕ} (hj : j < v.length) : ghcode u v 0 j = 2 := by
  unfold ghcode globalD
  simp only [List.take_zero, editDist_nil_left, List.length_take]
  omega

/-- Block input read from the global state. -/
structure BlockAt (σ : ℕ) (u v : List ℕ) (R0 C0 r c : ℕ) : Prop where
  hr : R0 + r ≤ u.length
  hc : C0 + c ≤ v.length
  u_lt : ∀ a ∈ u, a < σ
  v_lt : ∀ a ∈ v, a < σ

theorem getD_lt_of_mem_lt {l : List ℕ} {σ i : ℕ} (h : ∀ a ∈ l, a < σ) (hi : i < l.length) :
    l.getD i 0 < σ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h _ (List.getElem_mem hi)

/-- **Lookup lemma.** The key of a block (read from the global strings and the global boundary
codes) is a valid table index, and the table entry decodes to the global bottom and right
codes of the block. -/
theorem entry_block {σ t : ℕ} {u v : List ℕ} {R0 C0 r c : ℕ} (hσ : 0 < σ) (hrt : r ≤ t)
    (hct : c ≤ t) (hb : BlockAt σ u v R0 C0 r c) :
    let U := fun k => u.getD (R0 + k) 0
    let L := fun k => gvcode u v (R0 + k) C0
    let V := fun k => v.getD (C0 + k) 0
    let T := fun k => ghcode u v R0 (C0 + k)
    let key := keyOf σ t r c U L V T
    key < tableSize σ t ∧ entryOf σ t key < 3 ^ (2 * t) ∧
      (∀ k < c, digitF 3 (entryOf σ t key % 3 ^ t) k = ghcode u v (R0 + r) (C0 + k)) ∧
      (∀ k < r, digitF 3 (entryOf σ t key / 3 ^ t) k = gvcode u v (R0 + k) (C0 + c)) := by
  intro U L V T key
  have hval : ValidBlock σ t r c U L V T :=
    ⟨hσ, hrt, hct, fun k hk => getD_lt_of_mem_lt hb.u_lt (by have := hb.hr; omega),
      fun k hk => by have := (gvcode_cast u v (i := R0 + k) (j := C0)
        (by have := hb.hr; omega) (by have := hb.hc; omega)).2; simp only [L]; omega,
      fun k hk => getD_lt_of_mem_lt hb.v_lt (by have := hb.hc; omega),
      fun k hk => by have := (ghcode_cast u v (i := R0) (j := C0 + k)
        (by have := hb.hr; omega) (by have := hb.hc; omega)).2; simp only [T]; omega⟩
  obtain ⟨-, -, hR, hC, hUL, hVT⟩ := decode_keyOf hval
  set U' := decU σ t key
  set L' := decL σ t key
  set V' := decV σ t key
  set T' := decT σ t key
  have hL2 : ∀ k < r, L' k ≤ 2 := fun k _ => by
    show decL σ t key k ≤ 2; have := decL_lt σ t key k; omega
  have hT2 : ∀ k < c, T' k ≤ 2 := fun k _ => by
    show decT σ t key k ≤ 2; have := decT_lt σ t key k; omega
  obtain ⟨hbot, hright⟩ := block_eq_global u v hb.hr hb.hc (U := U') (L := L') (V := V')
    (T := T') (fun k hk => (hUL k hk).1) (fun k hk => (hVT k hk).1)
    (fun k hk => (hUL k hk).2) (fun k hk => (hVT k hk).2)
  have hentry : entryOf σ t key =
      outCodeF t r c (fun k => hcode U' V' L' T' r k) (fun k => vcode U' V' L' T' k c) := by
    unfold entryOf; rw [hR, hC]
  have hb3 : ∀ k < c, hcode U' V' L' T' r k < 3 := fun k hk => by
    have := (hcode_cast U' V' L' T' hL2 hT2 le_rfl hk).2; omega
  have hr3 : ∀ k < r, vcode U' V' L' T' k c < 3 := fun k hk => by
    have := (vcode_cast U' V' L' T' hL2 hT2 hk le_rfl).2; omega
  obtain ⟨hd1, hd2⟩ := decode_outCodeF (t := t) hct hb3 hr3
  refine ⟨keyOf_lt hval, by rw [hentry]; exact outCodeF_lt hrt hct hb3 hr3, ?_, ?_⟩
  · intro k hk; rw [hentry, hd1 k hk, hbot k hk]
  · intro k hk; rw [hentry, hd2 k hk, hright k hk]

/-! ### Context of the main loop -/

/-- Registers fixed during the main loop. -/
def mainRegs : List Var := ["B", "P", "T3", "t", "t1", "K", "m", "n", "nbr", "nbc"]

/-- Context of the main loop. -/
structure MainCtx (σ t : ℕ) (u v : List ℕ) (s : State) : Prop where
  pre : PreCtx σ t s
  tab : ∀ y < tableSize σ t, (s.arrs "tab").read y = entryOf σ t y
  hm : s.vars "m" = u.length
  hn : s.vars "n" = v.length
  hnbr : s.vars "nbr" = (u.length + t - 1) / t
  hnbc : s.vars "nbc" = (v.length + t - 1) / t
  hu : s.arrs "u" = RArr.ofList u
  hv : s.arrs "v" = RArr.ofList v
  szhor : (s.arrs "hor").size = v.length
  szver : (s.arrs "ver").size = t

theorem MainCtx.frame {σ t : ℕ} {u v : List ℕ} {s s' : State} {c : Com}
    (h : MainCtx σ t u v s) (hf : Frame c s s')
    (hm : ∀ x ∈ mainRegs, x ∉ c.mods) (ha : ∀ A ∈ ["tab", "u", "v"], A ∉ c.amods)
    (hal : ∀ A ∈ ["bu", "bl", "bv", "bt", "tab", "hor", "ver"], A ∉ c.allocs) :
    MainCtx σ t u v s' := by
  simp only [mainRegs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hm ha hal
  refine ⟨h.pre.frame hf (by simp [preRegs, hm]) (by simp [preArrs, hal]), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro y hy; rw [hf.arrs _ ha.1]; exact h.tab y hy
  · rw [hf.vars _ hm.2.2.2.2.2.2.1, h.hm]
  · rw [hf.vars _ hm.2.2.2.2.2.2.2.1, h.hn]
  · rw [hf.vars _ hm.2.2.2.2.2.2.2.2.1, h.hnbr]
  · rw [hf.vars _ hm.2.2.2.2.2.2.2.2.2, h.hnbc]
  · rw [hf.arrs _ ha.2.1, h.hu]
  · rw [hf.arrs _ ha.2.2, h.hv]
  · rw [hf.sizes _ hal.2.2.2.2.2.1, h.szhor]
  · rw [hf.sizes _ hal.2.2.2.2.2.2, h.szver]

theorem MainCtx.setVar {σ t : ℕ} {u v : List ℕ} {s : State} (h : MainCtx σ t u v s) {x : Var}
    (hx : x ∉ mainRegs) (val : ℕ) : MainCtx σ t u v (s.setVar x val) :=
  h.frame (c := .assign x 0)
    ⟨fun y hy => by simp only [Com.mods, List.mem_singleton] at hy; simp [hy],
      fun _ _ => rfl, fun _ _ => rfl⟩
    (fun y hy hy' => by
      simp only [Com.mods, List.mem_singleton] at hy'; exact hx (hy' ▸ hy))
    (by simp [Com.amods]) (by simp [Com.allocs])

/-! ### Unpacking digits into an array at an offset -/

theorem runs_unpackInto {A : ArrName} {len : Var} {idx : Exp} {o n Y ci : ℕ} {s : State}
    (hl1 : len ≠ "y") (hl2 : len ≠ "k") (hlen : s.vars len = n) (hnW : n < W) (hW : 4 ≤ W)
    (hY : s.vars "y" = Y) (hYW : Y < W) (hsz : o + n ≤ (s.arrs A).size) (hoW : o + n < W)
    (hidx : ∀ s', s'.vars "k" < n → (∀ x, x ≠ "y" → x ≠ "k" → s'.vars x = s.vars x) →
      idx.eval s' = o + s'.vars "k" ∧ idx.cost W s' ≤ ci) :
    Runs W (unpackLoop "y" "k" len 3 (.store A idx (Exp.var "y" % 3))) s
      (fun s' => (s'.arrs A).size = (s.arrs A).size ∧
        (∀ i, (s'.arrs A).read i =
          if o ≤ i ∧ i < o + n then digitF 3 Y (i - o) else (s.arrs A).read i) ∧
        ∀ B, B ≠ A → s'.arrs B = s.arrs B) (n * (ci + 16) + 6) := by
  let J : ℕ → State → Prop := fun j s' =>
    (∀ x, x ≠ "y" → x ≠ "k" → s'.vars x = s.vars x) ∧ (s'.arrs A).size = (s.arrs A).size ∧
    (∀ i, (s'.arrs A).read i =
      if o ≤ i ∧ i < o + j then digitF 3 Y (i - o) else (s.arrs A).read i) ∧
    ∀ B, B ≠ A → s'.arrs B = s.arrs B
  have h := runs_unpackLoop (W := W) (y := "y") (k := "k") (len := len) (B := 3)
    (wr := .store A idx (Exp.var "y" % 3)) (by decide) (Ne.symm hl2) (by simp [Com.mods])
    (by simp [Com.mods]) (by simp [Com.mods]) (Ne.symm hl1) (Bv := 3) (cB := 1) (cw := ci + 4)
    J hlen hnW (by omega) (by omega) hY hYW ?_ ⟨fun _ _ _ => rfl, rfl,
      fun i => by simp only [Nat.add_zero]; split_ifs with hi <;> [omega; rfl],
      fun _ _ => rfl⟩ ?_ ?_
  · exact h.mono (fun s' hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩) (by ring_nf; omega)
  · rintro j s' x val hx ⟨h1, h2, h3, h4⟩
    refine ⟨fun z hz1 hz2 => ?_, h2, h3, h4⟩
    have : z ≠ x := by rcases hx with rfl | rfl <;> assumption
    simp [this, h1 z hz1 hz2]
  · intro j s' _
    exact ⟨rfl, by simp [Exp.cost, words_of_lt (show 3 < W by omega)]⟩
  · rintro j hj s' ⟨h1, h2, h3, h4⟩ hk hy
    obtain ⟨hie, hic⟩ := hidx s' (by omega) h1
    rw [hk] at hie
    have hjsz : o + j < (s'.arrs A).size := by rw [h2]; omega
    refine runs_store ⟨fun z hz1 hz2 => by simp [h1 z hz1 hz2], by simp [h2], ?_, ?_⟩ ?_
    · intro i
      rw [State.setArr_arrs, ite_eq_left rfl, RArr.read_write, hie]
      simp only [hjsz, and_true]
      by_cases hi : i = o + j
      · rw [ite_eq_left hi, ite_eq_left ⟨by omega, by omega⟩, hi]
        simp [digitF, Exp.eval, BinOp.eval, hy]
      · rw [ite_eq_right hi, h3 i]
        by_cases hi' : o ≤ i ∧ i < o + j
        · rw [ite_eq_left hi', ite_eq_left ⟨hi'.1, by omega⟩]
        · rw [ite_eq_right hi', ite_eq_right (by omega)]
    · intro B hB
      simp [hB, h4 B hB]
    · have hyv : Y / 3 ^ j ≤ Y := Nat.div_le_self _ _
      simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hie, hy, words_of_lt]
      omega

/-! ### One block -/

/-- Word-size assumptions for the main loop. -/
structure MainBounds (W σ t m n : ℕ) : Prop where
  pb : ParamBounds W σ t
  mn : 3 * (m + n) + 4 < W

/-- Column digit `3 * v[C0+k] + hor[C0+k]` of the key. -/
def digitV : Exp :=
  3 * Exp.load "v" (Exp.var "C0" + Exp.var "k") + Exp.load "hor" (Exp.var "C0" + Exp.var "k")

/-- Row digit `3 * u[R0+k] + ver[k]` of the key. -/
def digitU : Exp :=
  3 * Exp.load "u" (Exp.var "R0" + Exp.var "k") + Exp.load "ver" (Exp.var "k")

/-- The key `a1 + P * (a2 + P * (c + t1 * r))`. -/
def keyExp : Exp :=
  Exp.var "a1" + Exp.var "P" * (Exp.var "a2" + Exp.var "P" * (Exp.var "c" + Exp.var "t1" * Exp.var "r"))

/-- Pack the block input into a key and look it up: `z := tab[key]`. -/
def blockLookup : Com :=
  packLoop "a1" "pw" "k" "c" (.var "B") digitV ;;
  packLoop "a2" "pw" "k" "r" (.var "B") digitU ;;
  .assign "key" keyExp ;;
  .assign "z" (.load "tab" (.var "key"))

/-- Unpack the table entry into the boundary arrays. -/
def blockWrite : Com :=
  .assign "y" (Exp.var "z" % .var "T3") ;;
  unpackLoop "y" "k" "c" 3 (.store "hor" (Exp.var "C0" + Exp.var "k") (Exp.var "y" % 3)) ;;
  .assign "y" (Exp.var "z" / .var "T3") ;;
  unpackLoop "y" "k" "r" 3 (.store "ver" (Exp.var "k") (Exp.var "y" % 3))

/-- Process one block in `O(r + c)` time. -/
def blockStep : Com := blockLookup ;; blockWrite

theorem runs_blockLookup {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {s : State} {R0 r C0 c : ℕ}
    (hctx : MainCtx σ t u v s) (hR0 : s.vars "R0" = R0) (hr : s.vars "r" = r)
    (hC0 : s.vars "C0" = C0) (hc : s.vars "c" = c) (hrm : R0 + r ≤ u.length)
    (hcn : C0 + c ≤ v.length) (hrt : r ≤ t) (hct : c ≤ t)
    (hhor : ∀ k < c, (s.arrs "hor").read (C0 + k) = ghcode u v R0 (C0 + k))
    (hver : ∀ k < r, (s.arrs "ver").read k = gvcode u v (R0 + k) C0) :
    Runs W blockLookup s (fun s' => s'.vars "z" = entryOf σ t (keyOf σ t r c
      (fun k => u.getD (R0 + k) 0) (fun k => gvcode u v (R0 + k) C0)
      (fun k => v.getD (C0 + k) 0) (fun k => ghcode u v R0 (C0 + k))))
      (40 * (r + c) + 40) := by
  have hp := hb.pb
  have hσ := hp.σ_pos
  have hK := hp.K_lt
  have hP := hp.P_le
  have hB := hp.B_le
  have ht1 := hp.t1_le
  have hmn := hb.mn
  have hvd : ∀ k < c, v.getD (C0 + k) 0 < σ := fun k hk => getD_lt_of_mem_lt hv (by omega)
  have hud : ∀ k < r, u.getD (R0 + k) 0 < σ := fun k hk => getD_lt_of_mem_lt hu (by omega)
  have hTd : ∀ k < c, ghcode u v R0 (C0 + k) ≤ 2 := fun k hk =>
    (ghcode_cast u v (by omega) (by omega)).2
  have hLd : ∀ k < r, gvcode u v (R0 + k) C0 ≤ 2 := fun k hk =>
    (gvcode_cast u v (by omega) (by omega)).2
  obtain ⟨hkK, -, -, -⟩ := entry_block (σ := σ) (t := t) hσ hrt hct ⟨hrm, hcn, hu, hv⟩
  set Uf : ℕ → ℕ := fun k => u.getD (R0 + k) 0
  set Lf : ℕ → ℕ := fun k => gvcode u v (R0 + k) C0
  set Vf : ℕ → ℕ := fun k => v.getD (C0 + k) 0
  set Tf : ℕ → ℕ := fun k => ghcode u v R0 (C0 + k)
  have hpc : (3 * σ) ^ c ≤ (3 * σ) ^ t := Nat.pow_le_pow_right (by omega) hct
  have hpr : (3 * σ) ^ r ≤ (3 * σ) ^ t := Nat.pow_le_pow_right (by omega) hrt
  -- phase 1: pack the columns
  refine runs_seq (T₁ := c * (2 * 12 + 16) + 10) (T₂ := r * (2 * 12 + 16) + 10 + (14 + 3))
    (Q₁ := fun s₁ => s₁.vars "a1" = sideF σ Vf Tf c ∧ SameExcept s s₁ ["a1", "pw", "k"])
    (runs_packLoop (d := fun k => 3 * Vf k + Tf k) (cd := 12) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hc (by omega) (by omega) (by omega)
      (fun j hj => by have := hvd j hj; have := hTd j hj; simp only [Vf, Tf]; omega) (by omega)
      (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hctx.pre.hB],
        by simp [Exp.cost]⟩)
      (fun s' hs' hk => by
        have hC0' : s'.vars "C0" = C0 := by rw [hs'.2 "C0" (by decide), hC0]
        have := hvd _ hk; have := hTd _ hk
        have hvl : C0 + s'.vars "k" < v.length := by omega
        have : v[C0 + s'.vars "k"] < σ := hv _ (List.getElem_mem hvl)
        refine ⟨by simp [digitV, Exp.eval, BinOp.eval, hs'.1, hctx.hv, hC0', hhor _ hk, Vf, Tf],
          ?_⟩
        simp (disch := omega) [digitV, Exp.cost, Exp.eval, BinOp.eval, hs'.1, hctx.hv, hC0',
          hhor _ hk, words_of_lt])) ?_ |>.mono (fun _ h => h) (by ring_nf; omega)
  rintro s₁ ⟨ha1, hs₁⟩
  -- phase 2: pack the rows
  refine runs_seq (T₁ := r * (2 * 12 + 16) + 10) (T₂ := 14 + 3)
    (Q₁ := fun s₂ => s₂.vars "a2" = sideF σ Uf Lf r ∧ SameExcept s₁ s₂ ["a2", "pw", "k"])
    (runs_packLoop (d := fun k => 3 * Uf k + Lf k) (cd := 12) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hs₁.2 "r" (by decide), hr]) (by omega) (by omega) (by omega)
      (fun j hj => by have := hud j hj; have := hLd j hj; simp only [Uf, Lf]; omega) (by omega)
      (fun s' hs' => ⟨by simp [Exp.eval, hs'.2 "B" (by decide), hs₁.2 "B" (by decide),
        hctx.pre.hB], by simp [Exp.cost]⟩)
      (fun s' hs' hk => by
        have hR0' : s'.vars "R0" = R0 := by
          rw [hs'.2 "R0" (by decide), hs₁.2 "R0" (by decide), hR0]
        have := hud _ hk; have := hLd _ hk
        have hul : R0 + s'.vars "k" < u.length := by omega
        have : u[R0 + s'.vars "k"] < σ := hu _ (List.getElem_mem hul)
        refine ⟨by simp [digitU, Exp.eval, BinOp.eval, hs'.1, hs₁.1, hctx.hu, hR0', hver _ hk,
          Uf, Lf], ?_⟩
        simp (disch := omega) [digitU, Exp.cost, Exp.eval, BinOp.eval, hs'.1, hs₁.1, hctx.hu,
          hR0', hver _ hk, words_of_lt])) ?_
  rintro s₂ ⟨ha2, hs₂⟩
  have hreg : ∀ x, x ∉ ["a1", "a2", "pw", "k"] → s₂.vars x = s.vars x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    rw [hs₂.2 x (by simp [hx.2.1, hx.2.2.1, hx.2.2.2]),
      hs₁.2 x (by simp [hx.1, hx.2.2.1, hx.2.2.2])]
  have harr : s₂.arrs = s.arrs := by rw [hs₂.1, hs₁.1]
  have ha1' : s₂.vars "a1" = sideF σ Vf Tf c := by rw [hs₂.2 "a1" (by decide), ha1]
  have hP' : s₂.vars "P" = (3 * σ) ^ t := by rw [hreg "P" (by decide), hctx.pre.hP]
  have hc' : s₂.vars "c" = c := by rw [hreg "c" (by decide), hc]
  have hr' : s₂.vars "r" = r := by rw [hreg "r" (by decide), hr]
  have ht1' : s₂.vars "t1" = t + 1 := by rw [hreg "t1" (by decide), hctx.pre.ht1]
  -- phase 3: the key
  set K := keyOf σ t r c Uf Lf Vf Tf with hKdef
  have hPpos : 0 < (3 * σ) ^ t := pow_pos (by omega) t
  have e1 : c + (t + 1) * r ≤ (3 * σ) ^ t * (c + (t + 1) * r) := Nat.le_mul_of_pos_left _ hPpos
  have e2 : sideF σ Uf Lf r + (3 * σ) ^ t * (c + (t + 1) * r) ≤
      (3 * σ) ^ t * (sideF σ Uf Lf r + (3 * σ) ^ t * (c + (t + 1) * r)) :=
    Nat.le_mul_of_pos_left _ hPpos
  have e3 : K = sideF σ Vf Tf c +
      (3 * σ) ^ t * (sideF σ Uf Lf r + (3 * σ) ^ t * (c + (t + 1) * r)) := rfl
  refine runs_seq (T₁ := 14) (T₂ := 3) (Q₁ := fun s₃ => s₃ = s₂.setVar "key" K)
    (runs_assign (by simp [keyExp, Exp.eval, BinOp.eval, ha1', ha2, hP', hc', hr', ht1', e3])
      (by simp (disch := omega) [keyExp, Exp.cost, Exp.eval, BinOp.eval, ha1', ha2, hP', hc',
        hr', ht1', words_of_lt])) ?_
  rintro _ rfl
  -- phase 4: the lookup
  exact runs_assign (by simp [Exp.eval, harr, hctx.tab K hkK])
    (by simp (disch := omega) [Exp.cost, Exp.eval, words_of_lt])

theorem runs_blockWrite {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    {s : State} {r C0 c E : ℕ} (hctx : MainCtx σ t u v s) (hr : s.vars "r" = r)
    (hC0 : s.vars "C0" = C0) (hc : s.vars "c" = c) (hz : s.vars "z" = E)
    (hcn : C0 + c ≤ v.length) (hrt : r ≤ t) (hct : c ≤ t) (hE : E < 3 ^ (2 * t))
    {bot right : ℕ → ℕ}
    (hbot : ∀ k < c, digitF 3 (E % 3 ^ t) k = bot k)
    (hright : ∀ k < r, digitF 3 (E / 3 ^ t) k = right k) :
    Runs W blockWrite s (fun s' => MainCtx σ t u v s' ∧
      (∀ i, (s'.arrs "hor").read i =
        if C0 ≤ i ∧ i < C0 + c then bot (i - C0) else (s.arrs "hor").read i) ∧
      (∀ k < r, (s'.arrs "ver").read k = right k)) (20 * (r + c) + 20) := by
  have hp := hb.pb
  have hK := hp.K_lt
  have h32 := hp.three_pow_two_le
  have hmn := hb.mn
  have hW4 := hp.W4
  have ht1 := hp.t1_le
  have hEW : E < W := by omega
  have hm1 : E % 3 ^ t ≤ E := Nat.mod_le _ _
  have hd1 : E / 3 ^ t ≤ E := Nat.div_le_self _ _
  have hT3 := hctx.pre.hT3
  -- y := z % T3
  refine runs_seq (T₁ := 4) (T₂ := (c * (3 + 16) + 6) + (4 + (r * (1 + 16) + 6)))
    (Q₁ := fun s₁ => s₁ = s.setVar "y" (E % 3 ^ t))
    (runs_assign (by simp [Exp.eval, BinOp.eval, hz, hT3])
      (by have := hp.three_pow_le
          simp (disch := omega) [Exp.cost, Exp.eval, hz, hT3, words_of_lt]))
    ?_ |>.mono (fun _ h => h) (by ring_nf; omega)
  rintro _ rfl
  have hc₁ : MainCtx σ t u v (s.setVar "y" (E % 3 ^ t)) := hctx.setVar (by decide) _
  -- unpack the bottom codes into `hor`
  refine runs_seq ((runs_unpackInto (A := "hor") (len := "c")
    (idx := Exp.var "C0" + Exp.var "k") (o := C0) (n := c) (Y := E % 3 ^ t) (ci := 3)
    (by decide) (by decide) (by simp [hc]) (by omega) hW4 (by simp) (by omega)
    (by simp [hctx.szhor, hcn]) (by omega)
    (fun s' hk hs' => by
      have hC0' : s'.vars "C0" = C0 := by rw [hs' "C0" (by decide) (by decide)]; simp [hC0]
      refine ⟨by simp [Exp.eval, BinOp.eval, hC0'], ?_⟩
      simp (disch := omega) [Exp.cost, Exp.eval, hC0', words_of_lt])).frame) ?_
  rintro s₂ ⟨⟨-, hhor₂, hoth₂⟩, hf₂⟩
  have hc₂ : MainCtx σ t u v s₂ := hc₁.frame hf₂ (by decide) (by decide) (by decide)
  have hz₂ : s₂.vars "z" = E := by rw [hf₂.vars "z" (by decide)]; simp [hz]
  have hr₂ : s₂.vars "r" = r := by rw [hf₂.vars "r" (by decide)]; simp [hr]
  -- y := z / T3
  refine runs_seq (T₁ := 4) (Q₁ := fun s₃ => s₃ = s₂.setVar "y" (E / 3 ^ t))
    (runs_assign (by simp [Exp.eval, BinOp.eval, hz₂, hc₂.pre.hT3])
      (by have := hp.three_pow_le
          simp (disch := omega) [Exp.cost, Exp.eval, hz₂, hc₂.pre.hT3,
            words_of_lt])) ?_
  rintro _ rfl
  have hc₃ : MainCtx σ t u v (s₂.setVar "y" (E / 3 ^ t)) := hc₂.setVar (by decide) _
  -- unpack the right codes into `ver`
  refine ((runs_unpackInto (A := "ver") (len := "r") (idx := Exp.var "k") (o := 0) (n := r)
    (Y := E / 3 ^ t) (ci := 1) (by decide) (by decide) (by simp [hr₂]) (by omega) hW4
    (by simp) (by omega) (by simp [hc₂.szver, hrt]) (by omega)
    (fun s' hk hs' => ⟨by simp [Exp.eval], by simp [Exp.cost]⟩)).frame).mono ?_ le_rfl
  rintro s₄ ⟨⟨-, hver₄, hoth₄⟩, hf₄⟩
  refine ⟨hc₃.frame hf₄ (by decide) (by decide) (by decide), ?_, ?_⟩
  · intro i
    rw [hoth₄ "hor" (by decide)]
    simp only [State.setVar_arrs]
    rw [hhor₂ i]
    simp only [State.setVar_arrs]
    split_ifs with hi
    · rw [hbot _ (by omega)]
    · rfl
  · intro k hk
    rw [hver₄ k, ite_eq_left ⟨by omega, by omega⟩]
    simpa using hright k hk

theorem runs_blockStep {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {s : State} {R0 r C0 c : ℕ}
    (hctx : MainCtx σ t u v s) (hR0 : s.vars "R0" = R0) (hr : s.vars "r" = r)
    (hC0 : s.vars "C0" = C0) (hc : s.vars "c" = c) (hrm : R0 + r ≤ u.length)
    (hcn : C0 + c ≤ v.length) (hrt : r ≤ t) (hct : c ≤ t)
    (hhor : ∀ k < c, (s.arrs "hor").read (C0 + k) = ghcode u v R0 (C0 + k))
    (hver : ∀ k < r, (s.arrs "ver").read k = gvcode u v (R0 + k) C0) :
    Runs W blockStep s (fun s' => MainCtx σ t u v s' ∧
      (∀ i, (s'.arrs "hor").read i =
        if C0 ≤ i ∧ i < C0 + c then ghcode u v (R0 + r) i else (s.arrs "hor").read i) ∧
      (∀ k < r, (s'.arrs "ver").read k = gvcode u v (R0 + k) (C0 + c)))
      (60 * (r + c) + 60) := by
  obtain ⟨-, hE, hbot, hright⟩ :=
    entry_block (σ := σ) (t := t) hb.pb.σ_pos hrt hct ⟨hrm, hcn, hu, hv⟩
  refine (runs_seq (T₂ := 20 * (r + c) + 20) ((runs_blockLookup hb hu hv hctx hR0 hr hC0 hc
    hrm hcn hrt hct hhor hver).frame) ?_).mono (fun _ h => h) (by omega)
  rintro s₁ ⟨hz, hf⟩
  have hc₁ : MainCtx σ t u v s₁ := hctx.frame hf (by decide) (by decide) (by decide)
  refine (runs_blockWrite hb hc₁ (by rw [hf.vars "r" (by decide), hr])
    (by rw [hf.vars "C0" (by decide), hC0]) (by rw [hf.vars "c" (by decide), hc]) hz hcn hrt hct
    hE hbot hright).mono ?_ le_rfl
  rintro s₂ ⟨hc₂, hhor₂, hver₂⟩
  refine ⟨hc₂, fun i => ?_, hver₂⟩
  rw [hhor₂ i, hf.arrs "hor" (by decide)]
  split_ifs with hi
  · congr 1; omega
  · rfl

/-! ### Block counts -/

theorem ceil_lt {b n t : ℕ} (ht : 0 < t) (hb : b < (n + t - 1) / t) : b * t < n := by
  have h := (Nat.le_div_iff_mul_le ht).1 (show b + 1 ≤ (n + t - 1) / t by omega)
  rw [Nat.add_mul, one_mul] at h
  omega

theorem le_ceil_mul {n t : ℕ} (ht : 0 < t) : n ≤ (n + t - 1) / t * t := by
  have h1 := Nat.div_add_mod (n + t - 1) t
  have h2 := Nat.mod_lt (n + t - 1) ht
  rw [mul_comm]; omega

theorem ceil_le {n t : ℕ} (ht : 0 < t) : (n + t - 1) / t ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have : t' ≤ t' * n := Nat.le_mul_of_pos_right _ hn
    rw [Nat.add_mul, one_mul]; omega

/-! ### The column loop of one block row -/

/-- `C0 := bj * t; c := min t (n - C0); blockStep`. -/
def colBody : Com :=
  .assign "C0" (Exp.var "bj" * .var "t") ;;
  .assign "c" (Exp.min (.var "t") (Exp.var "n" - .var "C0")) ;;
  blockStep

/-- Invariant of the column loop in the block row `[R0, R0 + r)`, after `bj` blocks. -/
def ColInv (σ t : ℕ) (u v : List ℕ) (bi R0 r bj : ℕ) (s : State) : Prop :=
  MainCtx σ t u v s ∧ s.vars "bi" = bi ∧ s.vars "R0" = R0 ∧ s.vars "r" = r ∧
  (∀ j < v.length, (s.arrs "hor").read j =
    ghcode u v (if j < min (bj * t) v.length then R0 + r else R0) j) ∧
  (∀ k < r, (s.arrs "ver").read k = gvcode u v (R0 + k) (min (bj * t) v.length))

theorem runs_colBody {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {bi R0 r bj : ℕ}
    (hrm : R0 + r ≤ u.length) (hrt : r ≤ t) (hbj : bj < (v.length + t - 1) / t) {s : State}
    (hJ : ColInv σ t u v bi R0 r bj s) (hbjv : s.vars "bj" = bj) :
    Runs W colBody s (ColInv σ t u v bi R0 r (bj + 1)) (120 * t + 70) := by
  obtain ⟨hctx, hbi, hR0, hr, hhor, hver⟩ := hJ
  have ht := hb.pb.t_pos
  have ht1 := hb.pb.t1_le
  have hK := hb.pb.K_lt
  have hmn := hb.mn
  have hC := ceil_lt ht hbj
  have hnb := ceil_le (n := v.length) ht
  have hmin0 : min (bj * t) v.length = bj * t := by omega
  have hmin1 : min ((bj + 1) * t) v.length = bj * t + min t (v.length - bj * t) := by
    rw [Nat.add_mul, one_mul]; omega
  refine runs_seq (T₁ := 4) (T₂ := 6 + (60 * (r + min t (v.length - bj * t)) + 60))
    (Q₁ := fun s₁ => s₁ = s.setVar "C0" (bj * t))
    (runs_assign (by simp [Exp.eval, BinOp.eval, hbjv, hctx.pre.ht])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hbjv, hctx.pre.ht,
        words_of_lt])) ?_ |>.mono (fun _ h => h) (by omega)
  rintro _ rfl
  refine runs_seq (T₁ := 6)
    (Q₁ := fun s₂ => s₂ = (s.setVar "C0" (bj * t)).setVar "c" (min t (v.length - bj * t)))
    (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.pre.ht, hctx.hn])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hctx.pre.ht, hctx.hn,
        words_of_lt])) ?_
  rintro _ rfl
  have hc₂ := (hctx.setVar (x := "C0") (by decide) (bj * t)).setVar (x := "c") (by decide)
    (min t (v.length - bj * t))
  refine ((runs_blockStep hb hu hv hc₂ (R0 := R0) (r := r) (C0 := bj * t)
    (c := min t (v.length - bj * t)) (by simp [hR0]) (by simp [hr]) (by simp) (by simp) hrm
    (by omega) hrt (by omega) (fun k hk => ?_) (fun k hk => ?_)).frame).mono ?_ le_rfl
  · simp only [State.setVar_arrs]
    rw [hhor _ (by omega), ite_eq_right (by omega)]
  · simp only [State.setVar_arrs]
    rw [hver k hk, hmin0]
  rintro s₃ ⟨⟨hc₃, hhor₃, hver₃⟩, hf⟩
  refine ⟨hc₃, by rw [hf.vars "bi" (by decide)]; simp [hbi],
    by rw [hf.vars "R0" (by decide)]; simp [hR0], by rw [hf.vars "r" (by decide)]; simp [hr],
    fun j hj => ?_, fun k hk => ?_⟩
  · rw [hhor₃ j]
    simp only [State.setVar_arrs]
    rw [hhor j hj, hmin0, hmin1]
    split_ifs <;> first | rfl | omega
  · rw [hver₃ k hk, hmin1]

/-! ### One block row -/

/-- `ver[k] := 2` for `k < r`. -/
def verInit : Com := forUp "k" "r" (.store "ver" (.var "k") 2)

/-- One block row: set `R0`, `r`, reset `ver`, then run the column loop. -/
def blockRow : Com :=
  .assign "R0" (Exp.var "bi" * .var "t") ;;
  .assign "r" (Exp.min (.var "t") (Exp.var "m" - .var "R0")) ;;
  verInit ;;
  forUp "bj" "nbc" colBody

/-- Invariant of the row loop after `bi` block rows. -/
def BlockRowInv (σ t : ℕ) (u v : List ℕ) (bi : ℕ) (s : State) : Prop :=
  MainCtx σ t u v s ∧
    ∀ j < v.length, (s.arrs "hor").read j = ghcode u v (min (bi * t) u.length) j

/-- Cost of one block row. -/
def blockRowCost (t n : ℕ) : ℕ := (n + t - 1) / t * (120 * t + 78) + 11 * t + 22

theorem runs_blockRow {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {bi : ℕ}
    (hbi : bi < (u.length + t - 1) / t) {s : State}
    (hI : BlockRowInv σ t u v bi s) (hbiv : s.vars "bi" = bi) :
    Runs W blockRow s (BlockRowInv σ t u v (bi + 1)) (blockRowCost t v.length) := by
  obtain ⟨hctx, hhor⟩ := hI
  have ht := hb.pb.t_pos
  have ht1 := hb.pb.t1_le
  have hK := hb.pb.K_lt
  have hmn := hb.mn
  have hW4 := hb.pb.W4
  have hR := ceil_lt ht hbi
  have hmb := ceil_le (n := u.length) ht
  have hnb := ceil_le (n := v.length) ht
  set R0 := bi * t with hR0def
  set r := min t (u.length - R0) with hrdef
  have hrt : r ≤ t := min_le_left _ _
  have hmin0 : min R0 u.length = R0 := by omega
  have hmin1 : min ((bi + 1) * t) u.length = R0 + r := by
    rw [Nat.add_mul, one_mul]; omega
  refine runs_seq (T₁ := 4) (T₂ := 6 + ((r * (3 + 8) + 6) +
      ((v.length + t - 1) / t * (120 * t + 70 + 8) + 6)))
    (Q₁ := fun s₁ => s₁ = s.setVar "R0" R0)
    (runs_assign (by simp [Exp.eval, BinOp.eval, hbiv, hctx.pre.ht, R0])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hbiv, hctx.pre.ht,
        words_of_lt])) ?_ |>.mono (fun _ h => h)
      (by unfold blockRowCost; rw [show 120 * t + 70 + 8 = 120 * t + 78 by omega]; omega)
  rintro _ rfl
  refine runs_seq (T₁ := 6) (Q₁ := fun s₂ => s₂ = (s.setVar "R0" R0).setVar "r" r)
    (runs_assign (by simp [Exp.eval, BinOp.eval, hctx.pre.ht, hctx.hm, r])
      (by simp (disch := omega) [Exp.cost, Exp.eval, BinOp.eval, hctx.pre.ht, hctx.hm,
        words_of_lt])) ?_
  rintro _ rfl
  have hc₂ := (hctx.setVar (x := "R0") (by decide) R0).setVar (x := "r") (by decide) r
  set s₂ := (s.setVar "R0" R0).setVar "r" r
  -- reset `ver`
  refine runs_seq (Q₁ := fun s₃ => MainCtx σ t u v s₃ ∧ s₃.vars "bi" = bi ∧
      s₃.vars "R0" = R0 ∧ s₃.vars "r" = r ∧ s₃.arrs "hor" = s.arrs "hor" ∧
      ∀ k < r, (s₃.arrs "ver").read k = 2)
    ((runs_forUp (W := W) (i := "k") (hi := "r") (body := .store "ver" (.var "k") 2)
      (c := 3) (by decide) (by decide) (by decide)
      (fun k s' => MainCtx σ t u v s' ∧ s'.vars "bi" = bi ∧ s'.vars "R0" = R0 ∧
        s'.vars "r" = r ∧ s'.arrs "hor" = s.arrs "hor" ∧ ∀ k' < k, (s'.arrs "ver").read k' = 2)
      (by simp [s₂]) (by omega) (by omega) ?_ ?_ ?_).mono (fun _ h => h.1) le_rfl) ?_
  · rintro k s' val ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1.setVar (by decide) val, by simp [h2], by simp [h3], by simp [h4], by simp [h5],
      by simpa using h6⟩
  · exact ⟨hc₂, by simp [s₂, hbiv], by simp [s₂], by simp [s₂], by simp [s₂],
      fun k hk => absurd hk (by omega)⟩
  · rintro k hk s' ⟨h1, h2, h3, h4, h5, h6⟩ hkv -
    have hksz : k < (s'.arrs "ver").size := by rw [h1.szver]; omega
    refine runs_store ⟨h1.frame (c := .store "ver" (.var "k") 2)
        ⟨fun _ _ => rfl, fun A hA => ?_, fun A _ => by simp; split_ifs with e <;> simp [e]⟩
        (by decide) (by decide) (by decide), by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], fun k' hk' => ?_⟩ ?_
    · simp only [Com.amods, List.mem_singleton] at hA; simp [hA]
    · rw [State.setArr_arrs, ite_eq_left rfl, RArr.read_write]
      simp only [Exp.eval, hkv]
      by_cases e : k' = k
      · simp [e, hksz]
      · rw [ite_eq_right (by simp [e])]; exact h6 k' (by omega)
    · simp (disch := omega) [Exp.cost, Exp.eval, hkv, words_of_lt]
  rintro s₃ ⟨hc₃, hbi₃, hR0₃, hr₃, hhor₃, hver₃⟩
  -- the column loop
  refine (runs_forUp (W := W) (i := "bj") (hi := "nbc") (body := colBody) (c := 120 * t + 70)
    (by decide) (by decide) (by decide) (ColInv σ t u v bi R0 r) hc₃.hnbc (by omega) (by omega)
    ?_ ?_ ?_).mono ?_ le_rfl
  · rintro k s' val ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1.setVar (by decide) val, by simp [h2], by simp [h3], by simp [h4], by simpa using h5,
      by simpa using h6⟩
  · refine ⟨hc₃, hbi₃, hR0₃, hr₃, fun j hj => ?_, fun k hk => ?_⟩
    · rw [hhor₃, hhor j hj, hmin0]; simp
    · rw [hver₃ k hk]; simp [gvcode_zero_col u v (show R0 + k < u.length by omega)]
  · rintro k hk s' hJ hkv -
    exact runs_colBody hb hu hv (by omega) (by omega) hk hJ hkv
  · rintro s' ⟨⟨h1, -, -, -, h5, -⟩, -, -⟩
    refine ⟨h1, fun j hj => ?_⟩
    have hfull : min ((v.length + t - 1) / t * t) v.length = v.length := by
      have := le_ceil_mul (n := v.length) ht; omega
    rw [h5 j hj, hfull, ite_eq_left hj, hmin1]

/-! ### The whole main phase -/

/-- Allocate `hor` (all codes `2`, the top boundary) and `ver`. -/
def mainAllocs : Com := .alloc "hor" (.var "n") 2 ;; .alloc "ver" (.var "t") 0

/-- `res := m + Σ_j hor[j] - n`, i.e. `D(m, n)`. -/
def sumLoop : Com :=
  .assign "res" (.var "m") ;;
  forUp "k" "n" (.assign "res" (Exp.var "res" + Exp.load "hor" (.var "k"))) ;;
  .assign "res" (Exp.var "res" - .var "n")

/-- The main phase of Masek–Paterson. -/
def mainPhase : Com := mainAllocs ;; forUp "bi" "nbr" blockRow ;; sumLoop

/-- What the main phase needs from the preceding phases (everything in `MainCtx` except the
sizes of `hor` and `ver`). -/
structure MainPre (σ t : ℕ) (u v : List ℕ) (s : State) : Prop where
  pre : PreCtx σ t s
  tab : ∀ y < tableSize σ t, (s.arrs "tab").read y = entryOf σ t y
  hm : s.vars "m" = u.length
  hn : s.vars "n" = v.length
  hnbr : s.vars "nbr" = (u.length + t - 1) / t
  hnbc : s.vars "nbc" = (v.length + t - 1) / t
  hu : s.arrs "u" = RArr.ofList u
  hv : s.arrs "v" = RArr.ofList v

/-- Cost bound of the main phase. -/
def mainCost (t m n : ℕ) : ℕ := (m + t - 1) / t * (blockRowCost t n + 8) + 14 * n + t + 30

theorem runs_sumLoop {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    {s : State} (hctx : MainCtx σ t u v s)
    (hhor : ∀ j < v.length, (s.arrs "hor").read j = ghcode u v u.length j) :
    Runs W sumLoop s (fun s' => s'.vars "res" = editDist u v) (13 * v.length + 12) := by
  have hmn := hb.mn
  refine runs_seq (T₁ := 2) (T₂ := (v.length * (5 + 8) + 6) + 4)
    (Q₁ := fun s₁ => s₁ = s.setVar "res" u.length)
    (runs_assign (by simp [Exp.eval, hctx.hm]) (by simp [Exp.cost])) ?_ |>.mono
    (fun _ h => h) (by omega)
  rintro _ rfl
  refine runs_seq (runs_forUp (W := W) (i := "k") (hi := "n") (c := 5)
    (body := .assign "res" (Exp.var "res" + Exp.load "hor" (.var "k"))) (by decide) (by decide)
    (by decide)
    (fun k s' => s'.arrs = s.arrs ∧ s'.vars "n" = v.length ∧
      ((s'.vars "res" : ℕ) : ℤ) = globalD u v u.length k + k ∧ s'.vars "res" ≤ u.length + 2 * k)
    (by simp [hctx.hn]) (by omega) (by omega) ?_ ?_ ?_) ?_
  · rintro k s' val ⟨h1, h2, h3, h4⟩
    exact ⟨by simp [h1], by simp [h2], by simpa using h3, by simpa using h4⟩
  · refine ⟨by simp, by simp [hctx.hn], ?_, by simp⟩
    simp [globalD_length_zero]
  · rintro k hk s' ⟨h1, h2, h3, h4⟩ hkv -
    have hg := (ghcode_cast u v le_rfl hk).2
    have hrow := globalD_row_sum u v hk
    have hhk := hhor k hk
    refine runs_assign ⟨by simp [h1], by simp [h2], ?_, ?_⟩ ?_
    · simp only [State.setVar_vars, ite_true, Exp.eval, BinOp.eval, h1, hkv, hhk]
      push_cast at hrow ⊢; omega
    · simp only [State.setVar_vars, ite_true, Exp.eval, BinOp.eval, h1, hkv, hhk]
      omega
    · simp (disch := omega) [Exp.cost, Exp.eval, h1, hkv, hhk, words_of_lt]
  rintro s₂ ⟨⟨-, h2, h3, h4⟩, -, -⟩
  have hfull := globalD_full u v
  refine runs_assign ?_ ?_
  · simp only [State.setVar_vars, ite_true, Exp.sub_def, Exp.eval, BinOp.eval, h2]
    rw [hfull] at h3
    omega
  · simp (disch := omega) [Exp.cost, Exp.eval, h2, words_of_lt]

/-- **Main phase correctness and cost.** -/
theorem runs_mainPhase {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {s : State} (hpre : MainPre σ t u v s) :
    Runs W mainPhase s (fun s' => s'.vars "res" = editDist u v)
      (mainCost t u.length v.length) := by
  have ht := hb.pb.t_pos
  have ht1 := hb.pb.t1_le
  have hK := hb.pb.K_lt
  have hmn := hb.mn
  have hmb := ceil_le (n := u.length) ht
  set s₂ := (s.setArr "hor" (RArr.replicate v.length 2)).setArr "ver" (RArr.replicate t 0)
  have hc₂ : MainCtx σ t u v s₂ := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩ <;>
      simp [s₂, hpre.pre.hB, hpre.pre.hP, hpre.pre.hT3, hpre.pre.ht, hpre.pre.ht1, hpre.pre.hK,
        hpre.pre.szu, hpre.pre.szl, hpre.pre.szv, hpre.pre.szt, hpre.pre.sztab,
        hpre.hm, hpre.hn, hpre.hnbr, hpre.hnbc, hpre.hu, hpre.hv]; exact hpre.tab
  refine runs_seq (T₁ := (v.length + 3) + (t + 3))
    (T₂ := ((u.length + t - 1) / t * (blockRowCost t v.length + 8) + 6) +
      (13 * v.length + 12)) (Q₁ := (· = s₂)) ?_ ?_ |>.mono (fun _ h => h)
    (by unfold mainCost; omega)
  · refine runs_seq (Q₁ := (· = s.setArr "hor" (RArr.replicate v.length 2)))
      (runs_alloc (by simp [Exp.eval, hpre.hn])
        (by simp (disch := omega) [Exp.cost, Exp.eval, hpre.hn, words_of_lt]; omega)) ?_
    rintro _ rfl
    exact runs_alloc (by simp [Exp.eval, hpre.pre.ht, s₂])
      (by simp (disch := omega) [Exp.cost, Exp.eval, hpre.pre.ht, words_of_lt]; omega)
  rintro _ rfl
  refine runs_seq (runs_forUp (W := W) (i := "bi") (hi := "nbr") (body := blockRow)
    (c := blockRowCost t v.length) (by decide) (by decide) (by decide)
    (BlockRowInv σ t u v) hc₂.hnbr (by omega) (by omega) ?_ ?_ ?_) ?_
  · rintro k s' val ⟨h1, h2⟩
    exact ⟨h1.setVar (by decide) val, by simpa using h2⟩
  · refine ⟨hc₂, fun j hj => ?_⟩
    simp [s₂, RArr.read_replicate, hj, ghcode_zero_row u v hj]
  · rintro k hk s' hI hkv -
    exact runs_blockRow hb hu hv hk hI hkv
  rintro s₃ ⟨⟨hc₃, hhor₃⟩, -, -⟩
  refine runs_sumLoop hb hc₃ (fun j hj => ?_)
  have hfull : min ((u.length + t - 1) / t * t) u.length = u.length := by
    have := le_ceil_mul (n := u.length) ht; omega
  rw [hhor₃ j hj, hfull]

end MasekPaterson.WRAM
