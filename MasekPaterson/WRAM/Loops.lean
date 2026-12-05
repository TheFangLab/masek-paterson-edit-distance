/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Logic
import MasekPaterson.WRAM.Encoding

/-!
# Reusable Word-RAM Loops: Packing and Unpacking Digits

* `packLoop acc pw k len B digit` computes `acc = packF B d len` (Horner from the low digit, with a
  running power `pw`), where `digit` evaluates to `d k` at iteration `k`.
* `unpackLoop y k len B wr` runs `wr` for `k < len`, shifting `y := y / B` after each step, so at
  iteration `k` the register `y` holds `Y / B ^ k`, whose low digit is `digitF B Y k`.

Both rules are proved from the semantics, with explicit time bounds.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-- `s'` agrees with `s` on all arrays and on all registers outside `xs`. -/
def SameExcept (s s' : State) (xs : List Var) : Prop :=
  s'.arrs = s.arrs ∧ ∀ x, x ∉ xs → s'.vars x = s.vars x

theorem SameExcept.refl (s : State) (xs : List Var) : SameExcept s s xs := ⟨rfl, fun _ _ => rfl⟩

theorem SameExcept.setVar {s s' : State} {xs : List Var} (h : SameExcept s s' xs) {x : Var}
    (hx : x ∈ xs) (v : ℕ) : SameExcept s (s'.setVar x v) xs := by
  refine ⟨h.1, fun z hz => ?_⟩
  have : z ≠ x := fun e => hz (e ▸ hx)
  simp [this, h.2 z hz]

/-! ### Packing -/

/-- `acc := 0; pw := 1; for k < len do (acc := acc + digit * pw; pw := pw * B)`. -/
def packLoop (acc pw k len : Var) (B digit : Exp) : Com :=
  .assign acc 0 ;; .assign pw 1 ;;
  forUp k len (.assign acc (Exp.var acc + digit * Exp.var pw) ;; .assign pw (Exp.var pw * B))

theorem runs_packLoop {acc pw k len : Var} {B digit : Exp}
    (hd1 : acc ≠ pw) (hd2 : acc ≠ k) (hd3 : acc ≠ len) (hd4 : pw ≠ k) (hd5 : pw ≠ len)
    (hd6 : k ≠ len)
    {s : State} {n Bv cd : ℕ} {d : ℕ → ℕ}
    (hn : s.vars len = n) (hnW : n < W) (hBv : 0 < Bv) (hpow : Bv ^ n < W)
    (hd : ∀ j < n, d j < Bv) (hW2 : 2 ≤ W)
    (hB : ∀ s', SameExcept s s' [acc, pw, k] → B.eval s' = Bv ∧ B.cost W s' ≤ cd)
    (hdig : ∀ s', SameExcept s s' [acc, pw, k] → s'.vars k < n →
      digit.eval s' = d (s'.vars k) ∧ digit.cost W s' ≤ cd) :
    Runs W (packLoop acc pw k len B digit) s
      (fun s' => s'.vars acc = packF Bv d n ∧ SameExcept s s' [acc, pw, k])
      (n * (2 * cd + 16) + 10) := by
  let I : ℕ → State → Prop := fun j s' =>
    SameExcept s s' [acc, pw, k] ∧ s'.vars acc = packF Bv d j ∧ s'.vars pw = Bv ^ j
  have hloop : ∀ s₂, I 0 s₂ → s₂.vars len = n →
      Runs W (forUp k len (.assign acc (Exp.var acc + digit * Exp.var pw) ;;
        .assign pw (Exp.var pw * B))) s₂ (fun s' => I n s' ∧ s'.vars k = n ∧ s'.vars len = n)
        (n * ((2 * cd + 8) + 8) + 6) := by
    intro s₂ h0 hn₂
    refine runs_forUp (by exact hd6) (by simp [Com.mods, Ne.symm hd2, hd4.symm])
      (by simp [Com.mods, hd3.symm, hd5.symm]) I hn₂ hnW hW2 ?_ h0 ?_
    · rintro j s' v ⟨hs, ha, hp⟩
      exact ⟨hs.setVar (by simp) v, by simp [hd2, ha], by simp [hd4, hp]⟩
    · rintro j hj s' ⟨hs, ha, hp⟩ hk _
      have hpj : Bv ^ j ≤ Bv ^ n := Nat.pow_le_pow_right hBv hj.le
      have hpj1 : Bv ^ (j + 1) ≤ Bv ^ n := Nat.pow_le_pow_right hBv hj
      have hdj := hd j hj
      have hBn : Bv ≤ Bv ^ n := by
        calc Bv = Bv ^ 1 := (pow_one Bv).symm
          _ ≤ Bv ^ n := Nat.pow_le_pow_right hBv (by omega)
      have hpk := packF_lt (B := Bv) (d := d) (n := j) (fun i hi => hd i (by omega))
      have hmul : d j * Bv ^ j < Bv ^ (j + 1) := by
        rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right hdj (pow_pos hBv j) |>.trans_le
          (by rw [mul_comm])
      obtain ⟨hdv, hdc⟩ := hdig s' hs (by omega)
      rw [hk] at hdv
      refine runs_seq (Q₁ := fun s₁ => s₁ = s'.setVar acc (packF Bv d (j + 1)))
        (T₁ := cd + 5) (T₂ := cd + 3) ?_ ?_ |>.mono (fun _ h => h) (by omega)
      · refine runs_assign ?_ ?_
        · simp [Exp.eval, BinOp.eval, ha, hp, hdv, packF_succ]
        · simp only [Exp.cost, Exp.eval, BinOp.eval, ha, hp, hdv,
            words_of_lt (show Bv ^ j < W by omega),
            words_of_lt (show d j < W by omega),
            words_of_lt (show packF Bv d j < W by omega),
            words_of_lt (show d j * Bv ^ j < W by omega)]
          omega
      · rintro s₁ rfl
        have hs₁ : SameExcept s (s'.setVar acc (packF Bv d (j + 1))) [acc, pw, k] :=
          hs.setVar (by simp) _
        obtain ⟨hBe, hBc⟩ := hB _ hs₁
        refine runs_assign ⟨hs₁.setVar (by simp) _, by simp [hd1, packF_succ],
          by simp [Exp.eval, BinOp.eval, hBe, pow_succ, hp, Ne.symm hd1]⟩ ?_
        simp only [Exp.cost, Exp.eval, State.setVar_vars, Ne.symm hd1, ite_false,
          hp, hBe,
          words_of_lt (show Bv ^ j < W by omega), words_of_lt (show Bv < W by omega)]
        omega
  refine runs_seq (Q₁ := fun s₁ => s₁ = s.setVar acc 0) (T₁ := 2)
    (Q₂ := fun s' => I n s' ∧ s'.vars k = n ∧ s'.vars len = n)
    (T₂ := 2 + (n * ((2 * cd + 8) + 8) + 6))
    (runs_assign (by simp [Exp.eval]) (by simp [Exp.cost])) ?_ |>.mono
      (fun s' (h : I n s' ∧ s'.vars k = n ∧ s'.vars len = n) => ⟨h.1.2.1, h.1.1⟩)
      (by ring_nf; omega)
  rintro s₁ rfl
  refine runs_seq (Q₁ := fun s₂ => s₂ = (s.setVar acc 0).setVar pw 1) (T₁ := 2)
    (runs_assign (by simp [Exp.eval])
      (by simp [Exp.cost, words_of_lt (show 1 < W by omega)])) ?_
  rintro s₂ rfl
  refine hloop _ ⟨⟨rfl, fun x hx => ?_⟩, by simp [hd1], by simp⟩ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp [hx.1, hx.2.1]
  · simp [Ne.symm hd3, Ne.symm hd5, hn]

/-! ### Unpacking -/

/-- `for k < len do (wr; y := y / B)`. -/
def unpackLoop (y k len : Var) (B : Exp) (wr : Com) : Com :=
  forUp k len (wr ;; .assign y (Exp.var y / B))

theorem runs_unpackLoop {y k len : Var} {B : Exp} {wr : Com}
    (hd1 : y ≠ k) (hd3 : k ≠ len) (hwy : y ∉ wr.mods) (hwk : k ∉ wr.mods)
    (hwl : len ∉ wr.mods) (hyl : y ≠ len)
    {s : State} {n Bv Y cB cw : ℕ} (J : ℕ → State → Prop)
    (hn : s.vars len = n) (hnW : n < W) (hW2 : 2 ≤ W) (hBW : Bv < W)
    (hY : s.vars y = Y) (hYW : Y < W)
    (hJ : ∀ j s' x v, (x = y ∨ x = k) → J j s' → J j (s'.setVar x v))
    (h0 : J 0 s)
    (hB : ∀ j s', J j s' → B.eval s' = Bv ∧ B.cost W s' ≤ cB)
    (hwr : ∀ j < n, ∀ s', J j s' → s'.vars k = j → s'.vars y = Y / Bv ^ j →
      Runs W wr s' (J (j + 1)) cw) :
    Runs W (unpackLoop y k len B wr) s (fun s' => J n s') (n * (cw + cB + 11) + 6) := by
  have := runs_forUp (W := W) (i := k) (hi := len)
    (body := wr ;; .assign y (Exp.var y / B)) hd3
    (by simp [Com.mods, hwk, Ne.symm hd1]) (by simp [Com.mods, hwl, Ne.symm hyl])
    (c := cw + (cB + 3)) (fun j s' => J j s' ∧ s'.vars y = Y / Bv ^ j) hn hnW hW2
    (fun j s' v ⟨hJs, hy⟩ => ⟨hJ j s' k v (Or.inr rfl) hJs, by simp [hd1, hy]⟩)
    ⟨h0, by simp [hY]⟩ ?_
  · refine this.mono (fun s' h => h.1.1) (by ring_nf; omega)
  · rintro j hj s' ⟨hJs, hy⟩ hk _
    refine runs_seq (Q₁ := fun s₁ => J (j + 1) s₁ ∧ s₁.vars y = Y / Bv ^ j)
      ((hwr j hj s' hJs hk hy).mono_frame (fun s₁ h hf => ⟨h, by rw [hf.vars y hwy, hy]⟩)
        le_rfl) ?_
    rintro s₁ ⟨hJ₁, hy₁⟩
    obtain ⟨hBe, hBc⟩ := hB (j + 1) s₁ hJ₁
    have hle : Y / Bv ^ j ≤ Y := Nat.div_le_self _ _
    refine runs_assign ⟨hJ (j + 1) s₁ y _ (Or.inl rfl) hJ₁, ?_⟩ ?_
    · simp [Exp.eval, BinOp.eval, hy₁, hBe, div_pow_div]
    · simp only [Exp.div_def, Exp.cost, Exp.eval, hy₁, hBe,
        words_of_lt (show Y / Bv ^ j < W by omega),
        words_of_lt hBW]
      omega

end MasekPaterson.WRAM
