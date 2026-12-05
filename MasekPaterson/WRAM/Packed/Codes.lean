/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Setup

/-!
# Packed Boundary Codes

The `O(mn / log² n)` variant keeps every block boundary packed in one word. This file contains
the arithmetic it needs:

* `sideF_eq`: a key side is `3 * (packed characters) + (packed boundary codes)`, so a key can be
  assembled from separately packed words with a constant number of operations;
* `conv3`: conversion of a base-`3` packed word to base `B` (`conv3_packF`), which satisfies the
  one-step recurrence `conv3_eq` used to tabulate it, and its bound `conv3_lt`;
* `entry_out`: the table entry of a block equals the packed global output codes exactly.
-/

namespace MasekPaterson.WRAM

/-! ### Linearity of packing -/

theorem packF_add (B : ℕ) (a b : ℕ → ℕ) :
    ∀ n, packF B (fun k => a k + b k) n = packF B a n + packF B b n
  | 0 => rfl
  | n + 1 => by rw [packF_succ, packF_succ, packF_succ, packF_add B a b n]; ring

theorem packF_const_mul (B c : ℕ) (a : ℕ → ℕ) :
    ∀ n, packF B (fun k => c * a k) n = c * packF B a n
  | 0 => by simp
  | n + 1 => by rw [packF_succ, packF_succ, packF_const_mul B c a n]; ring

/-- A key side splits into packed characters and packed boundary codes. -/
theorem sideF_eq (σ : ℕ) (C D : ℕ → ℕ) (len : ℕ) :
    sideF σ C D len = 3 * packF (3 * σ) C len + packF (3 * σ) D len := by
  have h := packF_add (3 * σ) (fun k => 3 * C k) D len
  unfold sideF
  rw [h, packF_const_mul]

/-- Peeling off the lowest digit. -/
theorem packF_low (B : ℕ) (d : ℕ → ℕ) :
    ∀ n, packF B d (n + 1) = d 0 + B * packF B (fun k => d (k + 1)) n
  | 0 => by simp [packF_succ]
  | n + 1 => by
      rw [packF_succ B d (n + 1), packF_low B d n, packF_succ B (fun k => d (k + 1)) n]
      ring

/-! ### Base conversion -/

/-- Reinterpret the base-`3` digits of `y` as base-`B` digits. -/
def conv3 (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 => (y + 1) % 3 + B * conv3 B ((y + 1) / 3)
decreasing_by omega

@[simp] theorem conv3_zero (B : ℕ) : conv3 B 0 = 0 := by simp [conv3]

/-- The recurrence used to tabulate `conv3` (it also holds at `0`). -/
theorem conv3_eq (B y : ℕ) : conv3 B y = y % 3 + B * conv3 B (y / 3) := by
  rcases y with _ | y
  · simp
  · rw [conv3]

theorem conv3_packF (B : ℕ) : ∀ (n : ℕ) (d : ℕ → ℕ), (∀ k < n, d k < 3) →
    conv3 B (packF 3 d n) = packF B d n
  | 0, _, _ => by simp
  | n + 1, d, hd => by
      have h0 := hd 0 (by omega)
      have ih := conv3_packF B n (fun k => d (k + 1)) (fun k hk => hd (k + 1) (by omega))
      rw [packF_low 3 d n, packF_low B d n, conv3_eq, ← ih]
      congr 2
      · omega
      · congr 1; omega

theorem conv3_lt {B : ℕ} (hB : 3 ≤ B) : ∀ (t y : ℕ), y < 3 ^ t → conv3 B y < B ^ t
  | 0, y, hy => by
      obtain rfl : y = 0 := by simpa using hy
      simp
  | t + 1, y, hy => by
      have ih := conv3_lt hB t (y / 3) (by rw [pow_succ] at hy; omega)
      have hm : y % 3 < B := by omega
      have h1 : B * (conv3 B (y / 3) + 1) ≤ B * B ^ t := Nat.mul_le_mul_left _ ih
      rw [conv3_eq, pow_succ, mul_comm (B ^ t)]
      nlinarith

/-! ### Exact table entries -/

/-- **Lookup lemma, exact form.** The table entry of a block read from the global strings and
the global boundary codes is the packed pair of its global output codes. -/
theorem entry_out {σ t : ℕ} {u v : List ℕ} {R0 C0 r c : ℕ} (hσ : 0 < σ) (hrt : r ≤ t)
    (hct : c ≤ t) (hb : BlockAt σ u v R0 C0 r c) :
    entryOf σ t (keyOf σ t r c (fun k => u.getD (R0 + k) 0) (fun k => gvcode u v (R0 + k) C0)
        (fun k => v.getD (C0 + k) 0) (fun k => ghcode u v R0 (C0 + k))) =
      outCodeF t r c (fun k => ghcode u v (R0 + r) (C0 + k))
        (fun k => gvcode u v (R0 + k) (C0 + c)) := by
  set U := fun k => u.getD (R0 + k) 0
  set L := fun k => gvcode u v (R0 + k) C0
  set V := fun k => v.getD (C0 + k) 0
  set T := fun k => ghcode u v R0 (C0 + k)
  set key := keyOf σ t r c U L V T
  have hval : ValidBlock σ t r c U L V T :=
    ⟨hσ, hrt, hct, fun k hk => getD_lt_of_mem_lt hb.u_lt (by have := hb.hr; omega),
      fun k hk => by have := (gvcode_cast u v (i := R0 + k) (j := C0)
        (by have := hb.hr; omega) (by have := hb.hc; omega)).2; simp only [L]; omega,
      fun k hk => getD_lt_of_mem_lt hb.v_lt (by have := hb.hc; omega),
      fun k hk => by have := (ghcode_cast u v (i := R0) (j := C0 + k)
        (by have := hb.hr; omega) (by have := hb.hc; omega)).2; simp only [T]; omega⟩
  obtain ⟨-, -, hR, hC, hUL, hVT⟩ := decode_keyOf hval
  obtain ⟨hbot, hright⟩ := block_eq_global u v hb.hr hb.hc (U := decU σ t key)
    (L := decL σ t key) (V := decV σ t key) (T := decT σ t key)
    (fun k hk => (hUL k hk).1) (fun k hk => (hVT k hk).1)
    (fun k hk => (hUL k hk).2) (fun k hk => (hVT k hk).2)
  unfold entryOf outCodeF
  rw [hR, hC, packF_congr hbot, packF_congr hright]

theorem outCodeF_mod {t r c : ℕ} {bot right : ℕ → ℕ} (hc : c ≤ t) (hb : ∀ k < c, bot k < 3) :
    outCodeF t r c bot right % 3 ^ t = packF 3 bot c := by
  unfold outCodeF
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packF_le_pow (by norm_num) hb hc)]

theorem outCodeF_div {t r c : ℕ} {bot right : ℕ → ℕ} (hc : c ≤ t) (hb : ∀ k < c, bot k < 3) :
    outCodeF t r c bot right / 3 ^ t = packF 3 right r := by
  unfold outCodeF
  rw [Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (packF_le_pow (by norm_num) hb hc), Nat.zero_add]

end MasekPaterson.WRAM
