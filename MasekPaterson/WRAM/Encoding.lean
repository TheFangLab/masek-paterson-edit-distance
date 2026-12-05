/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word Encodings for the Masek–Paterson Lookup Table

The Four-Russians table is indexed by block inputs and stores block outputs, both packed into
single naturals so that the word RAM addresses the table in `O(1)`. Block data are represented
pointwise, as functions `ℕ → ℕ` read on an index range, which matches how the RAM programs access
arrays.

* Characters are codes `< σ`; step differences are codes in `{0, 1, 2}` (difference `+ 1`).
* `packF B d n = ∑_{k<n} d k * B^k` (little-endian), with digit extraction `digitF B y k`.

## Block key

Cell `k` of a block side contributes the digit `3 * char k + diffCode k < 3 σ`. With
`P = (3 σ) ^ t`, the key of a block with `r ≤ t` rows and `c ≤ t` columns is

`keyOf = sideF V T c + P * (sideF U L r + P * (c + (t + 1) * r)) < tableSize σ t`,
`tableSize σ t = (t + 1) ^ 2 * (3 σ) ^ (2 t)`.

The RAM decodes a key with the arithmetic of `keyV`, `keyU`, `keyQ`, `keyR`, `keyC`, `decU`,
`decL`, `decV`, `decT`; `decode_keyOf` shows that decoding recovers every component.

## Block output

`outCodeF t r c bot right = packF 3 bot c + 3 ^ t * packF 3 right r < 3 ^ (2 t)`, decoded digit-wise
by `digitF 3 (x % 3 ^ t)` and `digitF 3 (x / 3 ^ t)`.
-/

namespace MasekPaterson.WRAM

/-! ### Little-endian packing of functions -/

/-- `packF B d n = d 0 + d 1 * B + ⋯ + d (n - 1) * B ^ (n - 1)`. -/
def packF (B : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packF B d n + d n * B ^ n

/-- Digit `k` of `y` in base `B`. -/
def digitF (B y k : ℕ) : ℕ := y / B ^ k % B

@[simp] theorem packF_zero (B : ℕ) (d : ℕ → ℕ) : packF B d 0 = 0 := rfl

theorem packF_succ (B : ℕ) (d : ℕ → ℕ) (n : ℕ) :
    packF B d (n + 1) = packF B d n + d n * B ^ n := rfl

theorem packF_lt {B : ℕ} {d : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, d k < B) → packF B d n < B ^ n
  | 0, _ => by simp
  | n + 1, h => by
      have ih := packF_lt (n := n) (fun k hk => h k (by omega))
      have hd := h n (by omega)
      have : (d n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ hd
      rw [packF_succ, pow_succ]
      nlinarith

theorem packF_le_pow {B : ℕ} {d : ℕ → ℕ} {n t : ℕ} (hB : 0 < B) (h : ∀ k < n, d k < B)
    (hn : n ≤ t) : packF B d n < B ^ t :=
  lt_of_lt_of_le (packF_lt h) (Nat.pow_le_pow_right hB hn)

theorem packF_congr {B : ℕ} {d d' : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, d k = d' k) →
    packF B d n = packF B d' n
  | 0, _ => rfl
  | n + 1, h => by
      rw [packF_succ, packF_succ, packF_congr (fun k hk => h k (by omega)), h n (by omega)]

/-- **Digit extraction**: digit `k < n` of `packF B d n` is `d k`. -/
theorem digitF_packF {B : ℕ} {d : ℕ → ℕ} : ∀ {n : ℕ}, (∀ k < n, d k < B) →
    ∀ k < n, digitF B (packF B d n) k = d k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
      have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
      have hlt := packF_lt (n := n) (fun j hj => h j (by omega))
      unfold digitF
      rw [packF_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have hpow : B ^ n = B ^ (n - k - 1) * B * B ^ k := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [hpow, show d n * (B ^ (n - k - 1) * B * B ^ k) = d n * B ^ (n - k - 1) * B * B ^ k
            by ring, Nat.add_mul_div_right _ _ (pow_pos hB k), Nat.add_mul_mod_self_right]
        exact digitF_packF (fun j hj => h j (by omega)) k hk
      · rw [Nat.add_mul_div_right _ _ (pow_pos hB _), Nat.div_eq_of_lt hlt, Nat.zero_add,
          Nat.mod_eq_of_lt (h _ (by omega))]

theorem digitF_lt {B : ℕ} (hB : 0 < B) (y k : ℕ) : digitF B y k < B := Nat.mod_lt _ hB

/-- Shifting out one digit: `y / B ^ k / B = y / B ^ (k + 1)`. -/
theorem div_pow_div (y B k : ℕ) : y / B ^ k / B = y / B ^ (k + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

/-! ### Block keys -/

/-- Packed block side (cell digit `3 * C k + D k`). -/
def sideF (σ : ℕ) (C D : ℕ → ℕ) (len : ℕ) : ℕ := packF (3 * σ) (fun k => 3 * C k + D k) len

/-- Lookup-table key of a block with `r` rows (chars `U`, left codes `L`) and `c` columns
(chars `V`, top codes `T`). -/
def keyOf (σ t r c : ℕ) (U L V T : ℕ → ℕ) : ℕ :=
  sideF σ V T c + (3 * σ) ^ t * (sideF σ U L r + (3 * σ) ^ t * (c + (t + 1) * r))

/-- Number of table entries. -/
def tableSize (σ t : ℕ) : ℕ := (t + 1) ^ 2 * (3 * σ) ^ (2 * t)

/-- Key decoding steps, mirroring the RAM preprocessing program. -/
def keyV (σ t x : ℕ) : ℕ := x % (3 * σ) ^ t
/-- Packed rows side of a key. -/
def keyU (σ t x : ℕ) : ℕ := x / (3 * σ) ^ t % (3 * σ) ^ t
/-- Packed dimensions of a key. -/
def keyQ (σ t x : ℕ) : ℕ := x / (3 * σ) ^ t / (3 * σ) ^ t
/-- Number of rows of a key. -/
def keyR (σ t x : ℕ) : ℕ := keyQ σ t x / (t + 1)
/-- Number of columns of a key. -/
def keyC (σ t x : ℕ) : ℕ := keyQ σ t x % (t + 1)
/-- Decoded row characters. -/
def decU (σ t x k : ℕ) : ℕ := digitF (3 * σ) (keyU σ t x) k / 3
/-- Decoded left codes. -/
def decL (σ t x k : ℕ) : ℕ := digitF (3 * σ) (keyU σ t x) k % 3
/-- Decoded column characters. -/
def decV (σ t x k : ℕ) : ℕ := digitF (3 * σ) (keyV σ t x) k / 3
/-- Decoded top codes. -/
def decT (σ t x k : ℕ) : ℕ := digitF (3 * σ) (keyV σ t x) k % 3

theorem decL_lt (σ t x k : ℕ) : decL σ t x k < 3 := Nat.mod_lt _ (by norm_num)
theorem decT_lt (σ t x k : ℕ) : decT σ t x k < 3 := Nat.mod_lt _ (by norm_num)

/-- Validity of a block input. -/
structure ValidBlock (σ t r c : ℕ) (U L V T : ℕ → ℕ) : Prop where
  σ_pos : 0 < σ
  r_le : r ≤ t
  c_le : c ≤ t
  U_lt : ∀ k < r, U k < σ
  L_lt : ∀ k < r, L k < 3
  V_lt : ∀ k < c, V k < σ
  T_lt : ∀ k < c, T k < 3

theorem cell_lt {σ a b : ℕ} (ha : a < σ) (hb : b < 3) : 3 * a + b < 3 * σ := by omega

theorem sideF_lt {σ t len : ℕ} {C D : ℕ → ℕ} (hσ : 0 < σ) (hC : ∀ k < len, C k < σ)
    (hD : ∀ k < len, D k < 3) (hlen : len ≤ t) : sideF σ C D len < (3 * σ) ^ t :=
  packF_le_pow (by omega) (fun k hk => cell_lt (hC k hk) (hD k hk)) hlen

theorem digitF_sideF {σ len : ℕ} {C D : ℕ → ℕ} (hC : ∀ k < len, C k < σ)
    (hD : ∀ k < len, D k < 3) {k : ℕ} (hk : k < len) :
    digitF (3 * σ) (sideF σ C D len) k / 3 = C k ∧
      digitF (3 * σ) (sideF σ C D len) k % 3 = D k := by
  unfold sideF
  rw [digitF_packF (fun j hj => cell_lt (hC j hj) (hD j hj)) k hk]
  have := hD k hk
  omega

/-- Decoding recovers every component of a valid block key. -/
theorem decode_keyOf {σ t r c : ℕ} {U L V T : ℕ → ℕ} (h : ValidBlock σ t r c U L V T) :
    keyV σ t (keyOf σ t r c U L V T) = sideF σ V T c ∧
      keyU σ t (keyOf σ t r c U L V T) = sideF σ U L r ∧
      keyR σ t (keyOf σ t r c U L V T) = r ∧ keyC σ t (keyOf σ t r c U L V T) = c ∧
      (∀ k < r, decU σ t (keyOf σ t r c U L V T) k = U k ∧
        decL σ t (keyOf σ t r c U L V T) k = L k) ∧
      (∀ k < c, decV σ t (keyOf σ t r c U L V T) k = V k ∧
        decT σ t (keyOf σ t r c U L V T) k = T k) := by
  have hvp := sideF_lt h.σ_pos h.V_lt h.T_lt h.c_le
  have hup := sideF_lt h.σ_pos h.U_lt h.L_lt h.r_le
  have hP : 0 < (3 * σ) ^ t := pow_pos (by have := h.σ_pos; omega) t
  have hc : c < t + 1 := by have := h.c_le; omega
  have hV : keyV σ t (keyOf σ t r c U L V T) = sideF σ V T c := by
    unfold keyV keyOf
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvp]
  have hdiv : keyOf σ t r c U L V T / (3 * σ) ^ t =
      sideF σ U L r + (3 * σ) ^ t * (c + (t + 1) * r) := by
    unfold keyOf
    rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hvp, Nat.zero_add]
  have hU : keyU σ t (keyOf σ t r c U L V T) = sideF σ U L r := by
    unfold keyU
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hup]
  have hQ : keyQ σ t (keyOf σ t r c U L V T) = c + (t + 1) * r := by
    unfold keyQ
    rw [hdiv, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hup, Nat.zero_add]
  refine ⟨hV, hU, ?_, ?_, ?_, ?_⟩
  · unfold keyR
    rw [hQ, Nat.add_mul_div_left _ _ (Nat.succ_pos t), Nat.div_eq_of_lt hc, Nat.zero_add]
  · unfold keyC
    rw [hQ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · intro k hk
    unfold decU decL
    rw [hU]
    exact digitF_sideF h.U_lt h.L_lt hk
  · intro k hk
    unfold decV decT
    rw [hV]
    exact digitF_sideF h.V_lt h.T_lt hk

/-- Valid keys index the table. -/
theorem keyOf_lt {σ t r c : ℕ} {U L V T : ℕ → ℕ} (h : ValidBlock σ t r c U L V T) :
    keyOf σ t r c U L V T < tableSize σ t := by
  have hvp := sideF_lt h.σ_pos h.V_lt h.T_lt h.c_le
  have hup := sideF_lt h.σ_pos h.U_lt h.L_lt h.r_le
  have hu := h.r_le
  have hv := h.c_le
  have hq : c + (t + 1) * r + 1 ≤ (t + 1) ^ 2 := by
    have : (t + 1) * r ≤ (t + 1) * t := Nat.mul_le_mul_left _ hu
    nlinarith
  have hPP : (3 * σ) ^ (2 * t) = (3 * σ) ^ t * (3 * σ) ^ t := by rw [two_mul, pow_add]
  unfold keyOf tableSize
  rw [hPP]
  generalize (3 * σ) ^ t = P at hvp hup ⊢
  generalize c + (t + 1) * r = q at hq ⊢
  generalize sideF σ U L r = x at hup ⊢
  generalize sideF σ V T c = y at hvp ⊢
  generalize (t + 1) ^ 2 = T at hq ⊢
  have hx : P * (x + 1) ≤ P * P := Nat.mul_le_mul_left P hup
  have h1 : y + P * (x + P * q) < P * P * (q + 1) := by nlinarith
  have h2 : P * P * (q + 1) ≤ T * (P * P) := by
    rw [mul_comm T]; exact Nat.mul_le_mul_left _ hq
  omega

/-- Every key below the table size decodes to block dimensions at most `t`. -/
theorem keyR_le {σ t x : ℕ} (hσ : 0 < σ) (hx : x < tableSize σ t) : keyR σ t x ≤ t := by
  have hP : 0 < (3 * σ) ^ t := pow_pos (by omega) t
  have hq : keyQ σ t x < (t + 1) * (t + 1) := by
    unfold keyQ
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hP)]
    unfold tableSize at hx
    rw [two_mul, pow_add] at hx
    nlinarith
  unfold keyR
  have := (Nat.div_lt_iff_lt_mul (show 0 < t + 1 by omega)).mpr hq
  omega

theorem keyC_le (σ t x : ℕ) : keyC σ t x ≤ t := by
  unfold keyC; have := Nat.mod_lt (keyQ σ t x) (show 0 < t + 1 by omega); omega

/-! ### Block outputs -/

/-- Table entry for a block output (bottom codes `bot`, right codes `right`). -/
def outCodeF (t r c : ℕ) (bot right : ℕ → ℕ) : ℕ := packF 3 bot c + 3 ^ t * packF 3 right r

theorem outCodeF_lt {t r c : ℕ} {bot right : ℕ → ℕ} (hr : r ≤ t) (hc : c ≤ t)
    (hb : ∀ k < c, bot k < 3) (hrt : ∀ k < r, right k < 3) :
    outCodeF t r c bot right < 3 ^ (2 * t) := by
  have h1 := packF_le_pow (by norm_num) hb hc
  have h2 := packF_le_pow (by norm_num) hrt hr
  have : 3 ^ t * packF 3 right r + 3 ^ t ≤ 3 ^ t * 3 ^ t := by nlinarith
  rw [two_mul, pow_add]
  unfold outCodeF
  omega

theorem decode_outCodeF {t r c : ℕ} {bot right : ℕ → ℕ} (hc : c ≤ t)
    (hb : ∀ k < c, bot k < 3) (hrt : ∀ k < r, right k < 3) :
    (∀ k < c, digitF 3 (outCodeF t r c bot right % 3 ^ t) k = bot k) ∧
      (∀ k < r, digitF 3 (outCodeF t r c bot right / 3 ^ t) k = right k) := by
  have h1 := packF_le_pow (by norm_num) hb hc
  have hP : 0 < 3 ^ t := by positivity
  unfold outCodeF
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ hP,
    Nat.div_eq_of_lt h1, Nat.zero_add]
  exact ⟨digitF_packF hb, digitF_packF hrt⟩

/-! ### Concrete sanity checks -/

example : keyR 2 2 (keyOf 2 2 2 1 (fun k => [1, 0].getD k 0) (fun k => [1, 2].getD k 0)
    (fun _ => 1) (fun _ => 0)) = 2 := by decide

example : decL 2 2 (keyOf 2 2 2 1 (fun k => [1, 0].getD k 0) (fun k => [1, 2].getD k 0)
    (fun _ => 1) (fun _ => 0)) 1 = 2 := by decide

/-! ### Input layout -/

namespace RArr

/-- Store a list of naturals as a machine array. -/
def ofList (l : List ℕ) : RArr := ⟨l.length, fun i => l.getD i 0⟩

@[simp] theorem size_ofList (l : List ℕ) : (ofList l).size = l.length := rfl

@[simp] theorem read_ofList (l : List ℕ) (i : ℕ) : (ofList l).read i = l.getD i 0 := by
  unfold read ofList
  split_ifs with h
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

end RArr

end MasekPaterson.WRAM
