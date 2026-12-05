/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.EditTrace
import Mathlib.Tactic.Ring

/-!
# Pointwise Block DP, Difference Codes, and the Global Edit-Distance Table

This module gives the pure mathematics behind the RAM implementation of Masek-Paterson.

* `locD U V L T i j : ℤ` is the edit-distance DP on a block anchored at `0`, with row characters
  `U`, column characters `V`, left boundary difference codes `L` and top codes `T` (a code is a
  difference `+ 1`, so it lies in `{0, 1, 2}`).
* `hcode` / `vcode` are the horizontal / vertical difference codes of `locD`.
* `cell_codes`: the code-level recurrence `h' = e + 2 - v`, `v' = e + 2 - h` with
  `e = min (min h v) cost`, used by the RAM block program (all values stay in `ℕ`).
* `locD_eq_of_rec`: **uniqueness** — any table satisfying the DP recurrence and the boundary codes
  on an `r × c` region equals `locD` up to its corner value.
* `globalD u v i j = editDist (u.take i) (v.take j)` satisfies the recurrence (`globalD_rec`);
  hence block outputs equal global differences (`block_eq_global`) and the global differences are
  bounded (`globalD_bounded`).
-/

namespace MasekPaterson.WRAM

/-! ### The anchored block DP -/

/-- Block DP anchored at `locD 0 0 = 0`. -/
def locD (U V L T : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0, 0 => 0
  | 0, j + 1 => locD U V L T 0 j + ((T j : ℤ) - 1)
  | i + 1, 0 => locD U V L T i 0 + ((L i : ℤ) - 1)
  | i + 1, j + 1 =>
      min (min (locD U V L T i (j + 1) + 1) (locD U V L T (i + 1) j + 1))
        (locD U V L T i j + if U i = V j then 0 else 1)
termination_by i j => i + j

section Block

variable (U V L T : ℕ → ℕ)

@[simp] theorem locD_zero_zero : locD U V L T 0 0 = 0 := by rw [locD]

theorem locD_zero_succ (j : ℕ) :
    locD U V L T 0 (j + 1) = locD U V L T 0 j + ((T j : ℤ) - 1) := by rw [locD]

theorem locD_succ_zero (i : ℕ) :
    locD U V L T (i + 1) 0 = locD U V L T i 0 + ((L i : ℤ) - 1) := by rw [locD]

theorem locD_succ_succ (i j : ℕ) :
    locD U V L T (i + 1) (j + 1) =
      min (min (locD U V L T i (j + 1) + 1) (locD U V L T (i + 1) j + 1))
        (locD U V L T i j + if U i = V j then 0 else 1) := by rw [locD]

/-- Horizontal difference code at row `i` between columns `j` and `j + 1`. -/
def hcode (i j : ℕ) : ℕ := (locD U V L T i (j + 1) - locD U V L T i j + 1).toNat

/-- Vertical difference code at column `j` between rows `i` and `i + 1`. -/
def vcode (i j : ℕ) : ℕ := (locD U V L T (i + 1) j - locD U V L T i j + 1).toNat

/-- Substitution cost of cell `(i, j)`. -/
def cellCost (i j : ℕ) : ℕ := if U i = V j then 0 else 1

theorem hcode_zero (j : ℕ) : hcode U V L T 0 j = T j := by
  simp [hcode, locD_zero_succ]

theorem vcode_zero (i : ℕ) : vcode U V L T i 0 = L i := by
  simp [vcode, locD_succ_zero]

/-- Single-cell difference bound over `ℤ`. -/
theorem cell_bounded (D h v : ℤ) (c : ℤ) (hc : c = 0 ∨ c = 1) (hh : -1 ≤ h ∧ h ≤ 1)
    (hv : -1 ≤ v ∧ v ≤ 1) :
    let X := min (min (D + h + 1) (D + v + 1)) (D + c)
    (-1 ≤ X - (D + v) ∧ X - (D + v) ≤ 1) ∧ (-1 ≤ X - (D + h) ∧ X - (D + h) ≤ 1) := by
  intro X
  omega

/-- **Bounded differences** of the anchored block DP on an `r × c` block whose boundary codes are
at most `2`. -/
theorem locD_bounded {r c : ℕ} (hL : ∀ k < r, L k ≤ 2) (hT : ∀ k < c, T k ≤ 2) :
    ∀ n i j, i + j = n →
      (i ≤ r → j < c → -1 ≤ locD U V L T i (j + 1) - locD U V L T i j ∧
        locD U V L T i (j + 1) - locD U V L T i j ≤ 1) ∧
      (i < r → j ≤ c → -1 ≤ locD U V L T (i + 1) j - locD U V L T i j ∧
        locD U V L T (i + 1) j - locD U V L T i j ≤ 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i j hij
    constructor
    · intro hi hj
      cases i with
      | zero =>
          rw [locD_zero_succ]; have := hT j hj; omega
      | succ i =>
          obtain ⟨h1, -⟩ := ih (i + j) (by omega) i j rfl
          obtain ⟨-, h2⟩ := ih (i + j) (by omega) i j rfl
          have hh := h1 (by omega) hj
          have hv := h2 (by omega) (by omega)
          rw [locD_succ_succ]
          split_ifs <;> omega
    · intro hi hj
      cases j with
      | zero =>
          rw [locD_succ_zero]; have := hL i hi; omega
      | succ j =>
          obtain ⟨h1, -⟩ := ih (i + j) (by omega) i j rfl
          obtain ⟨-, h2⟩ := ih (i + j) (by omega) i j rfl
          have hh := h1 (by omega) (by omega)
          have hv := h2 hi (by omega)
          rw [locD_succ_succ]
          split_ifs <;> omega

theorem hcode_cast {r c : ℕ} (hL : ∀ k < r, L k ≤ 2) (hT : ∀ k < c, T k ≤ 2) {i j : ℕ}
    (hi : i ≤ r) (hj : j < c) :
    (hcode U V L T i j : ℤ) = locD U V L T i (j + 1) - locD U V L T i j + 1 ∧
      hcode U V L T i j ≤ 2 := by
  have := (locD_bounded U V L T hL hT (i + j) i j rfl).1 hi hj
  unfold hcode
  constructor <;> omega

theorem vcode_cast {r c : ℕ} (hL : ∀ k < r, L k ≤ 2) (hT : ∀ k < c, T k ≤ 2) {i j : ℕ}
    (hi : i < r) (hj : j ≤ c) :
    (vcode U V L T i j : ℤ) = locD U V L T (i + 1) j - locD U V L T i j + 1 ∧
      vcode U V L T i j ≤ 2 := by
  have := (locD_bounded U V L T hL hT (i + j) i j rfl).2 hi hj
  unfold vcode
  constructor <;> omega

/-- **Code-level cell recurrence** used by the RAM block program. -/
theorem cell_codes {r c : ℕ} (hL : ∀ k < r, L k ≤ 2) (hT : ∀ k < c, T k ≤ 2) {i j : ℕ}
    (hi : i < r) (hj : j < c) :
    let e := min (min (hcode U V L T i j) (vcode U V L T i j)) (cellCost U V i j)
    hcode U V L T (i + 1) j = e + 2 - vcode U V L T i j ∧
      vcode U V L T i (j + 1) = e + 2 - hcode U V L T i j := by
  intro e
  obtain ⟨hh, hh2⟩ := hcode_cast U V L T hL hT hi.le hj
  obtain ⟨hv, hv2⟩ := vcode_cast U V L T hL hT hi hj.le
  obtain ⟨hh', -⟩ := hcode_cast U V L T hL hT (show i + 1 ≤ r by omega) hj
  obtain ⟨hv', -⟩ := vcode_cast U V L T hL hT hi (show j + 1 ≤ c by omega)
  have hrec := locD_succ_succ U V L T i j
  have he : (e : ℤ) = min (min (hcode U V L T i j : ℤ) (vcode U V L T i j)) (cellCost U V i j) := by
    simp only [e]; omega
  unfold cellCost at he
  split_ifs at hrec he <;> omega

/-! ### Uniqueness of the DP table -/

/-- **Uniqueness**: a table `F` satisfying the DP recurrence and the boundary codes on an `r × c`
region agrees with `locD` up to its corner. -/
theorem locD_eq_of_rec {r c : ℕ} (F : ℕ → ℕ → ℤ)
    (hrec : ∀ i < r, ∀ j < c, F (i + 1) (j + 1) =
      min (min (F i (j + 1) + 1) (F (i + 1) j + 1)) (F i j + if U i = V j then 0 else 1))
    (hT : ∀ k < c, F 0 (k + 1) = F 0 k + ((T k : ℤ) - 1))
    (hL : ∀ k < r, F (k + 1) 0 = F k 0 + ((L k : ℤ) - 1)) :
    ∀ i ≤ r, ∀ j ≤ c, locD U V L T i j = F i j - F 0 0 := by
  intro i
  induction i with
  | zero =>
      intro _ j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          rw [locD_zero_succ, ih (by omega), hT j (by omega)]; ring
  | succ i ihi =>
      intro hi j
      induction j with
      | zero =>
          intro _
          rw [locD_succ_zero, ihi (by omega) 0 (by omega), hL i (by omega)]; ring
      | succ j ihj =>
          intro hj
          rw [locD_succ_succ, ihi (by omega) (j + 1) hj, ihi (by omega) j (by omega),
            ihj (by omega), hrec i (by omega) j (by omega)]
          split_ifs <;> omega

end Block

/-! ### The global table `globalD u v i j = editDist (u.take i) (v.take j)` -/

section Global

variable (u v : List ℕ)

/-- The global Wagner-Fischer table, as integers. -/
noncomputable def globalD (i j : ℕ) : ℤ := (editDist (u.take i) (v.take j) : ℤ)

theorem take_succ_eq {l : List ℕ} {i : ℕ} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l.getD i 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem globalD_rec {i j : ℕ} (hi : i < u.length) (hj : j < v.length) :
    globalD u v (i + 1) (j + 1) =
      min (min (globalD u v i (j + 1) + 1) (globalD u v (i + 1) j + 1))
        (globalD u v i j + if u.getD i 0 = v.getD j 0 then 0 else 1) := by
  unfold globalD
  rw [take_succ_eq hi, take_succ_eq hj, editDist_append_singleton]
  split_ifs <;> omega

theorem globalD_zero_succ {k : ℕ} (hk : k < v.length) :
    globalD u v 0 (k + 1) = globalD u v 0 k + ((2 : ℕ) - 1 : ℤ) := by
  unfold globalD
  simp only [List.take_zero, editDist_nil_left, List.length_take]
  push_cast
  omega

theorem globalD_succ_zero {k : ℕ} (hk : k < u.length) :
    globalD u v (k + 1) 0 = globalD u v k 0 + ((2 : ℕ) - 1 : ℤ) := by
  unfold globalD
  simp only [List.take_zero, editDist_nil_right, List.length_take]
  push_cast
  omega

/-- Row and column characters of the global table. -/
def gU (i : ℕ) : ℕ := u.getD i 0

/-- The global table is the anchored DP of the whole strings with `+1` boundaries. -/
theorem globalD_eq_locD {i j : ℕ} (hi : i ≤ u.length) (hj : j ≤ v.length) :
    globalD u v i j = locD (gU u) (gU v) (fun _ => 2) (fun _ => 2) i j := by
  have h := locD_eq_of_rec (gU u) (gU v) (fun _ => 2) (fun _ => 2) (globalD u v)
    (fun i hi j hj => globalD_rec u v hi hj)
    (fun k hk => globalD_zero_succ u v hk) (fun k hk => globalD_succ_zero u v hk) i hi j hj
  have h0 : globalD u v 0 0 = 0 := by simp [globalD]
  rw [h, h0, sub_zero]

/-- Global horizontal and vertical difference codes. -/
noncomputable def ghcode (i j : ℕ) : ℕ := (globalD u v i (j + 1) - globalD u v i j + 1).toNat
/-- Global vertical difference code. -/
noncomputable def gvcode (i j : ℕ) : ℕ := (globalD u v (i + 1) j - globalD u v i j + 1).toNat

theorem globalD_bounded {i j : ℕ} :
    (i ≤ u.length → j < v.length →
      -1 ≤ globalD u v i (j + 1) - globalD u v i j ∧
        globalD u v i (j + 1) - globalD u v i j ≤ 1) ∧
    (i < u.length → j ≤ v.length →
      -1 ≤ globalD u v (i + 1) j - globalD u v i j ∧
        globalD u v (i + 1) j - globalD u v i j ≤ 1) := by
  have hb := locD_bounded (gU u) (gU v) (fun _ => 2) (fun _ => 2)
    (r := u.length) (c := v.length) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (i + j) i j rfl
  constructor
  · intro hi hj
    rw [globalD_eq_locD u v hi (by omega), globalD_eq_locD u v hi hj.le]
    exact hb.1 hi hj
  · intro hi hj
    rw [globalD_eq_locD u v (by omega) hj, globalD_eq_locD u v hi.le hj]
    exact hb.2 hi hj

theorem ghcode_cast {i j : ℕ} (hi : i ≤ u.length) (hj : j < v.length) :
    (ghcode u v i j : ℤ) = globalD u v i (j + 1) - globalD u v i j + 1 ∧ ghcode u v i j ≤ 2 := by
  have := (globalD_bounded u v).1 hi hj
  unfold ghcode; constructor <;> omega

theorem gvcode_cast {i j : ℕ} (hi : i < u.length) (hj : j ≤ v.length) :
    (gvcode u v i j : ℤ) = globalD u v (i + 1) j - globalD u v i j + 1 ∧ gvcode u v i j ≤ 2 := by
  have := (globalD_bounded u v).2 hi hj
  unfold gvcode; constructor <;> omega

/-- **Block outputs are global differences.** For a block with top-left corner `(R0, C0)` inside
the table and functions `U L V T` that agree, on the block's index ranges, with the global
characters and the global boundary codes, the anchored block DP is the global table shifted by its
corner value; hence its output codes are the global difference codes. -/
theorem block_eq_global {R0 C0 r c : ℕ} (hr : R0 + r ≤ u.length) (hc : C0 + c ≤ v.length)
    {U L V T : ℕ → ℕ}
    (hU : ∀ k < r, U k = u.getD (R0 + k) 0) (hV : ∀ k < c, V k = v.getD (C0 + k) 0)
    (hL : ∀ k < r, L k = gvcode u v (R0 + k) C0) (hT : ∀ k < c, T k = ghcode u v R0 (C0 + k)) :
    (∀ k < c, hcode U V L T r k = ghcode u v (R0 + r) (C0 + k)) ∧
      (∀ k < r, vcode U V L T k c = gvcode u v (R0 + k) (C0 + c)) := by
  have key := locD_eq_of_rec U V L T (r := r) (c := c) (fun i j => globalD u v (R0 + i) (C0 + j))
    (fun i hi j hj => by
      simp only [hU i hi, hV j hj]
      have := globalD_rec u v (i := R0 + i) (j := C0 + j) (by omega) (by omega)
      simpa [Nat.add_assoc] using this)
    (fun k hk => by
      rw [hT k hk, (ghcode_cast u v (by omega) (by omega)).1]
      simp only [Nat.add_assoc, Nat.add_zero]; ring_nf)
    (fun k hk => by
      rw [hL k hk, (gvcode_cast u v (by omega) (by omega)).1]
      simp only [Nat.add_assoc, Nat.add_zero]; ring_nf)
  constructor
  · intro k hk
    unfold hcode ghcode
    rw [key r le_rfl (k + 1) (by omega), key r le_rfl k hk.le]
    congr 1
    simp only [Nat.add_assoc]; ring
  · intro k hk
    unfold vcode gvcode
    rw [key (k + 1) (by omega) c le_rfl, key k hk.le c le_rfl]
    congr 1
    simp only [Nat.add_assoc]; ring

/-- Sum of the bottom-row codes recovers the edit distance: `m + Σ_{j<k} code = D(m, k) + k`. -/
theorem globalD_row_sum {k : ℕ} (hk : k < v.length) :
    globalD u v u.length (k + 1) + (k + 1 : ℕ) =
      (globalD u v u.length k + k) + ghcode u v u.length k := by
  rw [(ghcode_cast u v le_rfl hk).1]; push_cast; ring

theorem globalD_length_zero : globalD u v u.length 0 = u.length := by
  simp [globalD]

theorem globalD_full : globalD u v u.length v.length = editDist u v := by
  simp [globalD]

end Global

end MasekPaterson.WRAM
