/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.EditTrace

/-!
# Wagner-Fischer 2D Dynamic Programming Recurrence & Equivalence

This module defines the computable 2D Wagner-Fischer dynamic programming algorithm for
unit-cost Levenshtein edit distance and proves its exact equivalence with the declarative
minimum edit-trace specification `editDist`:

`theorem wagnerFischer_eq_editDist (u v : List α) : wagnerFischer u v = editDist u v`

## Main Definitions

* `MasekPaterson.subCost a b`: Substitution cost (`0` if `a = b`, `1` otherwise).
* `MasekPaterson.wfStep a b diag top left`: Single-cell Wagner-Fischer transition over `ℕ`.
* `MasekPaterson.wfScanRow`: Computable row transition scanning one character of `u` across `v`.
* `MasekPaterson.wfTable`: Full `(u.length + 1) × (v.length + 1)` DP table (all rows).
* `MasekPaterson.wagnerFischer u v`: Computable Wagner-Fischer edit distance.

## Main Results

* `MasekPaterson.wagnerFischer_eq_editDist`: `wagnerFischer u v = editDist u v`.
-/

namespace MasekPaterson

section ComputableDP

variable {α : Type*} [DecidableEq α]

/-- Elementary character substitution cost: `0` on match, `1` on mismatch. -/
def subCost (a b : α) : ℕ :=
  if a = b then 0 else 1

@[simp]
theorem subCost_eq_ite (a b : α) : subCost a b = if a = b then 0 else 1 := rfl

@[simp]
theorem subCost_self (a : α) : subCost a a = 0 := by simp [subCost]

theorem subCost_le_one (a b : α) : subCost a b ≤ 1 := by
  unfold subCost; split_ifs <;> omega

/-- Single-cell Wagner-Fischer recurrence over `ℕ`:
`min (min (top + 1) (left + 1)) (diag + subCost a b)`. -/
def wfStep (a b : α) (diag top left : ℕ) : ℕ :=
  min (min (top + 1) (left + 1)) (diag + subCost a b)

/-- Scan a single row for character `a : α` across `v : List α`, given `diag` (`D(i, j)`),
`left` (`D(i+1, j)`), and `topRow` (`[D(i, j+1), ..., D(i, n)]`).
Returns `[D(i+1, j+1), ..., D(i+1, n)]`. -/
def wfScanRow (a : α) (diag left : ℕ) : List α → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | b :: bs, t :: ts =>
      let cur := wfStep a b diag t left
      cur :: wfScanRow a t cur bs ts

@[simp]
theorem length_wfScanRow (a : α) (diag left : ℕ) :
    ∀ (v : List α) (topRow : List ℕ),
      topRow.length = v.length → (wfScanRow a diag left v topRow).length = v.length
  | [], _, _ => rfl
  | _ :: bs, _ :: ts, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [wfScanRow, length_wfScanRow a _ _ bs ts h]

/-- Advance a full DP row `fullRow = [D(i, 0), D(i, 1), ..., D(i, n)]` by one character `a : α`
to obtain `[D(i+1, 0), D(i+1, 1), ..., D(i+1, n)]`. -/
def wfNextFullRow (a : α) (v : List α) : List ℕ → List ℕ
  | [] => []
  | d₀ :: topRow => (d₀ + 1) :: wfScanRow a d₀ (d₀ + 1) v topRow

@[simp]
theorem length_wfNextFullRow (a : α) (v : List α) (fullRow : List ℕ)
    (h : fullRow.length = v.length + 1) :
    (wfNextFullRow a v fullRow).length = v.length + 1 := by
  cases fullRow with
  | nil => simp at h
  | cons d₀ topRow =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [wfNextFullRow, length_wfScanRow _ _ _ _ _ h]

/-- Initial row `i = 0` of the Wagner-Fischer table: `[0, 1, ..., v.length]`. -/
def wfInitFullRow (v : List α) : List ℕ :=
  List.range (v.length + 1)

omit [DecidableEq α] in
@[simp]
theorem length_wfInitFullRow (v : List α) :
    (wfInitFullRow v).length = v.length + 1 := by
  simp [wfInitFullRow]

/-- Iterate `wfNextFullRow` across all characters of `u`, producing the final DP row
`[D(m, 0), D(m, 1), ..., D(m, n)]`. -/
def wfFinalRow (u v : List α) : List ℕ :=
  u.foldl (fun row a => wfNextFullRow a v row) (wfInitFullRow v)

/-- Full 2D Wagner-Fischer DP table (`u.length + 1` rows, each of length `v.length + 1`). -/
def wfTable (u v : List α) : List (List ℕ) :=
  let rec go : List α → List ℕ → List (List ℕ)
    | [], row => [row]
    | a :: us, row => row :: go us (wfNextFullRow a v row)
  go u (wfInitFullRow v)

/-- Computable 2D Wagner-Fischer edit distance between `u` and `v`, extracted from the
bottom-right cell `D(u.length, v.length)` of the DP table. -/
def wagnerFischer (u v : List α) : ℕ :=
  (wfFinalRow u v).getLastD 0

/-! ### Correctness Proof (`wagnerFischer_eq_editDist`) -/

/-- Auxiliary lemma: `wfScanRow` preserves the prefix edit-distance invariant across all columns
of a suffix `v₂` when `v = v₁ ++ v₂`. -/
private theorem wfScanRow_spec (u₀ : List α) (a : α) :
    ∀ (v₁ v₂ : List α) (diag left : ℕ) (topRow : List ℕ)
      (hlen : topRow.length = v₂.length),
      diag = editDist u₀ v₁ →
      left = editDist (u₀ ++ [a]) v₁ →
      (∀ k (hk : k < v₂.length),
        topRow[k]'(by omega) = editDist u₀ (v₁ ++ v₂.take (k + 1))) →
      ∀ k (hk : k < v₂.length),
        (wfScanRow a diag left v₂ topRow)[k]'(by
          rw [length_wfScanRow a diag left v₂ topRow hlen]; exact hk) =
          editDist (u₀ ++ [a]) (v₁ ++ v₂.take (k + 1))
  | v₁, [], _, _, _, _, _, _, _, k, hk => by simp at hk
  | v₁, b :: bs, diag, left, [], hlen, _, _, _, _, _ => by simp at hlen
  | v₁, b :: bs, diag, left, t :: ts, hlen, hdiag, hleft, htop, k, hk => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ht0 : t = editDist u₀ (v₁ ++ [b]) := by
        simpa using htop 0 (by simp)
      have hcur : wfStep a b diag t left = editDist (u₀ ++ [a]) (v₁ ++ [b]) := by
        rw [wfStep, hdiag, ht0, hleft, editDist_append_singleton, subCost]
      cases k with
      | zero =>
          simpa [wfScanRow] using hcur
      | succ k' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
          have htop' : ∀ m (hm : m < bs.length),
              ts[m]'(by omega) = editDist u₀ ((v₁ ++ [b]) ++ bs.take (m + 1)) := by
            intro m hm
            have := htop (m + 1) (by simp; omega)
            simpa [List.take_succ_cons, List.append_assoc] using this
          have ih := wfScanRow_spec u₀ a (v₁ ++ [b]) bs t (wfStep a b diag t left) ts
            hlen ht0 hcur htop' k' hk
          simpa [wfScanRow, List.take_succ_cons, List.append_assoc] using ih

/-- If `fullRow` holds `editDist u₀ (v.take j)` for every `j ≤ v.length`, then
`wfNextFullRow a v fullRow` holds `editDist (u₀ ++ [a]) (v.take j)` for every `j ≤ v.length`. -/
theorem wfNextFullRow_spec (u₀ : List α) (a : α) (v : List α) (fullRow : List ℕ)
    (hlen : fullRow.length = v.length + 1)
    (hspec : ∀ j (hj : j < v.length + 1), fullRow[j]'(by omega) = editDist u₀ (v.take j)) :
    ∀ j (hj : j < v.length + 1),
      (wfNextFullRow a v fullRow)[j]'(by rw [length_wfNextFullRow a v fullRow hlen]; exact hj) =
        editDist (u₀ ++ [a]) (v.take j) := by
  cases fullRow with
  | nil => simp at hlen
  | cons d₀ topRow =>
      have hlen' : topRow.length = v.length := by simp at hlen; exact hlen
      have hd₀ : d₀ = editDist u₀ [] := by simpa using hspec 0 (by omega)
      have hd₀' : d₀ + 1 = editDist (u₀ ++ [a]) [] := by
        rw [hd₀, editDist_nil_right, editDist_nil_right, List.length_append, List.length_singleton]
      intro j hj
      cases j with
      | zero =>
          simpa [wfNextFullRow] using hd₀'
      | succ k =>
          have hk : k < v.length := by omega
          have htop : ∀ m (hm : m < v.length),
              topRow[m]'(by omega) = editDist u₀ ([] ++ v.take (m + 1)) := by
            intro m hm
            simpa using hspec (m + 1) (by omega)
          have hrow := wfScanRow_spec u₀ a [] v d₀ (d₀ + 1) topRow hlen' hd₀ hd₀' htop k hk
          simpa [wfNextFullRow] using hrow

/-- Folding `wfNextFullRow` across any list `u₁` starting from a valid DP row for `u₀`
yields a valid DP row for `u₀ ++ u₁`. -/
private theorem foldl_wfNextFullRow_spec :
    ∀ (u₁ u₀ : List α) (v : List α) (row : List ℕ)
      (hlen : row.length = v.length + 1),
      (∀ j (hj : j < v.length + 1), row[j]'(by omega) = editDist u₀ (v.take j)) →
      let out := u₁.foldl (fun r a => wfNextFullRow a v r) row
      ∃ hout : out.length = v.length + 1,
        ∀ j (hj : j < v.length + 1), out[j]'(by omega) = editDist (u₀ ++ u₁) (v.take j)
  | [], u₀, v, row, hlen, hspec => by
      refine ⟨hlen, fun j hj => ?_⟩
      simpa using hspec j hj
  | a :: us, u₀, v, row, hlen, hspec => by
      simp only [List.foldl_cons]
      have hlen' := length_wfNextFullRow a v row hlen
      have hspec' := wfNextFullRow_spec u₀ a v row hlen hspec
      obtain ⟨hout, hfinal⟩ := foldl_wfNextFullRow_spec us (u₀ ++ [a]) v
        (wfNextFullRow a v row) hlen' hspec'
      refine ⟨hout, fun j hj => ?_⟩
      simpa [List.append_assoc] using hfinal j hj

/-- Every entry `j ≤ v.length` of `wfFinalRow u v` equals `editDist u (v.take j)`. -/
theorem wfFinalRow_spec (u v : List α) :
    ∃ hlen : (wfFinalRow u v).length = v.length + 1,
      ∀ j (hj : j < v.length + 1),
        (wfFinalRow u v)[j]'(by omega) = editDist u (v.take j) := by
  have hinit_len : (wfInitFullRow v).length = v.length + 1 := length_wfInitFullRow v
  have hinit_spec : ∀ j (hj : j < v.length + 1),
      (wfInitFullRow v)[j]'(by omega) = editDist ([] : List α) (v.take j) := by
    intro j hj
    simp [wfInitFullRow, editDist_nil_left, Nat.min_eq_left (Nat.le_of_lt_succ hj)]
  obtain ⟨hout, hfinal⟩ := foldl_wfNextFullRow_spec u [] v (wfInitFullRow v) hinit_len hinit_spec
  refine ⟨hout, fun j hj => ?_⟩
  simpa [wfFinalRow] using hfinal j hj

/-- **Wagner-Fischer Equivalence Theorem**:
The computable 2D dynamic programming recurrence `wagnerFischer u v` equals the declarative
minimum edit script cost `editDist u v`. -/
theorem wagnerFischer_eq_editDist (u v : List α) :
    wagnerFischer u v = editDist u v := by
  obtain ⟨hlen, hspec⟩ := wfFinalRow_spec u v
  unfold wagnerFischer
  cases hrow : wfFinalRow u v with
  | nil => simp [hrow] at hlen
  | cons x xs =>
      have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
      have hget : (x :: xs).getLastD 0 = (x :: xs).getLast hne := rfl
      rw [hget, List.getLast_eq_getElem hne]
      have hxs : xs.length = v.length := by simp [hrow] at hlen; exact hlen
      have hlast := hspec v.length (by omega)
      simpa [hrow, hxs, List.take_length] using hlast

end ComputableDP

end MasekPaterson
