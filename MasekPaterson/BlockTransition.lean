/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WagnerFischer
import Mathlib.Data.Fintype.Basic

/-!
# Masek-Paterson Block State-Transition & Translation Invariance

This module establishes the core mathematical foundation of the Masek-Paterson ("Four-Russians")
algorithm on `r × c` dynamic programming subgrids:

1. **Finite Step Differences (`StepDiff`)**: Adjacent horizontal and vertical entries in any DP
   subgrid with valid boundaries differ by `-1`, `0`, or `+1`. We package these three steps into
   `StepDiff` and register `Fintype StepDiff` with `Fintype.card StepDiff = 3`.
2. **Subgrid Translation Invariance**: Over `ℤ`, shifting the top-left corner and the top/left
   boundaries of an `r × c` subgrid by `+ k` shifts **every** cell of the subgrid (and therefore
   its bottom and right boundaries) by `+ k`.
3. **Zero-Anchored Block Transition (`blockStep`)**: Because output differences `(x + k) - (y + k)`
   cancel `k`, the output bottom and right `StepDiff` vectors depend **strictly** on the local
   substrings `(uBlk, vBlk)` and input `(leftDiffs, topDiffs)`, anchored at `0`.

## Main Definitions

* `MasekPaterson.StepDiff`: Three-element type `{-1, 0, +1}` with `Fintype` (`card = 3`).
* `MasekPaterson.prefixSums` / `MasekPaterson.adjDiffs`: Encoding/decoding between boundary values
  and `StepDiff` vectors.
* `MasekPaterson.evalSubgrid` / `MasekPaterson.evalSubgridTable`: `ℤ`-valued DP evaluation on
  arbitrary `r × c` subgrids.
* `MasekPaterson.blockStep`: Zero-anchored Four-Russians block state-transition operator.

## Main Results

* `card_stepDiff`: `Fintype.card StepDiff = 3`.
* `evalSubgrid_boundedSteps`: Adjacent DP differences lie in `{-1, 0, 1}`.
* `evalSubgridTable_add_const` & `evalSubgrid_add_const`: Translation invariance by `+ k` on all
  cells and boundaries of an `r × c` subgrid.
* `evalSubgrid_eq_blockStep`: Exact reconstruction of shifted subgrid boundaries from zero-anchored
  `blockStep` output.
* `evalSubgrid_append_cols` & `evalSubgrid_append_rows`: Horizontal and vertical subgrid tiling
  identities.
-/

namespace MasekPaterson

/-! ### Helper Lemma on `List.getLastD` -/

@[simp]
theorem getLastD_cons {β : Type*} (d₀ x : β) (xs : List β) :
    (x :: xs).getLastD d₀ = xs.getLastD x := by
  cases xs <;> rfl

@[simp]
theorem getLast?_getD_cons {β : Type*} (d₀ x : β) (xs : List β) :
    (x :: xs).getLast?.getD d₀ = xs.getLast?.getD x := by
  cases xs <;> rfl

theorem getLastD_map {β γ : Type*} (f : β → γ) (d₀ : β) (xs : List β) :
    (xs.map f).getLastD (f d₀) = f (xs.getLastD d₀) := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons x xs ih => rw [getLastD_cons, List.map_cons, getLastD_cons, ih]

theorem getLastD_append {β : Type*} (d₀ : β) (xs ys : List β) :
    (xs ++ ys).getLastD d₀ = ys.getLastD (xs.getLastD d₀) := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, getLastD_cons, getLastD_cons, ih]

/-! ### Finite Type `StepDiff` (`{-1, 0, +1}`) -/

/-- Adjacent difference between neighboring cells in a Levenshtein DP table: `-1`, `0`, or `+1`. -/
inductive StepDiff : Type where
  | negOne : StepDiff
  | zero   : StepDiff
  | posOne : StepDiff
  deriving DecidableEq, Repr, Inhabited

namespace StepDiff

instance : Fintype StepDiff where
  elems := {.negOne, .zero, .posOne}
  complete x := by cases x <;> decide

/-- `StepDiff` has cardinality `3`. -/
@[simp]
theorem card_stepDiff : Fintype.card StepDiff = 3 := by decide

/-- Numerical value of a `StepDiff` in `ℤ` (`-1`, `0`, or `1`). -/
def toInt : StepDiff → ℤ
  | .negOne => -1
  | .zero   => 0
  | .posOne => 1

/-- Convert an integer in `{-1, 0, 1}` into `StepDiff` (clamping outside `[-1, 1]`). -/
def ofIntClamped (d : ℤ) : StepDiff :=
  if d ≤ -1 then .negOne else if d = 0 then .zero else .posOne

theorem toInt_bounded (s : StepDiff) : -1 ≤ s.toInt ∧ s.toInt ≤ 1 := by
  cases s <;> decide

theorem toInt_mem_set (s : StepDiff) : s.toInt ∈ ({-1, 0, 1} : Set ℤ) := by
  cases s <;> simp [toInt]

@[simp]
theorem ofIntClamped_toInt (s : StepDiff) : ofIntClamped s.toInt = s := by
  cases s <;> decide

@[simp]
theorem toInt_ofIntClamped {d : ℤ} (h : -1 ≤ d ∧ d ≤ 1) :
    (ofIntClamped d).toInt = d := by
  unfold ofIntClamped
  split_ifs <;> simp [toInt] <;> omega

end StepDiff

/-! ### Prefix Sums, Total Step Sums, and Adjacent Differences -/

/-- Predicate asserting that adjacent differences along `d₀ :: xs` all lie in `[-1, 1]`. -/
def BoundedSteps : ℤ → List ℤ → Prop
  | _, [] => True
  | d₀, x :: xs => (-1 ≤ x - d₀ ∧ x - d₀ ≤ 1) ∧ BoundedSteps x xs

/-- Reconstruct boundary values from starting anchor `d₀` and `StepDiff` increments. -/
def prefixSums (d₀ : ℤ) : List StepDiff → List ℤ
  | [] => []
  | s :: ss => (d₀ + s.toInt) :: prefixSums (d₀ + s.toInt) ss

/-- Total integer displacement across a `StepDiff` vector. -/
def sumSteps : List StepDiff → ℤ
  | [] => 0
  | s :: ss => s.toInt + sumSteps ss

/-- Extract adjacent `StepDiff`s along `d₀ :: xs`. -/
def adjDiffs (d₀ : ℤ) : List ℤ → List StepDiff
  | [] => []
  | x :: xs => StepDiff.ofIntClamped (x - d₀) :: adjDiffs x xs

@[simp]
theorem length_prefixSums (d₀ : ℤ) (ss : List StepDiff) :
    (prefixSums d₀ ss).length = ss.length := by
  induction ss generalizing d₀ with
  | nil => rfl
  | cons s ss ih => simp [prefixSums, ih]

@[simp]
theorem length_adjDiffs (d₀ : ℤ) (xs : List ℤ) :
    (adjDiffs d₀ xs).length = xs.length := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons x xs ih => simp [adjDiffs, ih]

@[simp]
theorem sumSteps_append (ss₁ ss₂ : List StepDiff) :
    sumSteps (ss₁ ++ ss₂) = sumSteps ss₁ + sumSteps ss₂ := by
  induction ss₁ with
  | nil => simp [sumSteps]
  | cons s ss₁ ih => simp [sumSteps, ih, add_assoc]

theorem prefixSums_add_const (d₀ k : ℤ) (ss : List StepDiff) :
    prefixSums (d₀ + k) ss = (prefixSums d₀ ss).map (· + k) := by
  induction ss generalizing d₀ with
  | nil => rfl
  | cons s ss ih =>
      have hshift : d₀ + k + s.toInt = d₀ + s.toInt + k := by omega
      simp [prefixSums, hshift, ih]

@[simp]
theorem getLastD_prefixSums (d₀ : ℤ) (ss : List StepDiff) :
    (prefixSums d₀ ss).getLastD d₀ = d₀ + sumSteps ss := by
  induction ss generalizing d₀ with
  | nil => simp [prefixSums, sumSteps]
  | cons s ss ih =>
      rw [prefixSums, getLastD_cons, ih, sumSteps, add_assoc]

theorem prefixSums_append (d₀ : ℤ) (ss₁ ss₂ : List StepDiff) :
    prefixSums d₀ (ss₁ ++ ss₂) = prefixSums d₀ ss₁ ++ prefixSums (d₀ + sumSteps ss₁) ss₂ := by
  induction ss₁ generalizing d₀ with
  | nil => simp [prefixSums, sumSteps]
  | cons s ss₁ ih => simp [prefixSums, sumSteps, ih, add_assoc]

theorem boundedSteps_prefixSums (d₀ : ℤ) (ss : List StepDiff) :
    BoundedSteps d₀ (prefixSums d₀ ss) := by
  induction ss generalizing d₀ with
  | nil => trivial
  | cons s ss ih =>
      refine ⟨?_, ih (d₀ + s.toInt)⟩
      have hb := s.toInt_bounded
      omega

theorem adjDiffs_add_const (d₀ k : ℤ) (xs : List ℤ) :
    adjDiffs (d₀ + k) (xs.map (· + k)) = adjDiffs d₀ xs := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons x xs ih =>
      have hsub : x + k - (d₀ + k) = x - d₀ := by omega
      simp [adjDiffs, hsub, ih]

@[simp]
theorem adjDiffs_prefixSums (d₀ : ℤ) (ss : List StepDiff) :
    adjDiffs d₀ (prefixSums d₀ ss) = ss := by
  induction ss generalizing d₀ with
  | nil => rfl
  | cons s ss ih =>
      have hsub : d₀ + s.toInt - d₀ = s.toInt := by omega
      simp [prefixSums, adjDiffs, hsub, ih]

theorem prefixSums_adjDiffs {d₀ : ℤ} {xs : List ℤ} (h : BoundedSteps d₀ xs) :
    prefixSums d₀ (adjDiffs d₀ xs) = xs := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons x xs ih =>
      rcases h with ⟨hb, hrest⟩
      have hval : d₀ + (StepDiff.ofIntClamped (x - d₀)).toInt = x := by
        rw [StepDiff.toInt_ofIntClamped hb]; omega
      simp [adjDiffs, prefixSums, hval, ih hrest]

theorem adjDiffs_append (d₀ : ℤ) (xs ys : List ℤ) :
    adjDiffs d₀ (xs ++ ys) = adjDiffs d₀ xs ++ adjDiffs (xs.getLastD d₀) ys := by
  induction xs generalizing d₀ with
  | nil => rfl
  | cons x xs ih => simp [adjDiffs, ih]

/-! ### `ℤ`-Valued Subgrid DP & Bounded Adjacent Differences -/

section SubgridDP

variable {α : Type*} [DecidableEq α]

/-- Single-cell Wagner-Fischer transition over `ℤ` (supporting negative values in zero-anchored
subgrids while coinciding with `wfStep` on non-negative tables). -/
def dpStepInt (a b : α) (diag top left : ℤ) : ℤ :=
  min (min (top + 1) (left + 1)) (diag + (subCost a b : ℤ))

/-- Exact compatibility between `dpStepInt` (`ℤ`) and `wfStep` (`ℕ`). -/
theorem dpStepInt_natCast (a b : α) (diag top left : ℕ) :
    dpStepInt a b diag top left = (wfStep a b diag top left : ℤ) := by
  unfold dpStepInt wfStep
  omega

/-- **Single-Cell Adjacent Difference Bound**:
If the incoming top and left differences `(top - diag)` and `(left - diag)` lie in `[-1, 1]`,
then both outgoing differences `(cur - left)` and `(cur - top)` lie in `[-1, 1]`. -/
theorem dpStepInt_diff_bounded (a b : α) (diag top left : ℤ)
    (htop : -1 ≤ top - diag ∧ top - diag ≤ 1)
    (hleft : -1 ≤ left - diag ∧ left - diag ≤ 1) :
    (-1 ≤ dpStepInt a b diag top left - left ∧ dpStepInt a b diag top left - left ≤ 1) ∧
    (-1 ≤ dpStepInt a b diag top left - top ∧ dpStepInt a b diag top left - top ≤ 1) := by
  unfold dpStepInt
  have hcost : (subCost a b : ℤ) = 0 ∨ (subCost a b : ℤ) = 1 := by
    unfold subCost; split_ifs <;> omega
  omega

/-- **Single-Cell Translation Invariance**: shifting `diag`, `top`, `left` by `+ k` shifts the
cell output by `+ k`. -/
theorem dpStepInt_add_const (a b : α) (diag top left k : ℤ) :
    dpStepInt a b (diag + k) (top + k) (left + k) = dpStepInt a b diag top left + k := by
  unfold dpStepInt
  omega

/-- Scan one row `a : α` across `v : List α` over `ℤ`. -/
def scanRow (a : α) (diag left : ℤ) : List α → List ℤ → List ℤ
  | [], _ => []
  | _, [] => []
  | b :: bs, t :: ts =>
      let cur := dpStepInt a b diag t left
      cur :: scanRow a t cur bs ts

@[simp]
theorem length_scanRow (a : α) (diag left : ℤ) :
    ∀ (v : List α) (topRow : List ℤ),
      topRow.length = v.length → (scanRow a diag left v topRow).length = v.length
  | [], _, _ => rfl
  | _ :: bs, _ :: ts, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [scanRow, length_scanRow a _ _ bs ts h]

/-- Compatibility between `scanRow` (`ℤ`) and `wfScanRow` (`ℕ`). -/
theorem scanRow_natCast (a : α) (diag left : ℕ) :
    ∀ (v : List α) (topRow : List ℕ),
      scanRow a diag left v (topRow.map Nat.cast) = (wfScanRow a diag left v topRow).map Nat.cast
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, t :: ts => by
      simp [scanRow, wfScanRow, dpStepInt_natCast, scanRow_natCast a t _ bs ts]

/-- **Row Translation Invariance**: shifting `diag`, `left`, and `topRow` by `+ k` shifts the
entire output row by `+ k`. -/
theorem scanRow_add_const (a : α) (diag left k : ℤ) :
    ∀ (v : List α) (topRow : List ℤ),
      scanRow a (diag + k) (left + k) v (topRow.map (· + k)) =
        (scanRow a diag left v topRow).map (· + k)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, t :: ts => by
      simp [scanRow, dpStepInt_add_const, scanRow_add_const a t _ k bs ts]

/-- Horizontal decomposition of `scanRow` across `v₁ ++ v₂`. -/
theorem scanRow_append (a : α) (diag left : ℤ) :
    ∀ (v₁ v₂ : List α) (top₁ top₂ : List ℤ),
      top₁.length = v₁.length →
      scanRow a diag left (v₁ ++ v₂) (top₁ ++ top₂) =
        let bot₁ := scanRow a diag left v₁ top₁
        bot₁ ++ scanRow a (top₁.getLastD diag) (bot₁.getLastD left) v₂ top₂
  | [], v₂, [], top₂, _ => rfl
  | _ :: _, _, [], _, h => by simp at h
  | [], _, _ :: _, _, h => by simp at h
  | b :: bs, v₂, t :: ts, top₂, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [scanRow, scanRow_append a t _ bs v₂ ts top₂ h]

/-- `scanRow` preserves bounded horizontal differences and produces a bounded vertical difference
at the right endpoint. -/
theorem scanRow_boundedSteps (a : α) :
    ∀ (v : List α) (diag left : ℤ) (topRow : List ℤ),
      topRow.length = v.length →
      (-1 ≤ left - diag ∧ left - diag ≤ 1) →
      BoundedSteps diag topRow →
      BoundedSteps left (scanRow a diag left v topRow) ∧
        (-1 ≤ (scanRow a diag left v topRow).getLastD left - topRow.getLastD diag ∧
         (scanRow a diag left v topRow).getLastD left - topRow.getLastD diag ≤ 1)
  | [], diag, left, [], _, hleft, _ => ⟨trivial, hleft⟩
  | _ :: _, _, _, [], hlen, _, _ => by simp at hlen
  | b :: bs, diag, left, t :: ts, hlen, hleft, htop => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases htop with ⟨ht, hts⟩
      obtain ⟨hcur_left, hcur_top⟩ := dpStepInt_diff_bounded a b diag t left ht hleft
      obtain ⟨hbot_rest, hright_end⟩ :=
        scanRow_boundedSteps a bs t (dpStepInt a b diag t left) ts hlen hcur_top hts
      exact ⟨⟨hcur_left, hbot_rest⟩, by simpa [scanRow] using hright_end⟩

/-- Evaluate an `r × c` subgrid over `ℤ` given:
* `corner`: top-left value `D(0, 0)`,
* `u`: vertical substring of length `r`,
* `leftCol`: left boundary `[D(1, 0), ..., D(r, 0)]` of length `r`,
* `v`: horizontal substring of length `c`,
* `topRow`: top boundary `[D(0, 1), ..., D(0, c)]` of length `c`.

Returns `(botRow, rightCol)` where:
* `botRow = [D(r, 1), ..., D(r, c)]` (bottom boundary excluding `D(r, 0)`),
* `rightCol = [D(1, c), ..., D(r, c)]` (right boundary excluding `D(0, c)`). -/
def evalSubgrid (corner : ℤ) :
    List α → List ℤ → List α → List ℤ → List ℤ × List ℤ
  | [], _, _, topRow => (topRow, [])
  | _ :: _, [], _, topRow => (topRow, [])
  | a :: us, l :: ls, v, topRow =>
      let row := scanRow a corner l v topRow
      let rVal := row.getLastD l
      let res := evalSubgrid l us ls v row
      (res.1, rVal :: res.2)

/-- Full cell-by-cell `(r + 1) × (c + 1)` subgrid table (each row starts with its left-column
entry followed by the `c` interior/top entries). -/
def evalSubgridTable (corner : ℤ) :
    List α → List ℤ → List α → List ℤ → List (List ℤ)
  | [], _, _, topRow => [corner :: topRow]
  | _ :: _, [], _, topRow => [corner :: topRow]
  | a :: us, l :: ls, v, topRow =>
      let row := scanRow a corner l v topRow
      (corner :: topRow) :: evalSubgridTable l us ls v row

/-- **Full-Table Subgrid Translation Invariance**:
Shifting the corner, left boundary, and top boundary of an `r × c` subgrid by `+ k` shifts
**every cell** of the `(r + 1) × (c + 1)` table by `+ k`. -/
theorem evalSubgridTable_add_const (corner k : ℤ) :
    ∀ (u : List α) (leftCol : List ℤ) (v : List α) (topRow : List ℤ),
      evalSubgridTable (corner + k) u (leftCol.map (· + k)) v (topRow.map (· + k)) =
        (evalSubgridTable corner u leftCol v topRow).map (fun r => r.map (· + k))
  | [], _, _, topRow => rfl
  | _ :: _, [], _, topRow => rfl
  | a :: us, l :: ls, v, topRow => by
      simp [evalSubgridTable, scanRow_add_const, evalSubgridTable_add_const l k us ls v]

/-- **Boundary Subgrid Translation Invariance**:
Shifting input top/left boundaries by `+ k` shifts both output bottom and right boundaries by `+ k`. -/
theorem evalSubgrid_add_const (corner k : ℤ) :
    ∀ (u : List α) (leftCol : List ℤ) (v : List α) (topRow : List ℤ),
      evalSubgrid (corner + k) u (leftCol.map (· + k)) v (topRow.map (· + k)) =
        ((evalSubgrid corner u leftCol v topRow).1.map (· + k),
         (evalSubgrid corner u leftCol v topRow).2.map (· + k))
  | [], _, _, topRow => rfl
  | _ :: _, [], _, topRow => rfl
  | a :: us, l :: ls, v, topRow => by
      simp [evalSubgrid, scanRow_add_const, evalSubgrid_add_const l k us ls v]

theorem length_evalSubgrid (corner : ℤ) :
    ∀ (u : List α) (leftCol : List ℤ) (v : List α) (topRow : List ℤ),
      leftCol.length = u.length →
      topRow.length = v.length →
      (evalSubgrid corner u leftCol v topRow).1.length = v.length ∧
        (evalSubgrid corner u leftCol v topRow).2.length = u.length
  | [], [], _, topRow, _, htop => ⟨htop, rfl⟩
  | _ :: _, [], _, _, hleft, _ => by simp at hleft
  | [], _ :: _, _, _, hleft, _ => by simp at hleft
  | a :: us, l :: ls, v, topRow, hleft, htop => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hleft
      have hrow := length_scanRow a corner l v topRow htop
      obtain ⟨hb, hr⟩ := length_evalSubgrid l us ls v (scanRow a corner l v topRow) hleft hrow
      exact ⟨hb, by simp [evalSubgrid, hr]⟩

/-- **Subgrid Adjacent Difference Bound**:
If input top and left boundaries have adjacent differences in `{-1, 0, 1}`, then so do the
output bottom and right boundaries. -/
theorem evalSubgrid_boundedSteps :
    ∀ (u : List α) (corner : ℤ) (leftCol : List ℤ) (v : List α) (topRow : List ℤ),
      leftCol.length = u.length →
      topRow.length = v.length →
      BoundedSteps corner leftCol →
      BoundedSteps corner topRow →
      BoundedSteps (leftCol.getLastD corner) (evalSubgrid corner u leftCol v topRow).1 ∧
        BoundedSteps (topRow.getLastD corner) (evalSubgrid corner u leftCol v topRow).2
  | [], corner, [], _, topRow, _, _, _, htop => ⟨htop, trivial⟩
  | _ :: _, _, [], _, _, hleft, _, _, _ => by simp at hleft
  | [], _, _ :: _, _, _, hleft, _, _, _ => by simp at hleft
  | a :: us, corner, l :: ls, v, topRow, hleft, htop, hbLeft, hbTop => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hleft
      rcases hbLeft with ⟨hl, hls⟩
      obtain ⟨hbRow, hrStep⟩ := scanRow_boundedSteps a v corner l topRow htop hl hbTop
      have hlenRow := length_scanRow a corner l v topRow htop
      obtain ⟨hbBot, hbRightRest⟩ :=
        evalSubgrid_boundedSteps us l ls v (scanRow a corner l v topRow) hleft hlenRow hls hbRow
      refine ⟨by simpa [evalSubgrid] using hbBot, ?_⟩
      exact ⟨hrStep, hbRightRest⟩

/-! ### Subgrid Decomposition (Horizontal and Vertical Tiling) -/

/-- **Vertical Subgrid Decomposition**: evaluating `(u₁ ++ u₂) × v` equals evaluating `u₁ × v`
and feeding its bottom boundary as the top boundary of `u₂ × v`. -/
theorem evalSubgrid_append_rows :
    ∀ (u₁ u₂ : List α) (corner : ℤ) (left₁ left₂ : List ℤ) (v : List α) (topRow : List ℤ),
      left₁.length = u₁.length →
      evalSubgrid corner (u₁ ++ u₂) (left₁ ++ left₂) v topRow =
        let res₁ := evalSubgrid corner u₁ left₁ v topRow
        let res₂ := evalSubgrid (left₁.getLastD corner) u₂ left₂ v res₁.1
        (res₂.1, res₁.2 ++ res₂.2)
  | [], u₂, corner, [], left₂, v, topRow, _ => rfl
  | _ :: _, _, _, [], _, _, _, h => by simp at h
  | [], _, _, _ :: _, _, _, _, h => by simp at h
  | a :: us, u₂, corner, l :: ls, left₂, v, topRow, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [evalSubgrid, evalSubgrid_append_rows us u₂ l ls left₂ v _ h]

/-- **Horizontal Subgrid Decomposition**: evaluating `u × (v₁ ++ v₂)` equals evaluating `u × v₁`
and feeding its right boundary as the left boundary of `u × v₂`. -/
theorem evalSubgrid_append_cols :
    ∀ (u : List α) (corner : ℤ) (leftCol : List ℤ) (v₁ v₂ : List α) (top₁ top₂ : List ℤ),
      leftCol.length = u.length →
      top₁.length = v₁.length →
      evalSubgrid corner u leftCol (v₁ ++ v₂) (top₁ ++ top₂) =
        let res₁ := evalSubgrid corner u leftCol v₁ top₁
        let res₂ := evalSubgrid (top₁.getLastD corner) u res₁.2 v₂ top₂
        (res₁.1 ++ res₂.1, res₂.2)
  | [], _, [], _, _, _, _, _, _ => rfl
  | _ :: _, _, [], _, _, _, _, hleft, _ => by simp at hleft
  | [], _, _ :: _, _, _, _, _, hleft, _ => by simp at hleft
  | a :: us, corner, l :: ls, v₁, v₂, top₁, top₂, hleft, htop₁ => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hleft
      have hrow_split := scanRow_append a corner l v₁ v₂ top₁ top₂ htop₁
      have hlen_row₁ := length_scanRow a corner l v₁ top₁ htop₁
      let row₁ := scanRow a corner l v₁ top₁
      let row₂ := scanRow a (top₁.getLastD corner) (row₁.getLastD l) v₂ top₂
      have hlast : (row₁ ++ row₂).getLastD l = row₂.getLastD (row₁.getLastD l) :=
        getLastD_append l row₁ row₂
      have ih := evalSubgrid_append_cols us l ls v₁ v₂ row₁ row₂ hleft hlen_row₁
      simp only [evalSubgrid, hrow_split]
      change (let res := evalSubgrid l us ls (v₁ ++ v₂) (row₁ ++ row₂)
              (res.1, (row₁ ++ row₂).getLastD l :: res.2)) = _
      rw [hlast, ih]

/-! ### Zero-Anchored Block Lookup Operator (`blockStep`) -/

/-- **Zero-Anchored Masek-Paterson Block Transition (`blockStep`)**:
Maps local block substrings `(uBlk, vBlk)` and incoming `(leftDiffs, topDiffs)` vectors directly
to outgoing `(botDiffs, rightDiffs)` vectors by anchoring the top-left corner at `0`.

Because `uBlk`, `vBlk`, `leftDiffs`, and `topDiffs` range over a finite domain of size
`|Σ|^r · |Σ|^c · 3^r · 3^c` for `r, c ≤ t`, this pure function is the exact Four-Russians
lookup-table operator. -/
def blockStep (uBlk : List α) (leftDiffs : List StepDiff)
    (vBlk : List α) (topDiffs : List StepDiff) : List StepDiff × List StepDiff :=
  let leftZero := prefixSums 0 leftDiffs
  let topZero  := prefixSums 0 topDiffs
  let res      := evalSubgrid 0 uBlk leftZero vBlk topZero
  (adjDiffs (leftZero.getLastD 0) res.1, adjDiffs (topZero.getLastD 0) res.2)

theorem length_blockStep (uBlk : List α) (leftDiffs : List StepDiff)
    (vBlk : List α) (topDiffs : List StepDiff)
    (hleft : leftDiffs.length = uBlk.length)
    (htop : topDiffs.length = vBlk.length) :
    (blockStep uBlk leftDiffs vBlk topDiffs).1.length = vBlk.length ∧
      (blockStep uBlk leftDiffs vBlk topDiffs).2.length = uBlk.length := by
  have hl : (prefixSums 0 leftDiffs).length = uBlk.length := by simp [hleft]
  have ht : (prefixSums 0 topDiffs).length = vBlk.length := by simp [htop]
  obtain ⟨hb, hr⟩ := length_evalSubgrid 0 uBlk (prefixSums 0 leftDiffs) vBlk
    (prefixSums 0 topDiffs) hl ht
  simp [blockStep, hb, hr]

/-- **Masek-Paterson Block State-Transition Theorem**:
Evaluating ANY `r × c` subgrid anchored at an arbitrary integer `corner : ℤ` with `StepDiff`
boundaries `(leftDiffs, topDiffs)` reconstructs its exact output bottom and right boundaries
purely from the `corner`-independent zero-anchored lookup `blockStep`. -/
theorem evalSubgrid_eq_blockStep (corner : ℤ)
    (uBlk : List α) (leftDiffs : List StepDiff)
    (vBlk : List α) (topDiffs : List StepDiff)
    (hleft : leftDiffs.length = uBlk.length)
    (htop : topDiffs.length = vBlk.length) :
    evalSubgrid corner uBlk (prefixSums corner leftDiffs) vBlk (prefixSums corner topDiffs) =
      (prefixSums (corner + sumSteps leftDiffs) (blockStep uBlk leftDiffs vBlk topDiffs).1,
       prefixSums (corner + sumSteps topDiffs) (blockStep uBlk leftDiffs vBlk topDiffs).2) := by
  have hcorner : corner = 0 + corner := by omega
  conv_lhs => rw [hcorner, prefixSums_add_const, prefixSums_add_const]
  rw [evalSubgrid_add_const]
  have hl0 : (prefixSums 0 leftDiffs).length = uBlk.length := by simp [hleft]
  have ht0 : (prefixSums 0 topDiffs).length = vBlk.length := by simp [htop]
  obtain ⟨hbBot0, hbRight0⟩ := evalSubgrid_boundedSteps uBlk 0 (prefixSums 0 leftDiffs)
    vBlk (prefixSums 0 topDiffs) hl0 ht0
    (boundedSteps_prefixSums 0 leftDiffs) (boundedSteps_prefixSums 0 topDiffs)
  have hrecBot := prefixSums_adjDiffs hbBot0
  have hrecRight := prefixSums_adjDiffs hbRight0
  have hsumL : corner + sumSteps leftDiffs = (prefixSums 0 leftDiffs).getLastD 0 + corner := by
    rw [getLastD_prefixSums]; omega
  have hsumT : corner + sumSteps topDiffs = (prefixSums 0 topDiffs).getLastD 0 + corner := by
    rw [getLastD_prefixSums]; omega
  rw [hsumL, hsumT, prefixSums_add_const, prefixSums_add_const]
  simp only [blockStep, hrecBot, hrecRight]

/-! ### Bridge Between `WagnerFischer` (`ℕ`) and Global `evalSubgrid` (`ℤ`) -/

omit [DecidableEq α] in
/-- `prefixSums d₀ (replicate n .posOne)` generates `[d₀ + 1, d₀ + 2, ..., d₀ + n]`. -/
theorem prefixSums_replicate_posOne :
    ∀ (n : ℕ) (d₀ : ℤ),
      prefixSums d₀ (List.replicate n StepDiff.posOne) =
        (List.range n).map (fun i : ℕ => d₀ + (i : ℤ) + 1)
  | 0, _ => rfl
  | n + 1, d₀ => by
      rw [List.replicate_succ, prefixSums, StepDiff.toInt]
      rw [prefixSums_replicate_posOne n (d₀ + 1), List.range_succ_eq_map]
      rw [List.map_cons, List.map_map]
      congr 1
      · omega
      · apply List.map_congr_left
        intro i _
        dsimp
        omega

/-- Evaluating `evalSubgrid` from row `d₀` with `fullRow = d₀ :: topRow` matches folding
`wfNextFullRow` in `WagnerFischer`. -/
theorem evalSubgrid_eq_foldl_wfNextFullRow :
    ∀ (u : List α) (d₀ : ℕ) (v : List α) (topRow : List ℕ),
      ((d₀ + u.length : ℕ) : ℤ) :: (evalSubgrid (d₀ : ℤ) u
        (prefixSums (d₀ : ℤ) (List.replicate u.length StepDiff.posOne))
        v (topRow.map Nat.cast)).1 =
        (u.foldl (fun r a => wfNextFullRow a v r) (d₀ :: topRow)).map Nat.cast
  | [], d₀, v, topRow => by simp [evalSubgrid]
  | a :: us, d₀, v, topRow => by
      simp only [List.length_cons, List.replicate_succ, prefixSums, StepDiff.toInt,
                 evalSubgrid, List.foldl_cons, wfNextFullRow]
      have hd : (d₀ : ℤ) + 1 = ((d₀ + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hd, scanRow_natCast]
      have hlen : d₀ + (us.length + 1) = (d₀ + 1) + us.length := by omega
      rw [hlen]
      exact evalSubgrid_eq_foldl_wfNextFullRow us (d₀ + 1) v (wfScanRow a d₀ (d₀ + 1) v topRow)

/-- Global `(u.length) × (v.length)` `evalSubgrid` reproduces `wfFinalRow u v` cast to `ℤ`. -/
theorem global_evalSubgrid_eq_wfFinalRow (u v : List α) :
    (u.length : ℤ) :: (evalSubgrid 0 u
      (prefixSums 0 (List.replicate u.length StepDiff.posOne))
      v (prefixSums 0 (List.replicate v.length StepDiff.posOne))).1 =
      (wfFinalRow u v).map Nat.cast := by
  have htop : prefixSums 0 (List.replicate v.length StepDiff.posOne) =
      ((List.range v.length).map (· + 1)).map Nat.cast := by
    rw [prefixSums_replicate_posOne, List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp
    omega
  have hinit : wfInitFullRow v = 0 :: (List.range v.length).map (· + 1) := by
    simp [wfInitFullRow, List.range_succ_eq_map]
  rw [htop, wfFinalRow, hinit]
  simpa using evalSubgrid_eq_foldl_wfNextFullRow u 0 v ((List.range v.length).map (· + 1))

/-- Global bottom-right cell of `evalSubgrid` equals `(wagnerFischer u v : ℤ)`. -/
theorem global_evalSubgrid_last_eq_wagnerFischer (u v : List α) :
    (evalSubgrid 0 u
      (prefixSums 0 (List.replicate u.length StepDiff.posOne))
      v (prefixSums 0 (List.replicate v.length StepDiff.posOne))).1.getLastD (u.length : ℤ) =
      (wagnerFischer u v : ℤ) := by
  have hrow := congrArg (fun xs : List ℤ => xs.getLastD ((0 : ℕ) : ℤ))
    (global_evalSubgrid_eq_wfFinalRow u v)
  simp only [getLastD_cons, getLastD_map Nat.cast] at hrow
  exact hrow

end SubgridDP

end MasekPaterson
