/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.BlockTransition

/-!
# Masek-Paterson Tiled Evaluation & Main Equivalence Theorem

This module defines the computable tiled Masek-Paterson ("Four-Russians") algorithm
`masekPatersonDist t ht u v` for arbitrary positive block size `t > 0`, propagating state across
the tiled `(⌈m/t⌉ × ⌈n/t⌉)` block grid **exclusively** via the zero-anchored `blockStep` operator,
and proves its exact equivalence with the declarative unit-cost Levenshtein edit distance:

```lean
theorem masekPatersonDist_eq_editDist {α : Type*} [DecidableEq α] :
    ∀ (t : ℕ) (ht : 0 < t) (u v : List α),
      masekPatersonDist t ht u v = editDist u v
```

## Main Definitions

* `MasekPaterson.chunks t ht s`: Partitions `s : List α` into contiguous blocks of length `≤ t`.
* `MasekPaterson.stepBlockRow`: Propagates `StepDiff` vectors left-to-right across a row of blocks
  using only `blockStep`.
* `MasekPaterson.stepBlockGrid`: Propagates `StepDiff` vectors top-to-bottom across all block rows
  using only `stepBlockRow`.
* `MasekPaterson.masekPatersonDist t ht u v`: Computable tiled edit-distance evaluator.

## Main Results

* `blockStep_curl_zero`: Path-independence around any block boundary
  (`sumSteps leftDiffs + sumSteps botDiffs = sumSteps topDiffs + sumSteps rightDiffs`).
* `masekPatersonDist_eq_wagnerFischer`: `masekPatersonDist t ht u v = wagnerFischer u v`.
* `masekPatersonDist_eq_editDist`: `masekPatersonDist t ht u v = editDist u v`.
-/

namespace MasekPaterson

/-! ### String Partitioning into Blocks of Size `≤ t` -/

/-- Auxiliary structural recursion helper for `chunks`, bounded by fuel `≥ s.length`. -/
def chunksAux {α : Type*} (t : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs =>
      (x :: xs).take t :: chunksAux t fuel ((x :: xs).drop t)

/-- Split a list `s : List α` into contiguous non-empty blocks of length at most `t` (with the
final boundary block having length `1 ≤ r ≤ t` when `t ∤ s.length`). -/
def chunks {α : Type*} (t : ℕ) (_ht : 0 < t) (s : List α) : List (List α) :=
  chunksAux t s.length s

private theorem flatten_chunksAux {α : Type*} (t : ℕ) (ht : 0 < t) :
    ∀ (fuel : ℕ) (s : List α), s.length ≤ fuel → (chunksAux t fuel s).flatten = s
  | 0, s, h => by
      cases s with
      | nil => rfl
      | cons _ _ => simp at h
  | _ + 1, [], _ => rfl
  | fuel + 1, x :: xs, h => by
      have hdrop : ((x :: xs).drop t).length ≤ fuel := by
        simp only [List.length_drop, List.length_cons] at h ⊢
        omega
      simp only [chunksAux, List.flatten_cons, flatten_chunksAux t ht fuel _ hdrop,
                 List.take_append_drop]

@[simp]
theorem flatten_chunks {α : Type*} (t : ℕ) (ht : 0 < t) (s : List α) :
    (chunks t ht s).flatten = s :=
  flatten_chunksAux t ht s.length s le_rfl

private theorem length_mem_chunksAux_le {α : Type*} (t : ℕ) :
    ∀ (fuel : ℕ) (s : List α), ∀ blk ∈ chunksAux t fuel s, blk.length ≤ t
  | 0, _, _, h => by simp [chunksAux] at h
  | _ + 1, [], _, h => by simp [chunksAux] at h
  | fuel + 1, x :: xs, blk, h => by
      simp only [chunksAux, List.mem_cons] at h
      rcases h with rfl | hrest
      · exact List.length_take_le t (x :: xs)
      · exact length_mem_chunksAux_le t fuel _ blk hrest

theorem length_mem_chunks_le {α : Type*} (t : ℕ) (ht : 0 < t) (s : List α) :
    ∀ blk ∈ chunks t ht s, blk.length ≤ t :=
  length_mem_chunksAux_le t s.length s

/-! ### Subgrid Helper Identities (Empty Columns & Curl-Zero) -/

section BlockHelpers

variable {α : Type*} [DecidableEq α]

theorem evalSubgrid_nil_cols :
    ∀ (u : List α) (corner : ℤ) (leftCol : List ℤ),
      leftCol.length = u.length →
      evalSubgrid corner u leftCol ([] : List α) [] = ([], leftCol)
  | [], _, [], _ => rfl
  | _ :: _, _, [], h => by simp at h
  | [], _, _ :: _, h => by simp at h
  | a :: us, corner, l :: ls, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [evalSubgrid, scanRow, evalSubgrid_nil_cols us l ls h]

/-- Both boundary paths around `evalSubgrid` meet at the exact same bottom-right corner value. -/
theorem evalSubgrid_botRight_eq :
    ∀ (u : List α) (corner : ℤ) (leftCol : List ℤ) (v : List α) (topRow : List ℤ),
      leftCol.length = u.length →
      let res := evalSubgrid corner u leftCol v topRow
      res.1.getLastD (leftCol.getLastD corner) = res.2.getLastD (topRow.getLastD corner)
  | [], _, [], _, _, _ => rfl
  | _ :: _, _, [], _, _, h => by simp at h
  | [], _, _ :: _, _, _, h => by simp at h
  | a :: us, corner, l :: ls, v, topRow, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih := evalSubgrid_botRight_eq us l ls v (scanRow a corner l v topRow) h
      simpa [evalSubgrid] using ih

/-- **Discrete Curl-Zero Identity for `blockStep`**:
For any block, total displacement along `left + bottom` equals total displacement along `top + right`. -/
theorem blockStep_curl_zero (uBlk : List α) (leftDiffs : List StepDiff)
    (vBlk : List α) (topDiffs : List StepDiff)
    (hleft : leftDiffs.length = uBlk.length)
    (htop : topDiffs.length = vBlk.length) :
    let out := blockStep uBlk leftDiffs vBlk topDiffs
    sumSteps leftDiffs + sumSteps out.1 = sumSteps topDiffs + sumSteps out.2 := by
  have hl0 : (prefixSums 0 leftDiffs).length = uBlk.length := by simp [hleft]
  have hbr := evalSubgrid_botRight_eq uBlk 0 (prefixSums 0 leftDiffs) vBlk
    (prefixSums 0 topDiffs) hl0
  have heq := evalSubgrid_eq_blockStep 0 uBlk leftDiffs vBlk topDiffs hleft htop
  dsimp only at hbr
  rw [heq] at hbr
  simp only [zero_add, getLastD_prefixSums] at hbr
  exact hbr

end BlockHelpers

/-! ### Tiled Block-Grid Propagation Using ONLY `blockStep` -/

/-- Well-formedness predicate for a list of `(substring, StepDiff_vector)` block boundaries. -/
def ValidBlocks {α : Type*} (blks : List (List α × List StepDiff)) : Prop :=
  ∀ p ∈ blks, p.2.length = p.1.length

/-- Concatenate all block substrings in a list of block pairs. -/
def concatChars {α : Type*} (blks : List (List α × List StepDiff)) : List α :=
  (blks.map Prod.fst).flatten

/-- Concatenate all `StepDiff` vectors in a list of block pairs. -/
def concatDiffs {α : Type*} (blks : List (List α × List StepDiff)) : List StepDiff :=
  (blks.map Prod.snd).flatten

@[simp] theorem concatChars_nil {α : Type*} : concatChars ([] : List (List α × List StepDiff)) = [] := rfl
@[simp] theorem concatDiffs_nil {α : Type*} : concatDiffs ([] : List (List α × List StepDiff)) = [] := rfl

@[simp]
theorem concatChars_cons {α : Type*} (p : List α × List StepDiff)
    (rest : List (List α × List StepDiff)) :
    concatChars (p :: rest) = p.1 ++ concatChars rest := rfl

@[simp]
theorem concatDiffs_cons {α : Type*} (p : List α × List StepDiff)
    (rest : List (List α × List StepDiff)) :
    concatDiffs (p :: rest) = p.2 ++ concatDiffs rest := rfl

/-- Propagate horizontal and vertical `StepDiff` vectors across a single block row using
**exclusively** `blockStep`. -/
def stepBlockRow {α : Type*} [DecidableEq α] (uBlk : List α) (leftDiffs : List StepDiff) :
    List (List α × List StepDiff) → List (List α × List StepDiff) × List StepDiff
  | [] => ([], leftDiffs)
  | (vBlk, topDiffs) :: rest =>
      let bOut := blockStep uBlk leftDiffs vBlk topDiffs
      let rOut := stepBlockRow uBlk bOut.2 rest
      ((vBlk, bOut.1) :: rOut.1, rOut.2)

/-- Propagate `StepDiff` vectors across the entire 2D grid of `(rowBlocks × colBlocks)` using
**exclusively** `stepBlockRow` (and hence exclusively `blockStep`). -/
def stepBlockGrid {α : Type*} [DecidableEq α] :
    List (List α × List StepDiff) → List (List α × List StepDiff) →
    List (List α × List StepDiff)
  | [], colBlks => colBlks
  | (uBlk, leftDiffs) :: rowRest, colBlks =>
      let colBlks' := (stepBlockRow uBlk leftDiffs colBlks).1
      stepBlockGrid rowRest colBlks'

/-- Initialize boundary blocks with `.posOne` (`+1`) steps along row `0` and column `0`. -/
def initBlocks {α : Type*} (t : ℕ) (ht : 0 < t) (s : List α) :
    List (List α × List StepDiff) :=
  (chunks t ht s).map fun blk => (blk, List.replicate blk.length StepDiff.posOne)

/-- **Computable Masek-Paterson Tiled Edit Distance**:
Partitions `u` and `v` into blocks of size at most `t`, propagates `StepDiff` vectors through
all blocks using **only** `blockStep`, and reconstructs `D(m, n)` from `D(m, 0) = u.length` plus
the sum of bottom boundary `StepDiff`s. -/
def masekPatersonDist {α : Type*} [DecidableEq α] (t : ℕ) (ht : 0 < t)
    (u v : List α) : ℕ :=
  let rowBlks := initBlocks t ht u
  let colBlks := initBlocks t ht v
  let finalCols := stepBlockGrid rowBlks colBlks
  ((u.length : ℤ) + sumSteps (concatDiffs finalCols)).toNat

/-! ### Equivalence Proof (`masekPatersonDist_eq_editDist`) -/

section TiledProofs

variable {α : Type*} [DecidableEq α]

/-- **Horizontal Block-Row Invariant**:
`stepBlockRow` computes the exact `evalSubgrid` transition across concatenated column blocks. -/
theorem stepBlockRow_spec (uBlk : List α) :
    ∀ (colBlks : List (List α × List StepDiff)) (corner : ℤ) (leftDiffs : List StepDiff),
      leftDiffs.length = uBlk.length →
      ValidBlocks colBlks →
      let out := stepBlockRow uBlk leftDiffs colBlks
      ValidBlocks out.1 ∧
        concatChars out.1 = concatChars colBlks ∧
        out.2.length = uBlk.length ∧
        evalSubgrid corner uBlk (prefixSums corner leftDiffs)
          (concatChars colBlks) (prefixSums corner (concatDiffs colBlks)) =
          (prefixSums (corner + sumSteps leftDiffs) (concatDiffs out.1),
           prefixSums (corner + sumSteps (concatDiffs colBlks)) out.2)
  | [], corner, leftDiffs, hleft, _ => by
      refine ⟨fun _ h => by simp [stepBlockRow] at h, rfl, hleft, ?_⟩
      have hl : (prefixSums corner leftDiffs).length = uBlk.length := by simp [hleft]
      simp [stepBlockRow, prefixSums, sumSteps, evalSubgrid_nil_cols uBlk corner _ hl]
  | (vBlk, topDiffs) :: rest, corner, leftDiffs, hleft, hvalid => by
      have htop : topDiffs.length = vBlk.length := hvalid (vBlk, topDiffs) List.mem_cons_self
      have hvalidRest : ValidBlocks rest :=
        fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
      obtain ⟨hbLen, hrLen⟩ := length_blockStep uBlk leftDiffs vBlk topDiffs hleft htop
      obtain ⟨hvOut, hcOut, hrOutLen, hEvalRest⟩ :=
        stepBlockRow_spec uBlk rest (corner + sumSteps topDiffs)
          (blockStep uBlk leftDiffs vBlk topDiffs).2 hrLen hvalidRest
      refine ⟨?_, ?_, hrOutLen, ?_⟩
      · intro p hp
        change p ∈ (vBlk, (blockStep uBlk leftDiffs vBlk topDiffs).1) ::
          (stepBlockRow uBlk (blockStep uBlk leftDiffs vBlk topDiffs).2 rest).1 at hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hpRest
        · exact hbLen
        · exact hvOut p hpRest
      · simp only [stepBlockRow, concatChars_cons, hcOut]
      · simp only [concatChars_cons, concatDiffs_cons, prefixSums_append]
        have hl : (prefixSums corner leftDiffs).length = uBlk.length := by simp [hleft]
        have ht : (prefixSums corner topDiffs).length = vBlk.length := by simp [htop]
        rw [evalSubgrid_append_cols uBlk corner (prefixSums corner leftDiffs) vBlk
              (concatChars rest) (prefixSums corner topDiffs)
              (prefixSums (corner + sumSteps topDiffs) (concatDiffs rest)) hl ht]
        dsimp only
        have hblk := evalSubgrid_eq_blockStep corner uBlk leftDiffs vBlk topDiffs hleft htop
        rw [hblk, getLastD_prefixSums, hEvalRest]
        have hcurl := blockStep_curl_zero uBlk leftDiffs vBlk topDiffs hleft htop
        dsimp only at hcurl
        have hcornerEq :
            corner + sumSteps topDiffs + sumSteps (blockStep uBlk leftDiffs vBlk topDiffs).2 =
            corner + sumSteps leftDiffs + sumSteps (blockStep uBlk leftDiffs vBlk topDiffs).1 := by
          omega
        have hsumAssoc : corner + sumSteps topDiffs + sumSteps (concatDiffs rest) =
            corner + (sumSteps topDiffs + sumSteps (concatDiffs rest)) := by omega
        rw [hcornerEq, hsumAssoc]
        simp only [stepBlockRow, concatDiffs_cons, prefixSums_append, sumSteps_append]

/-- **Vertical Block-Grid Invariant**:
`stepBlockGrid` computes the exact bottom boundary of `evalSubgrid` across the entire 2D block
decomposition. -/
theorem stepBlockGrid_spec :
    ∀ (rowBlks colBlks : List (List α × List StepDiff)) (corner : ℤ),
      ValidBlocks rowBlks →
      ValidBlocks colBlks →
      let outCols := stepBlockGrid rowBlks colBlks
      ValidBlocks outCols ∧
        concatChars outCols = concatChars colBlks ∧
        (evalSubgrid corner (concatChars rowBlks) (prefixSums corner (concatDiffs rowBlks))
          (concatChars colBlks) (prefixSums corner (concatDiffs colBlks))).1 =
          prefixSums (corner + sumSteps (concatDiffs rowBlks)) (concatDiffs outCols)
  | [], colBlks, corner, _, hvalidCols => by
      refine ⟨hvalidCols, rfl, ?_⟩
      simp [stepBlockGrid, prefixSums, sumSteps, evalSubgrid]
  | (uBlk, leftDiffs) :: rowRest, colBlks, corner, hvalidRows, hvalidCols => by
      have hleft : leftDiffs.length = uBlk.length :=
        hvalidRows (uBlk, leftDiffs) List.mem_cons_self
      have hvalidRowRest : ValidBlocks rowRest :=
        fun p hp => hvalidRows p (List.mem_cons_of_mem _ hp)
      obtain ⟨hvMid, hcMid, _, hEvalRow⟩ :=
        stepBlockRow_spec uBlk colBlks corner leftDiffs hleft hvalidCols
      let midCols := (stepBlockRow uBlk leftDiffs colBlks).1
      obtain ⟨hvFinal, hcFinal, hEvalRest⟩ :=
        stepBlockGrid_spec rowRest midCols (corner + sumSteps leftDiffs) hvalidRowRest hvMid
      refine ⟨hvFinal, hcFinal.trans hcMid, ?_⟩
      simp only [concatChars_cons, concatDiffs_cons, prefixSums_append]
      have hl : (prefixSums corner leftDiffs).length = uBlk.length := by simp [hleft]
      rw [evalSubgrid_append_rows uBlk (concatChars rowRest) corner
            (prefixSums corner leftDiffs)
            (prefixSums (corner + sumSteps leftDiffs) (concatDiffs rowRest))
            (concatChars colBlks) (prefixSums corner (concatDiffs colBlks)) hl]
      dsimp only
      have hrow1 := congrArg Prod.fst hEvalRow
      dsimp only at hrow1
      rw [hrow1, getLastD_prefixSums, ← hcMid]
      have hsumAssoc : corner + sumSteps leftDiffs + sumSteps (concatDiffs rowRest) =
          corner + (sumSteps leftDiffs + sumSteps (concatDiffs rowRest)) := by omega
      simpa [stepBlockGrid, midCols, sumSteps_append, hsumAssoc] using hEvalRest

omit [DecidableEq α] in
private theorem validBlocks_initBlocks (t : ℕ) (ht : 0 < t) (s : List α) :
    ValidBlocks (initBlocks t ht s) := by
  intro p hp
  simp only [initBlocks, List.mem_map] at hp
  rcases hp with ⟨blk, _, rfl⟩
  simp

omit [DecidableEq α] in
private theorem concatChars_initBlocks (t : ℕ) (ht : 0 < t) (s : List α) :
    concatChars (initBlocks t ht s) = s := by
  simp [concatChars, initBlocks, List.map_map, Function.comp_def, flatten_chunks]

private theorem flatten_map_replicate {β γ : Type*} (x : γ) :
    ∀ (blks : List (List β)),
      (blks.map fun b => List.replicate b.length x).flatten =
        List.replicate blks.flatten.length x
  | [] => rfl
  | b :: bs => by
      simp [flatten_map_replicate x bs]

omit [DecidableEq α] in
private theorem concatDiffs_initBlocks (t : ℕ) (ht : 0 < t) (s : List α) :
    concatDiffs (initBlocks t ht s) = List.replicate s.length StepDiff.posOne := by
  simp only [concatDiffs, initBlocks, List.map_map, Function.comp_def]
  rw [flatten_map_replicate, flatten_chunks]

private theorem sumSteps_replicate_posOne :
    ∀ (n : ℕ), sumSteps (List.replicate n StepDiff.posOne) = (n : ℤ)
  | 0 => rfl
  | n + 1 => by
      simp [List.replicate_succ, sumSteps, StepDiff.toInt, sumSteps_replicate_posOne n]
      omega

/-- Equivalence between `masekPatersonDist` and `wagnerFischer`. -/
theorem masekPatersonDist_eq_wagnerFischer (t : ℕ) (ht : 0 < t) (u v : List α) :
    masekPatersonDist t ht u v = wagnerFischer u v := by
  let rowBlks := initBlocks t ht u
  let colBlks := initBlocks t ht v
  obtain ⟨_, _, hgrid⟩ :=
    stepBlockGrid_spec rowBlks colBlks 0
      (validBlocks_initBlocks t ht u) (validBlocks_initBlocks t ht v)
  rw [concatChars_initBlocks, concatChars_initBlocks,
      concatDiffs_initBlocks, concatDiffs_initBlocks,
      sumSteps_replicate_posOne, zero_add] at hgrid
  have hlast := congrArg (fun xs : List ℤ => xs.getLastD (u.length : ℤ)) hgrid
  rw [global_evalSubgrid_last_eq_wagnerFischer, getLastD_prefixSums] at hlast
  unfold masekPatersonDist
  dsimp only
  rw [← hlast]
  exact Int.toNat_natCast (wagnerFischer u v)

/-- **Masek-Paterson Block State-Transition Equivalence Theorem**:
For every positive block size `t > 0` and all lists `u v : List α`, the tiled Four-Russians
algorithm `masekPatersonDist t ht u v` propagated purely via `blockStep` equals the minimum
unit-cost edit distance `editDist u v`. -/
theorem masekPatersonDist_eq_editDist :
    ∀ (t : ℕ) (ht : 0 < t) (u v : List α),
      masekPatersonDist t ht u v = editDist u v := by
  intro t ht u v
  rw [masekPatersonDist_eq_wagnerFischer t ht u v, wagnerFischer_eq_editDist]

end TiledProofs

/-! ### Computable Examples & `#eval` Verification -/

/-- Convenience wrapper computing Masek-Paterson edit distance on `String`s. -/
def masekPatersonStringDist (t : ℕ) (ht : 0 < t) (s₁ s₂ : String) : ℕ :=
  masekPatersonDist t ht s₁.toList s₂.toList

/-- Classic benchmark check: `"kitten"` vs `"sitting"` with block size `t = 2` evaluates to `3`. -/
example : masekPatersonDist 2 (by decide) "kitten".toList "sitting".toList = 3 := rfl

/-- Varying block sizes (`t = 2, 3, 4`) all compute the exact same distance `3` by kernel `rfl`. -/
example : masekPatersonStringDist 2 (by decide) "kitten" "sitting" = 3 := rfl
example : masekPatersonStringDist 3 (by decide) "kitten" "sitting" = 3 := rfl
example : masekPatersonStringDist 4 (by decide) "kitten" "sitting" = 3 := rfl

#eval masekPatersonDist 2 (by decide) "kitten".toList "sitting".toList

end MasekPaterson
