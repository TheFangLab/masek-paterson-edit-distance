/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.EditTrace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Levenshtein Metric Space

This module wraps `List α` in `WithLevenshtein α` and equips it with a Mathlib
`MetricSpace (WithLevenshtein α)` instance induced by the unit-cost Levenshtein edit distance
`editDist`, using trace identity, trace reversal (`EditTrace.symm`), and trace composition
(`EditTrace.comp`).

## Main Definitions

* `MasekPaterson.WithLevenshtein α`: Wrapper structure around `List α`.
* `MetricSpace (WithLevenshtein α)`: Real-valued metric space structure with
  `dist x y = (editDist x.toList y.toList : ℝ)`.
-/

namespace MasekPaterson

/-- Wrapper type over `List α` carrying the Levenshtein edit distance metric structure. -/
@[ext]
structure WithLevenshtein (α : Type*) where
  /-- Wrap a list in the `WithLevenshtein` metric wrapper. -/
  ofList ::
  /-- Extract the underlying list. -/
  toList : List α
  deriving DecidableEq, Repr, Inhabited

namespace WithLevenshtein

variable {α : Type*}

/-- Canonical equivalence between `WithLevenshtein α` and `List α`. -/
def equivList : WithLevenshtein α ≃ List α where
  toFun := toList
  invFun := ofList
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toList_ofList (u : List α) : (ofList u).toList = u := rfl
@[simp] theorem ofList_toList (x : WithLevenshtein α) : ofList x.toList = x := rfl

section Metric

variable [DecidableEq α]

noncomputable instance instDist : Dist (WithLevenshtein α) where
  dist x y := (editDist x.toList y.toList : ℝ)

@[simp]
theorem dist_eq (x y : WithLevenshtein α) :
    dist x y = (editDist x.toList y.toList : ℝ) := rfl

@[simp]
theorem dist_ofList (u v : List α) :
    dist (ofList u) (ofList v) = (editDist u v : ℝ) := rfl

noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (WithLevenshtein α) where
  dist_self x := by simp
  dist_comm x y := by simp [editDist_comm]
  dist_triangle x y z := by
    simp only [dist_eq]
    exact_mod_cast editDist_triangle x.toList y.toList z.toList

noncomputable instance instMetricSpace : MetricSpace (WithLevenshtein α) where
  eq_of_dist_eq_zero {x y} h := by
    apply WithLevenshtein.ext
    simp only [dist_eq, Nat.cast_eq_zero, editDist_eq_zero] at h
    exact h

/-- Because `editDist` is `ℕ`-valued, distinct points lie at distance at least `1`. -/
theorem one_le_dist_of_ne {x y : WithLevenshtein α} (h : x ≠ y) : (1 : ℝ) ≤ dist x y := by
  have hne : x.toList ≠ y.toList := fun heq => h (WithLevenshtein.ext heq)
  have hpos : 1 ≤ editDist x.toList y.toList := by
    by_contra hlt
    have hz : editDist x.toList y.toList = 0 := by omega
    exact hne (editDist_eq_zero.mp hz)
  rw [dist_eq]
  exact_mod_cast hpos

end Metric

end WithLevenshtein

end MasekPaterson
