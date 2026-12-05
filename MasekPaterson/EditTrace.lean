/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Lattice.Nat

/-!
# Declarative Specification of Unit-Cost Levenshtein Edit Distance

This module defines inductive unit-cost edit scripts (`EditTrace`) between lists `u v : List α`
using the four elementary edit operations (`keep`, `sub`, `ins`, `del`), and defines the
Levenshtein edit distance `editDist u v : ℕ` as the minimum cost over all valid edit scripts.

## Main Definitions

* `MasekPaterson.EditTrace u v`: Inductive type of edit scripts transforming `u` into `v`.
* `MasekPaterson.EditTrace.cost`: Total unit cost of an edit script (`keep` costs `0`;
  `sub`, `ins`, `del` each cost `1`).
* `MasekPaterson.EditTrace.symm`: Trace reversal (`EditTrace u v → EditTrace v u`).
* `MasekPaterson.EditTrace.comp`: Trace composition (`EditTrace u v → EditTrace v w → EditTrace u w`).
* `MasekPaterson.editDist u v`: Minimum cost over all `T : EditTrace u v`.

## Main Results

* `editDist_self`, `editDist_eq_zero`: Identity of indiscernibles (`editDist u v = 0 ↔ u = v`).
* `editDist_comm`: Symmetry (`editDist u v = editDist v u`).
* `editDist_triangle`: Triangle inequality (`editDist u w ≤ editDist u v + editDist v w`).
* `editDist_cons_cons` and `editDist_append_singleton`: Bellman optimality equations for prefixes
  and suffixes.
-/

namespace MasekPaterson

/-- An inductive unit-cost edit script transforming `u : List α` into `v : List α` via
character match (`keep`, cost 0), substitution (`sub`, cost 1), insertion (`ins`, cost 1),
and deletion (`del`, cost 1). -/
inductive EditTrace {α : Type*} : List α → List α → Type _ where
  | nil : EditTrace [] []
  | keep (a : α) {u v : List α} (T : EditTrace u v) : EditTrace (a :: u) (a :: v)
  | sub (a b : α) {u v : List α} (T : EditTrace u v) : EditTrace (a :: u) (b :: v)
  | ins (b : α) {u v : List α} (T : EditTrace u v) : EditTrace u (b :: v)
  | del (a : α) {u v : List α} (T : EditTrace u v) : EditTrace (a :: u) v

namespace EditTrace

variable {α : Type*}

/-- Unit-cost weight of an edit script: `keep` costs `0`, while `sub`, `ins`, `del` cost `1`. -/
def cost : {u v : List α} → EditTrace u v → ℕ
  | _, _, .nil => 0
  | _, _, .keep _ T => T.cost
  | _, _, .sub _ _ T => T.cost + 1
  | _, _, .ins _ T => T.cost + 1
  | _, _, .del _ T => T.cost + 1

@[simp] theorem cost_nil : (EditTrace.nil (α := α)).cost = 0 := rfl
@[simp] theorem cost_keep (a : α) {u v : List α} (T : EditTrace u v) :
    (T.keep a).cost = T.cost := rfl
@[simp] theorem cost_sub (a b : α) {u v : List α} (T : EditTrace u v) :
    (T.sub a b).cost = T.cost + 1 := rfl
@[simp] theorem cost_ins (b : α) {u v : List α} (T : EditTrace u v) :
    (T.ins b).cost = T.cost + 1 := rfl
@[simp] theorem cost_del (a : α) {u v : List α} (T : EditTrace u v) :
    (T.del a).cost = T.cost + 1 := rfl

/-- Structural length of an edit script (number of constructors), used for termination proofs. -/
def stepCount : {u v : List α} → EditTrace u v → ℕ
  | _, _, .nil => 0
  | _, _, .keep _ T => T.stepCount + 1
  | _, _, .sub _ _ T => T.stepCount + 1
  | _, _, .ins _ T => T.stepCount + 1
  | _, _, .del _ T => T.stepCount + 1

/-- Identity edit script keeping every character of `u` at zero cost. -/
def refl : (u : List α) → EditTrace u u
  | [] => .nil
  | a :: u => .keep a (refl u)

@[simp]
theorem cost_refl (u : List α) : (refl u).cost = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih

/-- Script deleting every character of `u` to obtain `[]`. -/
def ofNilRight : (u : List α) → EditTrace u []
  | [] => .nil
  | a :: u => .del a (ofNilRight u)

@[simp]
theorem cost_ofNilRight (u : List α) : (ofNilRight u).cost = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ofNilRight, ih]

/-- Script inserting every character of `v` starting from `[]`. -/
def ofNilLeft : (v : List α) → EditTrace [] v
  | [] => .nil
  | b :: v => .ins b (ofNilLeft v)

@[simp]
theorem cost_ofNilLeft (v : List α) : (ofNilLeft v).cost = v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => simp [ofNilLeft, ih]

/-- Horizontal concatenation of edit scripts on concatenated lists. -/
def append {u₁ v₁ u₂ v₂ : List α} : EditTrace u₁ v₁ → EditTrace u₂ v₂ →
    EditTrace (u₁ ++ u₂) (v₁ ++ v₂)
  | .nil, T₂ => T₂
  | .keep a T₁, T₂ => .keep a (T₁.append T₂)
  | .sub a b T₁, T₂ => .sub a b (T₁.append T₂)
  | .ins b T₁, T₂ => .ins b (T₁.append T₂)
  | .del a T₁, T₂ => .del a (T₁.append T₂)

@[simp]
theorem cost_append {u₁ v₁ u₂ v₂ : List α} (T₁ : EditTrace u₁ v₁) (T₂ : EditTrace u₂ v₂) :
    (T₁.append T₂).cost = T₁.cost + T₂.cost := by
  induction T₁ with
  | nil => simp [append]
  | keep a T₁ ih => simp [append, ih]
  | sub a b T₁ ih => simp [append, ih]; omega
  | ins b T₁ ih => simp [append, ih]; omega
  | del a T₁ ih => simp [append, ih]; omega

/-- Cast an `EditTrace` across list equalities without changing its cost. -/
def cast {u₁ u₂ v₁ v₂ : List α} (hu : u₁ = u₂) (hv : v₁ = v₂) (T : EditTrace u₁ v₁) :
    EditTrace u₂ v₂ :=
  hu ▸ hv ▸ T

@[simp]
theorem cost_cast {u₁ u₂ v₁ v₂ : List α} (hu : u₁ = u₂) (hv : v₁ = v₂) (T : EditTrace u₁ v₁) :
    (T.cast hu hv).cost = T.cost := by
  subst hu; subst hv; rfl

/-- Canonical fallback trace deleting `u` and inserting `v`, witnessing nonemptiness. -/
def canonical (u v : List α) : EditTrace u v :=
  ((ofNilRight u).append (ofNilLeft v)).cast (List.append_nil u) rfl

/-- Reversal of an edit script (`EditTrace u v → EditTrace v u`), swapping `ins` and `del`
and reversing `sub`. -/
def symm : {u v : List α} → EditTrace u v → EditTrace v u
  | _, _, .nil => .nil
  | _, _, .keep a T => .keep a T.symm
  | _, _, .sub a b T => .sub b a T.symm
  | _, _, .ins b T => .del b T.symm
  | _, _, .del a T => .ins a T.symm

@[simp]
theorem cost_symm {u v : List α} (T : EditTrace u v) : T.symm.cost = T.cost := by
  induction T with
  | nil => rfl
  | keep _ _ ih => exact ih
  | sub _ _ _ ih => simp [symm, ih]
  | ins _ _ ih => simp [symm, ih]
  | del _ _ ih => simp [symm, ih]

/-- List-reversal of an edit script (`EditTrace u v → EditTrace u.reverse v.reverse`). -/
def reverse : {u v : List α} → EditTrace u v → EditTrace u.reverse v.reverse
  | _, _, .nil => .nil
  | _, _, .keep a T =>
      (T.reverse.append (.keep a .nil)).cast List.reverse_cons.symm List.reverse_cons.symm
  | _, _, .sub a b T =>
      (T.reverse.append (.sub a b .nil)).cast List.reverse_cons.symm List.reverse_cons.symm
  | _, _, .ins b T =>
      (T.reverse.append (.ins b .nil)).cast (List.append_nil _) List.reverse_cons.symm
  | _, _, .del a T =>
      (T.reverse.append (.del a .nil)).cast List.reverse_cons.symm (List.append_nil _)

@[simp]
theorem cost_reverse {u v : List α} (T : EditTrace u v) : T.reverse.cost = T.cost := by
  induction T <;> simp [reverse, *]

/-- Composition of two edit scripts `T₁ : EditTrace u v` and `T₂ : EditTrace v w` into a
combined script `EditTrace u w` of cost at most `T₁.cost + T₂.cost`. -/
def comp : {u v w : List α} → EditTrace u v → EditTrace v w → EditTrace u w
  | _, _, _, T₁, .ins c T₂ => .ins c (comp T₁ T₂)
  | _, _, _, .del a T₁, T₂ => .del a (comp T₁ T₂)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .keep a T₁, .keep _ T₂ => .keep a (comp T₁ T₂)
  | _, _, _, .keep a T₁, .sub _ c T₂ => .sub a c (comp T₁ T₂)
  | _, _, _, .keep a T₁, .del _ T₂ => .del a (comp T₁ T₂)
  | _, _, _, .sub a b T₁, .keep _ T₂ => .sub a b (comp T₁ T₂)
  | _, _, _, .sub a _ T₁, .sub _ c T₂ => .sub a c (comp T₁ T₂)
  | _, _, _, .sub a _ T₁, .del _ T₂ => .del a (comp T₁ T₂)
  | _, _, _, .ins b T₁, .keep _ T₂ => .ins b (comp T₁ T₂)
  | _, _, _, .ins _ T₁, .sub _ c T₂ => .ins c (comp T₁ T₂)
  | _, _, _, .ins _ T₁, .del _ T₂ => comp T₁ T₂
termination_by _ _ _ T₁ T₂ => T₁.stepCount + T₂.stepCount
decreasing_by
  all_goals simp only [stepCount]; omega

theorem cost_comp {u v w : List α} (T₁ : EditTrace u v) (T₂ : EditTrace v w) :
    (T₁.comp T₂).cost ≤ T₁.cost + T₂.cost := by
  fun_induction comp T₁ T₂ <;> simp_all [cost] <;> omega

/-- A zero-cost edit script can only exist between equal lists. -/
theorem eq_of_cost_eq_zero {u v : List α} (T : EditTrace u v) (h : T.cost = 0) : u = v := by
  induction T with
  | nil => rfl
  | keep a T ih => exact congrArg (a :: ·) (ih h)
  | sub _ _ _ => simp at h
  | ins _ _ => simp at h
  | del _ _ => simp at h

/-- Length difference lower bound on any edit script's cost. -/
theorem length_sub_le_cost {u v : List α} (T : EditTrace u v) :
    u.length - v.length ≤ T.cost ∧ v.length - u.length ≤ T.cost := by
  induction T with
  | nil => simp
  | keep _ _ ih => simpa using ih
  | sub _ _ _ ih => simp; omega
  | ins _ _ ih => simp; omega
  | del _ _ ih => simp; omega

/-- Optimal head alignment step over `[DecidableEq α]`: uses `keep` when `a = b`, else `sub`. -/
def matchOrSub [DecidableEq α] (a b : α) {u v : List α} (T : EditTrace u v) :
    EditTrace (a :: u) (b :: v) :=
  if h : a = b then h ▸ .keep a T else .sub a b T

@[simp]
theorem cost_matchOrSub [DecidableEq α] (a b : α) {u v : List α} (T : EditTrace u v) :
    (matchOrSub a b T).cost = T.cost + (if a = b then 0 else 1) := by
  unfold matchOrSub
  split_ifs with h
  · subst h; simp
  · simp

end EditTrace

/-! ### Minimum Edit Distance (`editDist`) -/

/-- The unit-cost Levenshtein edit distance between `u` and `v`, defined declaratively as the
infimum (minimum) cost over all valid `EditTrace u v` scripts. -/
noncomputable def editDist {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  sInf { c : ℕ | ∃ T : EditTrace u v, T.cost = c }

/-- The set of achievable script costs between any two lists `u` and `v` is nonempty. -/
theorem editTrace_costs_nonempty {α : Type*} (u v : List α) :
    { c : ℕ | ∃ T : EditTrace u v, T.cost = c }.Nonempty :=
  ⟨(EditTrace.canonical u v).cost, EditTrace.canonical u v, rfl⟩

section EditDistProps

variable {α : Type*} [DecidableEq α]

/-- Every `EditTrace u v` has cost at least `editDist u v`. -/
theorem editDist_le_cost {u v : List α} (T : EditTrace u v) :
    editDist u v ≤ T.cost :=
  Nat.sInf_le ⟨T, rfl⟩

/-- There exists an optimal `EditTrace u v` achieving `editDist u v`. -/
theorem exists_editTrace_cost_eq (u v : List α) :
    ∃ T : EditTrace u v, T.cost = editDist u v :=
  Nat.sInf_mem (editTrace_costs_nonempty u v)

/-- Characterization of `editDist u v ≤ d` via existence of a script of cost at most `d`. -/
theorem editDist_le_iff {u v : List α} {d : ℕ} :
    editDist u v ≤ d ↔ ∃ T : EditTrace u v, T.cost ≤ d := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := exists_editTrace_cost_eq u v
    exact ⟨T, hT.trans_le h⟩
  · rintro ⟨T, hT⟩
    exact (editDist_le_cost T).trans hT

/-- `editDist u u = 0` for every list `u`. -/
@[simp]
theorem editDist_self (u : List α) : editDist u u = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using editDist_le_cost (EditTrace.refl u)

/-- Identity of indiscernibles: `editDist u v = 0 ↔ u = v`. -/
@[simp]
theorem editDist_eq_zero {u v : List α} : editDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := exists_editTrace_cost_eq u v
    exact T.eq_of_cost_eq_zero (hT.trans h)
  · rintro rfl
    exact editDist_self u

/-- Symmetry of edit distance: `editDist u v = editDist v u`. -/
theorem editDist_comm (u v : List α) : editDist u v = editDist v u := by
  have aux : ∀ x y : List α, editDist x y ≤ editDist y x := by
    intro x y
    obtain ⟨T, hT⟩ := exists_editTrace_cost_eq y x
    calc editDist x y ≤ T.symm.cost := editDist_le_cost T.symm
      _ = T.cost := T.cost_symm
      _ = editDist y x := hT
  exact le_antisymm (aux u v) (aux v u)

/-- Triangle inequality for edit distance: `editDist u w ≤ editDist u v + editDist v w`. -/
theorem editDist_triangle (u v w : List α) :
    editDist u w ≤ editDist u v + editDist v w := by
  obtain ⟨T₁, hT₁⟩ := exists_editTrace_cost_eq u v
  obtain ⟨T₂, hT₂⟩ := exists_editTrace_cost_eq v w
  calc editDist u w ≤ (T₁.comp T₂).cost := editDist_le_cost (T₁.comp T₂)
    _ ≤ T₁.cost + T₂.cost := T₁.cost_comp T₂
    _ = editDist u v + editDist v w := by rw [hT₁, hT₂]

/-- Base case: `editDist [] v = v.length`. -/
@[simp]
theorem editDist_nil_left (v : List α) : editDist [] v = v.length := by
  apply le_antisymm
  · simpa using editDist_le_cost (EditTrace.ofNilLeft v)
  · obtain ⟨T, hT⟩ := exists_editTrace_cost_eq [] v
    have hlen := (T.length_sub_le_cost).2
    simp at hlen
    omega

/-- Base case: `editDist u [] = u.length`. -/
@[simp]
theorem editDist_nil_right (u : List α) : editDist u [] = u.length := by
  rw [editDist_comm, editDist_nil_left]

/-- Edit distance is invariant under list reversal. -/
@[simp]
theorem editDist_reverse (u v : List α) : editDist u.reverse v.reverse = editDist u v := by
  have aux : ∀ x y : List α, editDist x.reverse y.reverse ≤ editDist x y := by
    intro x y
    obtain ⟨T, hT⟩ := exists_editTrace_cost_eq x y
    calc editDist x.reverse y.reverse ≤ T.reverse.cost := editDist_le_cost T.reverse
      _ = T.cost := T.cost_reverse
      _ = editDist x y := hT
  apply le_antisymm (aux u v)
  simpa [List.reverse_reverse] using aux u.reverse v.reverse

/-- Bellman optimality equation at the head of two non-empty lists. -/
theorem editDist_cons_cons (a b : α) (u v : List α) :
    editDist (a :: u) (b :: v) =
      min (min (editDist u (b :: v) + 1) (editDist (a :: u) v + 1))
          (editDist u v + if a = b then 0 else 1) := by
  apply le_antisymm
  · refine le_min (le_min ?_ ?_) ?_
    · obtain ⟨T, hT⟩ := exists_editTrace_cost_eq u (b :: v)
      calc editDist (a :: u) (b :: v) ≤ (T.del a).cost := editDist_le_cost (T.del a)
        _ = editDist u (b :: v) + 1 := by simp [hT]
    · obtain ⟨T, hT⟩ := exists_editTrace_cost_eq (a :: u) v
      calc editDist (a :: u) (b :: v) ≤ (T.ins b).cost := editDist_le_cost (T.ins b)
        _ = editDist (a :: u) v + 1 := by simp [hT]
    · obtain ⟨T, hT⟩ := exists_editTrace_cost_eq u v
      calc editDist (a :: u) (b :: v)
          ≤ (EditTrace.matchOrSub a b T).cost := editDist_le_cost _
        _ = editDist u v + if a = b then 0 else 1 := by simp [hT]
  · obtain ⟨T, hT⟩ := exists_editTrace_cost_eq (a :: u) (b :: v)
    rw [← hT]
    cases T with
    | keep _ T' =>
      have hsub : editDist u v + (if a = a then 0 else 1) ≤ T'.cost := by
        simpa using editDist_le_cost T'
      exact (min_le_right _ _).trans hsub
    | sub _ _ T' =>
      have hsub : editDist u v + (if a = b then 0 else 1) ≤ T'.cost + 1 := by
        have := editDist_le_cost T'
        split_ifs <;> omega
      exact (min_le_right _ _).trans hsub
    | ins _ T' =>
      have hins : editDist (a :: u) v + 1 ≤ T'.cost + 1 :=
        Nat.add_le_add_right (editDist_le_cost T') 1
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans hins
    | del _ T' =>
      have hdel : editDist u (b :: v) + 1 ≤ T'.cost + 1 :=
        Nat.add_le_add_right (editDist_le_cost T') 1
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans hdel

/-- Bellman optimality equation at the tail (`snoc`) of two lists, directly matching the
left-to-right / top-to-bottom 2D dynamic programming recurrence. -/
theorem editDist_append_singleton (u v : List α) (a b : α) :
    editDist (u ++ [a]) (v ++ [b]) =
      min (min (editDist u (v ++ [b]) + 1) (editDist (u ++ [a]) v + 1))
          (editDist u v + if a = b then 0 else 1) := by
  rw [← editDist_reverse (u ++ [a]) (v ++ [b]),
      ← editDist_reverse u (v ++ [b]),
      ← editDist_reverse (u ++ [a]) v,
      ← editDist_reverse u v]
  simp [List.reverse_append, editDist_cons_cons]

end EditDistProps

end MasekPaterson
