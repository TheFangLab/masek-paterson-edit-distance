/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Log

/-!
# Deep-Embedded Word RAM: Syntax and Cost Semantics

This module defines a small structured imperative language over a **word RAM** and gives it a
big-step operational semantics `BigStep W c s s' t` that determines both the final state `s'` and
the running time `t`. Programs are syntax (`Com`), so their cost is fixed by the semantics and
cannot be under-reported by the program author.

## Machine model

* The machine word holds the naturals `< W`; `W` is a parameter of the semantics. Complexity
  theorems choose `W = n^{O(1)}` (the transdichotomous assumption `w = Θ(log n)`).
* A natural `x` occupies `words W x = Nat.log W x + 1` words. Every operation is charged the number
  of words of its largest operand, so it costs `1` on word-sized operands and is charged per word
  otherwise.
* State: registers (`Var → ℕ`) and named arrays of naturals (`ArrName → RArr`).
  Out-of-range reads return `0`; out-of-range writes do nothing.

## Cost rules (`Exp.cost`, `BigStep`)

| construct | cost |
| --- | --- |
| constant `n` | `words W n` |
| register read | `1` |
| `a ⊕ b` | `cost a + cost b + max (words a) (words b)` |
| `A[i]` | `cost i + words i` |
| `size A` | `1` |
| `skip` | `1` |
| `x := e` | `cost e + 1` |
| `A[i] := e` | `cost i + cost e + max (words i) (words e)` |
| `alloc A k e` | `cost k + cost e + k + max (words k) (words e)` |
| `if b ..` | `cost b + 1 +` branch |
| `while b ..` | `cost b + 1` per test, plus the bodies |

## Main Results

* `BigStep.det`: the semantics is deterministic (same final state **and** same cost), so a running
  time exhibited by one derivation is *the* running time of the program.
-/

namespace MasekPaterson.WRAM

/-! ### Word size -/

/-- Number of base-`W` words needed to store `x` (always at least one). -/
def words (W x : ℕ) : ℕ := Nat.log W x + 1

theorem one_le_words (W x : ℕ) : 1 ≤ words W x := Nat.le_add_left 1 _

@[simp]
theorem words_zero (W : ℕ) : words W 0 = 1 := by simp [words]

@[simp]
theorem words_ite (W : ℕ) (p : Prop) [Decidable p] (a b : ℕ) :
    words W (if p then a else b) = if p then words W a else words W b := by
  split_ifs <;> rfl

/-- A word-sized value occupies exactly one word. -/
theorem words_of_lt {W x : ℕ} (h : x < W) : words W x = 1 := by
  simp [words, Nat.log_of_lt h]

/-! ### Syntax -/

/-- Register names. -/
abbrev Var := String

/-- Array names. -/
abbrev ArrName := String

/-- Binary word operations. Comparisons return `1` (true) or `0` (false). -/
inductive BinOp where
  | add | sub | mul | div | mod | min | eq | lt | le
  deriving DecidableEq, Repr

/-- Value of a binary operation (`sub` truncates, `div`/`mod` by `0` follow Lean's `ℕ`). -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .min, a, b => Min.min a b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0

/-- Expressions (side-effect free). -/
inductive Exp where
  | const (n : ℕ)
  | var (x : Var)
  | bin (op : BinOp) (a b : Exp)
  | load (A : ArrName) (i : Exp)
  | size (A : ArrName)
  deriving Repr

/-- Commands. Conditions are expressions, with `0` meaning false. -/
inductive Com where
  | skip
  | assign (x : Var) (e : Exp)
  | store (A : ArrName) (i e : Exp)
  | alloc (A : ArrName) (k e : Exp)
  | seq (c₁ c₂ : Com)
  | ite (b : Exp) (c₁ c₂ : Com)
  | while (b : Exp) (body : Com)
  deriving Repr

instance {n : ℕ} : OfNat Exp n := ⟨.const n⟩
instance : Add Exp := ⟨.bin .add⟩
instance : Sub Exp := ⟨.bin .sub⟩
instance : Mul Exp := ⟨.bin .mul⟩
instance : Div Exp := ⟨.bin .div⟩
instance : Mod Exp := ⟨.bin .mod⟩

@[simp] theorem Exp.ofNat_def (n : ℕ) : (OfNat.ofNat n : Exp) = .const n := rfl
@[simp] theorem Exp.add_def (a b : Exp) : a + b = .bin .add a b := rfl
@[simp] theorem Exp.sub_def (a b : Exp) : a - b = .bin .sub a b := rfl
@[simp] theorem Exp.mul_def (a b : Exp) : a * b = .bin .mul a b := rfl
@[simp] theorem Exp.div_def (a b : Exp) : a / b = .bin .div a b := rfl
@[simp] theorem Exp.mod_def (a b : Exp) : a % b = .bin .mod a b := rfl

/-- Minimum of two words. -/
def Exp.min (a b : Exp) : Exp := .bin .min a b

@[simp] theorem Exp.min_def (a b : Exp) : a.min b = .bin .min a b := rfl

/-- Comparison helpers. -/
def Exp.eq (a b : Exp) : Exp := .bin .eq a b
def Exp.lt (a b : Exp) : Exp := .bin .lt a b
def Exp.le (a b : Exp) : Exp := .bin .le a b

@[simp] theorem Exp.eq_def' (a b : Exp) : a.eq b = .bin .eq a b := rfl
@[simp] theorem Exp.lt_def (a b : Exp) : a.lt b = .bin .lt a b := rfl
@[simp] theorem Exp.le_def (a b : Exp) : a.le b = .bin .le a b := rfl

/-- Sequential composition `c₁ ;; c₂`. -/
infixr:30 " ;; " => Com.seq

/-- Registers possibly assigned by a command. -/
def Com.mods : Com → List Var
  | .skip => []
  | .assign x _ => [x]
  | .store _ _ _ => []
  | .alloc _ _ _ => []
  | .seq c₁ c₂ => c₁.mods ++ c₂.mods
  | .ite _ c₁ c₂ => c₁.mods ++ c₂.mods
  | .while _ c => c.mods

/-- Arrays possibly written or (re)allocated by a command. -/
def Com.amods : Com → List ArrName
  | .skip => []
  | .assign _ _ => []
  | .store A _ _ => [A]
  | .alloc A _ _ => [A]
  | .seq c₁ c₂ => c₁.amods ++ c₂.amods
  | .ite _ c₁ c₂ => c₁.amods ++ c₂.amods
  | .while _ c => c.amods

/-- Arrays possibly (re)allocated by a command (stores keep sizes). -/
def Com.allocs : Com → List ArrName
  | .skip => []
  | .assign _ _ => []
  | .store _ _ _ => []
  | .alloc A _ _ => [A]
  | .seq c₁ c₂ => c₁.allocs ++ c₂.allocs
  | .ite _ c₁ c₂ => c₁.allocs ++ c₂.allocs
  | .while _ c => c.allocs

/-! ### Machine state -/

/-- An array of naturals: a size and a content function (only indices `< size` are meaningful). -/
structure RArr where
  size : ℕ
  get : ℕ → ℕ

namespace RArr

/-- The empty array. -/
def empty : RArr := ⟨0, fun _ => 0⟩

instance : Inhabited RArr := ⟨empty⟩

/-- Read cell `i`, returning `0` out of range. -/
def read (a : RArr) (i : ℕ) : ℕ := if i < a.size then a.get i else 0

/-- Write `x` at cell `i`; out-of-range writes leave the array unchanged. -/
def write (a : RArr) (i x : ℕ) : RArr :=
  if i < a.size then ⟨a.size, fun j => if j = i then x else a.get j⟩ else a

/-- Array of `k` cells filled with `x`. -/
def replicate (k x : ℕ) : RArr := ⟨k, fun _ => x⟩

@[simp] theorem size_write (a : RArr) (i x : ℕ) : (a.write i x).size = a.size := by
  unfold write; split_ifs <;> rfl

@[simp] theorem size_replicate (k x : ℕ) : (replicate k x).size = k := rfl

theorem read_write (a : RArr) (i x j : ℕ) :
    (a.write i x).read j = if j = i ∧ i < a.size then x else a.read j := by
  unfold write read
  by_cases hi : i < a.size
  · by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hi, hj]
  · by_cases hj : j = i
    · subst hj; simp [hi]
    · simp [hi, hj]

@[simp] theorem read_write_self (a : RArr) {i : ℕ} (x : ℕ) (hi : i < a.size) :
    (a.write i x).read i = x := by
  simp [read_write, hi]

@[simp] theorem read_write_ne (a : RArr) {i j : ℕ} (x : ℕ) (h : j ≠ i) :
    (a.write i x).read j = a.read j := by
  simp [read_write, h]

theorem read_replicate (k x i : ℕ) : (replicate k x).read i = if i < k then x else 0 := rfl

end RArr

/-- Machine state: registers and named arrays. -/
structure State where
  vars : Var → ℕ
  arrs : ArrName → RArr

namespace State

/-- Set register `x` to `v`. -/
def setVar (s : State) (x : Var) (v : ℕ) : State :=
  { s with vars := fun y => if y = x then v else s.vars y }

/-- Replace array `A` by `a`. -/
def setArr (s : State) (A : ArrName) (a : RArr) : State :=
  { s with arrs := fun B => if B = A then a else s.arrs B }

@[simp] theorem setVar_vars (s : State) (x : Var) (v : ℕ) (y : Var) :
    (s.setVar x v).vars y = if y = x then v else s.vars y := rfl
@[simp] theorem setVar_arrs (s : State) (x : Var) (v : ℕ) : (s.setVar x v).arrs = s.arrs := rfl
@[simp] theorem setArr_vars (s : State) (A : ArrName) (a : RArr) :
    (s.setArr A a).vars = s.vars := rfl
@[simp] theorem setArr_arrs (s : State) (A : ArrName) (a : RArr) (B : ArrName) :
    (s.setArr A a).arrs B = if B = A then a else s.arrs B := rfl

end State

/-! ### Expression semantics -/

section Semantics

variable (W : ℕ)

/-- Value of an expression. -/
def Exp.eval (s : State) : Exp → ℕ
  | .const n => n
  | .var x => s.vars x
  | .bin op a b => op.eval (a.eval s) (b.eval s)
  | .load A i => (s.arrs A).read (i.eval s)
  | .size A => (s.arrs A).size

/-- Cost of evaluating an expression on the word RAM with word capacity `W`. -/
def Exp.cost (s : State) : Exp → ℕ
  | .const n => words W n
  | .var _ => 1
  | .bin _ a b => a.cost s + b.cost s + max (words W (a.eval s)) (words W (b.eval s))
  | .load _ i => i.cost s + words W (i.eval s)
  | .size _ => 1

/-! ### Command semantics -/

/-- Big-step semantics: `BigStep W c s s' t` means that `c`, started in `s`, terminates in `s'`
after time `t`. -/
inductive BigStep : Com → State → State → ℕ → Prop where
  | skip (s : State) : BigStep .skip s s 1
  | assign (x : Var) (e : Exp) (s : State) :
      BigStep (.assign x e) s (s.setVar x (e.eval s)) (e.cost W s + 1)
  | store (A : ArrName) (i e : Exp) (s : State) :
      BigStep (.store A i e) s
        (s.setArr A ((s.arrs A).write (i.eval s) (e.eval s)))
        (i.cost W s + e.cost W s + max (words W (i.eval s)) (words W (e.eval s)))
  | alloc (A : ArrName) (k e : Exp) (s : State) :
      BigStep (.alloc A k e) s
        (s.setArr A (RArr.replicate (k.eval s) (e.eval s)))
        (k.cost W s + e.cost W s + k.eval s + max (words W (k.eval s)) (words W (e.eval s)))
  | seq {c₁ c₂ : Com} {s₁ s₂ s₃ : State} {t₁ t₂ : ℕ} :
      BigStep c₁ s₁ s₂ t₁ → BigStep c₂ s₂ s₃ t₂ → BigStep (.seq c₁ c₂) s₁ s₃ (t₁ + t₂)
  | ite_true {b : Exp} {c₁ c₂ : Com} {s s' : State} {t : ℕ} :
      b.eval s ≠ 0 → BigStep c₁ s s' t → BigStep (.ite b c₁ c₂) s s' (b.cost W s + 1 + t)
  | ite_false {b : Exp} {c₁ c₂ : Com} {s s' : State} {t : ℕ} :
      b.eval s = 0 → BigStep c₂ s s' t → BigStep (.ite b c₁ c₂) s s' (b.cost W s + 1 + t)
  | while_false {b : Exp} {c : Com} {s : State} :
      b.eval s = 0 → BigStep (.while b c) s s (b.cost W s + 1)
  | while_true {b : Exp} {c : Com} {s₁ s₂ s₃ : State} {t₁ t₂ : ℕ} :
      b.eval s₁ ≠ 0 → BigStep c s₁ s₂ t₁ → BigStep (.while b c) s₂ s₃ t₂ →
        BigStep (.while b c) s₁ s₃ (b.cost W s₁ + 1 + t₁ + t₂)

/-- **Determinism**: a command has at most one outcome, and its running time is unique. -/
theorem BigStep.det {c : Com} {s s₁ s₂ : State} {t₁ t₂ : ℕ}
    (h₁ : BigStep W c s s₁ t₁) (h₂ : BigStep W c s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | assign => cases h₂; exact ⟨rfl, rfl⟩
  | store => cases h₂; exact ⟨rfl, rfl⟩
  | alloc => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
      cases h₂ with
      | seq h₂₁ h₂₂ =>
          obtain ⟨rfl, rfl⟩ := ih₁ h₂₁
          obtain ⟨rfl, rfl⟩ := ih₂ h₂₂
          exact ⟨rfl, rfl⟩
  | ite_true hb _ ih =>
      cases h₂ with
      | ite_true _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
      | ite_false hb' _ => exact absurd hb' hb
  | ite_false hb _ ih =>
      cases h₂ with
      | ite_true hb' _ => exact absurd hb hb'
      | ite_false _ h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | while_false hb =>
      cases h₂ with
      | while_false _ => exact ⟨rfl, rfl⟩
      | while_true hb' _ _ => exact absurd hb hb'
  | while_true hb _ _ ih₁ ih₂ =>
      cases h₂ with
      | while_false hb' => exact absurd hb' hb
      | while_true _ h₂₁ h₂₂ =>
          obtain ⟨rfl, rfl⟩ := ih₁ h₂₁
          obtain ⟨rfl, rfl⟩ := ih₂ h₂₂
          exact ⟨rfl, rfl⟩

/-- The frame conditions of a command between two states. -/
structure Frame (c : Com) (s s' : State) : Prop where
  vars : ∀ x, x ∉ c.mods → s'.vars x = s.vars x
  arrs : ∀ A, A ∉ c.amods → s'.arrs A = s.arrs A
  sizes : ∀ A, A ∉ c.allocs → (s'.arrs A).size = (s.arrs A).size

/-- **Frame lemma**: a command leaves untouched every register it does not assign, every array it
does not write, and the size of every array it does not allocate. -/
theorem BigStep.frame {c : Com} {s s' : State} {t : ℕ} (h : BigStep W c s s' t) :
    Frame c s s' := by
  induction h with
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | assign x e s =>
      refine ⟨fun y hy => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      simp only [Com.mods, List.mem_singleton] at hy
      simp [hy]
  | store A i e s =>
      refine ⟨fun _ _ => rfl, fun B hB => ?_, fun B _ => ?_⟩
      · simp only [Com.amods, List.mem_singleton] at hB
        simp [hB]
      · simp only [State.setArr_arrs]
        split_ifs with hBA
        · subst hBA; simp
        · rfl
  | alloc A k e s =>
      refine ⟨fun _ _ => rfl, fun B hB => ?_, fun B hB => ?_⟩
      · simp only [Com.amods, List.mem_singleton] at hB
        simp [hB]
      · simp only [Com.allocs, List.mem_singleton] at hB
        simp [hB]
  | seq _ _ ih₁ ih₂ =>
      refine ⟨fun x hx => ?_, fun A hA => ?_, fun A hA => ?_⟩
      · simp only [Com.mods, List.mem_append, not_or] at hx
        rw [ih₂.vars x hx.2, ih₁.vars x hx.1]
      · simp only [Com.amods, List.mem_append, not_or] at hA
        rw [ih₂.arrs A hA.2, ih₁.arrs A hA.1]
      · simp only [Com.allocs, List.mem_append, not_or] at hA
        rw [ih₂.sizes A hA.2, ih₁.sizes A hA.1]
  | ite_true _ _ ih =>
      refine ⟨fun x hx => ?_, fun A hA => ?_, fun A hA => ?_⟩
      · simp only [Com.mods, List.mem_append, not_or] at hx; exact ih.vars x hx.1
      · simp only [Com.amods, List.mem_append, not_or] at hA; exact ih.arrs A hA.1
      · simp only [Com.allocs, List.mem_append, not_or] at hA; exact ih.sizes A hA.1
  | ite_false _ _ ih =>
      refine ⟨fun x hx => ?_, fun A hA => ?_, fun A hA => ?_⟩
      · simp only [Com.mods, List.mem_append, not_or] at hx; exact ih.vars x hx.2
      · simp only [Com.amods, List.mem_append, not_or] at hA; exact ih.arrs A hA.2
      · simp only [Com.allocs, List.mem_append, not_or] at hA; exact ih.sizes A hA.2
  | while_false _ => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | while_true _ _ _ ih₁ ih₂ =>
      refine ⟨fun x hx => ?_, fun A hA => ?_, fun A hA => ?_⟩
      · simp only [Com.mods] at hx ih₂ ⊢
        rw [ih₂.vars x hx, ih₁.vars x hx]
      · simp only [Com.amods] at hA
        rw [ih₂.arrs A hA, ih₁.arrs A hA]
      · simp only [Com.allocs] at hA
        rw [ih₂.sizes A hA, ih₁.sizes A hA]

end Semantics

end MasekPaterson.WRAM
