/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Setup
import MasekPaterson.WagnerFischer

/-!
# The Masek-Paterson Algorithm on the Word RAM: Main Theorem

`mpProgram = setup ;; preprocess ;; mainPhase` is a concrete program of the deep-embedded word
RAM (`MasekPaterson.WRAM.Com`). It is run from `initState σ u v`, in which the strings are
stored as the arrays `u`, `v` and the registers `sg`, `m`, `n` hold `σ`, `|u|`, `|v|`.

* `runs_mpProgram`: the program terminates with `res = editDist u v` within
  `totalCost σ |u| |v|` steps, if the words are large enough (`WordOK`).
* `totalCost_bound`: `totalCost σ m n * (log₂ n + 1) ≤ C(σ) * (m n + (m + n + 1) (log₂ n + 1))`,
  i.e. `totalCost = O(m n / log n + m + n)` for every fixed alphabet size.
* `masekPaterson_wordRAM`: both together, stated directly with the big-step semantics.
* `masekPaterson_wordRAM_fintype`: the same for strings over any finite alphabet `α`, encoded
  into `Fin (card α)` by `Fintype.equivFin`.
-/

namespace MasekPaterson.WRAM

/-! ### The program and its input -/

/-- The Masek-Paterson program. -/
def mpProgram : Com := setup ;; preprocess ;; mainPhase

/-- Initial state: strings in the arrays `u` and `v`, alphabet size and lengths in registers. -/
def initState (σ : ℕ) (u v : List ℕ) : State where
  vars := fun x => if x = "sg" then σ else if x = "m" then u.length else
    if x = "n" then v.length else 0
  arrs := fun A => if A = "u" then RArr.ofList u else if A = "v" then RArr.ofList v else
    RArr.empty

/-- Total cost bound of `mpProgram`. -/
def totalCost (σ m n : ℕ) : ℕ :=
  (paramL σ n * 12 + paramT σ n * 24 + 100) + preCost σ (paramT σ n) +
    mainCost (paramT σ n) m n

/-! ### Correctness and cost of the whole program -/

theorem runs_mpProgram {W σ : ℕ} (hσ : 0 < σ) {u v : List ℕ} (hu : ∀ a ∈ u, a < σ)
    (hv : ∀ a ∈ v, a < σ) (hW : WordOK W σ u.length v.length) :
    Runs W mpProgram (initState σ u v) (fun s => s.vars "res" = editDist u v)
      (totalCost σ u.length v.length) := by
  have hb := hW.mainBounds hσ
  refine (runs_seq (T₂ := preCost σ (paramT σ v.length) +
      mainCost (paramT σ v.length) u.length v.length)
    (runs_setup hσ hW (s := initState σ u v) (by simp [initState])
    (by simp [initState]) (by simp [initState])) ?_).mono (fun _ h => h)
    (by unfold totalCost; omega)
  intro s₁ h₁
  refine runs_seq (runs_preprocess hb.pb h₁.hB h₁.hP h₁.hT3 h₁.ht h₁.ht1 h₁.hK).frame ?_
  rintro s₂ ⟨⟨hpre, htab⟩, hf⟩
  refine runs_mainPhase hb hu hv ⟨hpre, htab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.vars "m" (by decide), h₁.hm]
  · rw [hf.vars "n" (by decide), h₁.hn]
  · rw [hf.vars "nbr" (by decide), h₁.hnbr]
  · rw [hf.vars "nbc" (by decide), h₁.hnbc]
  · rw [hf.arrs "u" (by decide), h₁.arrs]; simp [initState]
  · rw [hf.arrs "v" (by decide), h₁.arrs]; simp [initState]

/-! ### The asymptotic bound -/

/-- The constant of the time bound, for alphabet size `σ`. -/
def mpConst (σ : ℕ) : ℕ := 800 * (Nat.log 2 ((3 * σ) ^ 4) + 1) + 400 * (3 * σ) ^ 4 + 300

/-- The arithmetic behind the bound, with every quantity abstracted. -/
theorem cost_arith {m n ℓ t L b g R Cn TS : ℕ} (htp : 0 < t) (hℓt : ℓ ≤ 2 * g * t)
    (htℓ : t ≤ ℓ) (htn : t ≤ n + 1) (hLt : L ≤ t) (hb1 : 1 ≤ b)
    (hTS : TS * ((t + 1) * (t + 1)) ≤ 2 * (n + b)) (hR : R * t ≤ m + t) (hC : Cn * t ≤ n + t) :
    ((L * 12 + t * 24 + 100) + (TS * (150 * (t + 1) * (t + 1) + 9) + 4 * t + 21) +
        (R * ((Cn * (120 * t + 78) + 11 * t + 22) + 8) + 14 * n + t + 30)) * ℓ ≤
      (800 * g + 400 * b + 300) * (m * n + (m + n + 1) * ℓ) := by
  set S := m * n + (m + n + 1) * ℓ
  have hS : (m + n + 1) * ℓ ≤ S := Nat.le_add_left _ _
  have hpre : TS * (150 * (t + 1) * (t + 1) + 9) + 4 * t + 21 ≤ (318 * b + 25) * (m + n + 1) := by
    have h1 : 150 * (t + 1) * (t + 1) + 9 ≤ 159 * ((t + 1) * (t + 1)) := by nlinarith
    have h2 : TS * (150 * (t + 1) * (t + 1) + 9) ≤ TS * (159 * ((t + 1) * (t + 1))) :=
      Nat.mul_le_mul_left _ h1
    have h4 : n + b ≤ b * (m + n + 1) := by nlinarith
    nlinarith
  have hblk : R * ((Cn * (120 * t + 78) + 11 * t + 22) + 8) ≤
      198 * (R * Cn * t) + 41 * (R * t) := by
    have e1 : R * Cn ≤ R * Cn * t := Nat.le_mul_of_pos_right _ htp
    have e2 : R ≤ R * t := Nat.le_mul_of_pos_right _ htp
    nlinarith
  have hmt : (m + t) * (n + t) ≤ m * n + 2 * ((m + n + 1) * ℓ) := by
    have e1 : m * t ≤ m * ℓ := Nat.mul_le_mul_left _ htℓ
    have e2 : t * n ≤ ℓ * n := Nat.mul_le_mul_right _ htℓ
    have e3 : t * t ≤ ℓ * (n + 1) := Nat.mul_le_mul htℓ htn
    nlinarith
  have hRC : R * Cn * t * ℓ ≤ 2 * g * (m * n + 2 * ((m + n + 1) * ℓ)) := by
    have e1 : R * Cn * t * ℓ ≤ R * Cn * t * (2 * g * t) := Nat.mul_le_mul_left _ hℓt
    have e2 : (R * t) * (Cn * t) ≤ (m + t) * (n + t) := Nat.mul_le_mul hR hC
    have e3 : 2 * g * ((m + t) * (n + t)) ≤ 2 * g * (m * n + 2 * ((m + n + 1) * ℓ)) :=
      Nat.mul_le_mul_left _ hmt
    have e4 : R * Cn * t * (2 * g * t) = 2 * g * ((R * t) * (Cn * t)) := by ring
    have e5 : 2 * g * ((R * t) * (Cn * t)) ≤ 2 * g * ((m + t) * (n + t)) :=
      Nat.mul_le_mul_left _ e2
    omega
  have hRt : R * t * ℓ ≤ S := (Nat.mul_le_mul_right _ (by omega)).trans hS
  have hlin : (L * 12 + t * 24 + 100) + (14 * n + t + 30) ≤ 200 * (m + n + 1) := by omega
  have hY : m * n + 2 * ((m + n + 1) * ℓ) ≤ 2 * S := by omega
  have hgY : 2 * g * (m * n + 2 * ((m + n + 1) * ℓ)) ≤ 2 * g * (2 * S) :=
    Nat.mul_le_mul_left _ hY
  calc ((L * 12 + t * 24 + 100) + (TS * (150 * (t + 1) * (t + 1) + 9) + 4 * t + 21) +
        (R * ((Cn * (120 * t + 78) + 11 * t + 22) + 8) + 14 * n + t + 30)) * ℓ
      ≤ ((225 + 318 * b) * (m + n + 1) + (198 * (R * Cn * t) + 41 * (R * t))) * ℓ := by
        apply Nat.mul_le_mul_right; nlinarith
    _ = (225 + 318 * b) * ((m + n + 1) * ℓ) + 198 * (R * Cn * t * ℓ) + 41 * (R * t * ℓ) := by
        ring
    _ ≤ (225 + 318 * b) * S + 198 * (2 * g * (2 * S)) + 41 * S :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hS)
          (Nat.mul_le_mul_left _ (hRC.trans hgY))) (Nat.mul_le_mul_left _ hRt)
    _ ≤ (800 * g + 400 * b + 300) * S := by nlinarith [Nat.zero_le (g * S), Nat.zero_le (b * S)]

theorem totalCost_bound {σ : ℕ} (hσ : 0 < σ) (m n : ℕ) :
    totalCost σ m n * (Nat.log 2 n + 1) ≤
      mpConst σ * (m * n + (m + n + 1) * (Nat.log 2 n + 1)) := by
  obtain ⟨htℓ, htn⟩ := paramT_le_log hσ n
  have htp := paramT_pos σ n
  have hTS : tableSize σ (paramT σ n) * ((paramT σ n + 1) * (paramT σ n + 1)) ≤
      2 * (n + (3 * σ) ^ 4) := by
    refine le_of_eq_of_le ?_ (tableSize_le hσ n)
    unfold tableSize; ring
  have hR : (m + paramT σ n - 1) / paramT σ n * paramT σ n ≤ m + paramT σ n :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  have hC : (n + paramT σ n - 1) / paramT σ n * paramT σ n ≤ n + paramT σ n :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  exact cost_arith htp (log_two_le_paramT hσ n) htℓ htn (le_max_right _ _)
    (b4_gt_one hσ).le hTS hR hC

/-! ### The main theorem -/

/-- **Masek-Paterson on the word RAM.** For every alphabet size `σ` there is a constant `C` such
that for all strings `u`, `v` over `{0, …, σ-1}` and every word capacity `W` with
`W > (3σ)^4 (3(|u| + |v|) + 4)`, the program `mpProgram` started on `initState σ u v` terminates
in a state whose register `res` holds `editDist u v`, after a number of steps `T` with

  `T · (log₂ |v| + 1) ≤ C · (|u| |v| + (|u| + |v| + 1)(log₂ |v| + 1))`,

that is, `T = O(|u| |v| / log |v| + |u| + |v|)`. -/
theorem masekPaterson_wordRAM (σ : ℕ) (hσ : 0 < σ) :
    ∃ C : ℕ, ∀ (u v : List ℕ), (∀ a ∈ u, a < σ) → (∀ a ∈ v, a < σ) →
      ∀ W : ℕ, (3 * σ) ^ 4 * (3 * (u.length + v.length) + 4) < W →
        ∃ (s' : State) (T : ℕ), BigStep W mpProgram (initState σ u v) s' T ∧
          s'.vars "res" = editDist u v ∧
          T * (Nat.log 2 v.length + 1) ≤
            C * (u.length * v.length + (u.length + v.length + 1) * (Nat.log 2 v.length + 1)) := by
  refine ⟨mpConst σ, fun u v hu hv W hW => ?_⟩
  obtain ⟨s', T, hexec, hT, hres⟩ := runs_mpProgram hσ hu hv hW
  refine ⟨s', T, hexec, hres, le_trans (Nat.mul_le_mul_right _ hT) (totalCost_bound hσ _ _)⟩

/-! ### Arbitrary finite alphabets -/

section Alphabet

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem wfScanRow_map {f : α → β} (hf : Function.Injective f) (a : α) :
    ∀ (diag left : ℕ) (v : List α) (row : List ℕ),
      wfScanRow (f a) diag left (v.map f) row = wfScanRow a diag left v row
  | _, _, [], _ => by simp [wfScanRow]
  | _, _, _ :: _, [] => by simp [wfScanRow]
  | diag, left, b :: bs, t :: ts => by
      simp only [List.map_cons, wfScanRow, wfStep, subCost, hf.eq_iff]
      rw [wfScanRow_map hf a]

theorem wfFinalRow_map {f : α → β} (hf : Function.Injective f) (u v : List α) :
    wfFinalRow (u.map f) (v.map f) = wfFinalRow u v := by
  unfold wfFinalRow
  rw [List.foldl_map]
  have hinit : wfInitFullRow (v.map f) = wfInitFullRow v := by simp [wfInitFullRow]
  rw [hinit]
  congr 1
  funext row a
  cases row with
  | nil => rfl
  | cons d₀ ts => simp only [wfNextFullRow, wfScanRow_map hf]

/-- Edit distance is invariant under injective renaming of the alphabet. -/
theorem editDist_map {f : α → β} (hf : Function.Injective f) (u v : List α) :
    editDist (u.map f) (v.map f) = editDist u v := by
  rw [← wagnerFischer_eq_editDist, ← wagnerFischer_eq_editDist]
  unfold wagnerFischer
  rw [wfFinalRow_map hf]

end Alphabet

/-- **Masek-Paterson on the word RAM, any finite alphabet.** Strings over a finite type `α` are
encoded by `Fintype.equivFin`; the same program computes their edit distance within
`O(|u| |v| / log |v| + |u| + |v|)` steps. -/
theorem masekPaterson_wordRAM_fintype (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    ∃ C : ℕ, ∀ (u v : List α), ∀ W : ℕ,
      (3 * Fintype.card α) ^ 4 * (3 * (u.length + v.length) + 4) < W →
        ∃ (s' : State) (T : ℕ),
          BigStep W mpProgram (initState (Fintype.card α)
            (u.map (fun a => (Fintype.equivFin α a : ℕ)))
            (v.map (fun a => (Fintype.equivFin α a : ℕ)))) s' T ∧
          s'.vars "res" = editDist u v ∧
          T * (Nat.log 2 v.length + 1) ≤
            C * (u.length * v.length + (u.length + v.length + 1) * (Nat.log 2 v.length + 1)) := by
  obtain ⟨C, hC⟩ := masekPaterson_wordRAM (Fintype.card α) Fintype.card_pos
  refine ⟨C, fun u v W hW => ?_⟩
  set e : α → ℕ := fun a => (Fintype.equivFin α a : ℕ)
  have he : Function.Injective e := fun a b h =>
    (Fintype.equivFin α).injective (Fin.ext h)
  have hlt : ∀ (w : List α), ∀ x ∈ w.map e, x < Fintype.card α := by
    intro w x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact (Fintype.equivFin α a).isLt
  obtain ⟨s', T, hexec, hres, hT⟩ := hC (u.map e) (v.map e) (hlt u) (hlt v) W
    (by simpa using hW)
  refine ⟨s', T, hexec, by rw [hres, editDist_map he], by simpa using hT⟩

end MasekPaterson.WRAM
