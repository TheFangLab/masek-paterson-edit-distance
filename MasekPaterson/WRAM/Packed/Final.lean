/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.WRAM.Final
import MasekPaterson.WRAM.Packed.Loop

/-!
# The Packed Variant: `O(mn / log² n)` on the Word RAM

`mpPackedProgram = setup ;; preprocess ;; packedPhase` reuses the setup and the lookup table of
`mpProgram`, but keeps every block boundary packed in one machine word, so that each of the
`O(mn / log² n)` blocks costs `O(1)` word operations (`Packed/Loop.lean`).

* `runs_mpPackedProgram`: the program computes `editDist u v` within `packedTotalCost σ |u| |v|`.
* `packedTotalCost_bound`:
  `packedTotalCost σ m n * (log₂ n + 1)² ≤ C(σ) * (m n + (m + n + 1) (log₂ n + 1)²)`.
* `masekPaterson_wordRAM_packed` (and `_fintype`): the main theorem, `T = O(mn / log² n + m + n)`.
-/

namespace MasekPaterson.WRAM

variable {W : ℕ}

/-! ### The packed main phase -/

/-- Conversion table, column words, all block rows, final sum. -/
def packedPhase : Com := convInit ;; colInit ;; forUp "bi" "nbr" pRow ;; pSum

/-- Cost bound of the packed main phase. -/
def packedCost (t m n : ℕ) : ℕ :=
  convCost t + colInitCost t n + ((m + t - 1) / t * (pRowCost t n + 8) + 6) + pSumCost t n

theorem runs_packedPhase {σ t : ℕ} {u v : List ℕ} (hb : MainBounds W σ t u.length v.length)
    (hu : ∀ a ∈ u, a < σ) (hv : ∀ a ∈ v, a < σ) {s : State} (hpre : MainPre σ t u v s) :
    Runs W packedPhase s (fun s' => s'.vars "res" = editDist u v)
      (packedCost t u.length v.length) := by
  have ht := hb.pb.t_pos
  have ht1 := hb.pb.t1_le
  have hK := hb.pb.K_lt
  have hmn := hb.mn
  have hmb := ceil_le (n := u.length) ht
  refine runs_seq (T₂ := colInitCost t v.length +
      (((u.length + t - 1) / t * (pRowCost t v.length + 8) + 6) + pSumCost t v.length))
    (runs_convInit hb hpre) ?_ |>.mono (fun _ h => h) (by unfold packedCost; omega)
  rintro s₁ ⟨hc₁, hcv₁, -⟩
  refine runs_seq (runs_colInit hb hv hc₁) ?_
  rintro s₂ ⟨hc₂, hcv₂, hsz₂, hvh₂⟩
  have hP : PCtx σ t u v s₂ :=
    ⟨hc₂, fun y hy => by rw [hcv₂]; exact hcv₁ y hy, fun j hj => (hvh₂ j hj).1, hsz₂⟩
  refine runs_seq (runs_forUp (W := W) (i := "bi") (hi := "nbr") (body := pRow)
    (c := pRowCost t v.length) (by decide) (by decide) (by decide)
    (PRowInv σ t u v) hc₂.hnbr (by omega) (by omega) ?_ ?_ ?_) ?_
  · rintro k s' val ⟨h1, h2⟩
    exact ⟨h1.setVar (by decide) val, by simpa using h2⟩
  · refine ⟨hP, fun j hj => ?_⟩
    have hC := ceil_lt ht hj
    rw [(hvh₂ j hj).2, zero_mul, Nat.zero_min]
    unfold hpRow twos
    refine packF_congr (fun k hk => (ghcode_zero_row u v ?_).symm)
    simp only [cwid] at hk
    omega
  · rintro k hk s' hI hkv -
    exact runs_pRow hb hu hv hk hI hkv
  rintro s₃ ⟨⟨hc₃, hhp₃⟩, -, -⟩
  refine runs_pSum hb hc₃ (fun j hj => ?_)
  have hfull : min ((u.length + t - 1) / t * t) u.length = u.length := by
    have := le_ceil_mul (n := u.length) ht; omega
  rw [hhp₃ j hj, hfull]

/-! ### The whole program -/

/-- The packed Masek–Paterson program. -/
def mpPackedProgram : Com := setup ;; preprocess ;; packedPhase

/-- Total cost bound of `mpPackedProgram`. -/
def packedTotalCost (σ m n : ℕ) : ℕ :=
  (paramL σ n * 12 + paramT σ n * 24 + 100) + preCost σ (paramT σ n) +
    packedCost (paramT σ n) m n

theorem runs_mpPackedProgram {σ : ℕ} (hσ : 0 < σ) {u v : List ℕ} (hu : ∀ a ∈ u, a < σ)
    (hv : ∀ a ∈ v, a < σ) (hW : WordOK W σ u.length v.length) :
    Runs W mpPackedProgram (initState σ u v) (fun s => s.vars "res" = editDist u v)
      (packedTotalCost σ u.length v.length) := by
  have hb := hW.mainBounds hσ
  refine (runs_seq (T₂ := preCost σ (paramT σ v.length) +
      packedCost (paramT σ v.length) u.length v.length)
    (runs_setup hσ hW (s := initState σ u v) (by simp [initState])
    (by simp [initState]) (by simp [initState])) ?_).mono (fun _ h => h)
    (by unfold packedTotalCost; omega)
  intro s₁ h₁
  refine runs_seq (runs_preprocess hb.pb h₁.hB h₁.hP h₁.hT3 h₁.ht h₁.ht1 h₁.hK).frame ?_
  rintro s₂ ⟨⟨hpre, htab⟩, hf⟩
  refine runs_packedPhase hb hu hv ⟨hpre, htab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf.vars "m" (by decide), h₁.hm]
  · rw [hf.vars "n" (by decide), h₁.hn]
  · rw [hf.vars "nbr" (by decide), h₁.hnbr]
  · rw [hf.vars "nbc" (by decide), h₁.hnbc]
  · rw [hf.arrs "u" (by decide), h₁.arrs]; simp [initState]
  · rw [hf.arrs "v" (by decide), h₁.arrs]; simp [initState]

/-! ### The asymptotic bound -/

/-- The constant of the packed time bound, for alphabet size `σ`. -/
def packedConst (σ : ℕ) : ℕ :=
  544 * ((Nat.log 2 ((3 * σ) ^ 4) + 1) * (Nat.log 2 ((3 * σ) ^ 4) + 1)) + 400 * (3 * σ) ^ 4 +
    600

/-- The arithmetic behind the packed bound, with every quantity abstracted. -/
theorem packed_cost_arith {m n ℓ t L b g R Cn TS E : ℕ} (htp : 0 < t) (hℓt : ℓ ≤ 2 * g * t)
    (htℓ : t ≤ ℓ) (htn : t ≤ n + 1) (hLt : L ≤ t) (hb1 : 1 ≤ b)
    (hTS : TS * ((t + 1) * (t + 1)) ≤ 2 * (n + b)) (hE : E ≤ TS) (hR : R * t ≤ m + t)
    (hC : Cn * t ≤ n + t) (hRm : R ≤ m) (hCn : Cn ≤ n) :
    ((L * 12 + t * 24 + 100) + (TS * (150 * (t + 1) * (t + 1) + 9) + 4 * t + 21) +
        ((E * 24 + 12) + (Cn * (48 * t + 48) + 2 * n + 12) +
          (R * ((Cn * 68 + 48 * t + 36) + 8) + 6) + (Cn * (20 * t + 28) + 14))) * (ℓ * ℓ) ≤
      (544 * (g * g) + 400 * b + 600) * (m * n + (m + n + 1) * (ℓ * ℓ)) := by
  set S := m * n + (m + n + 1) * (ℓ * ℓ) with hSdef
  have hS : (m + n + 1) * (ℓ * ℓ) ≤ S := Nat.le_add_left _ _
  have hℓ1 : 1 ≤ ℓ := by omega
  have hlin : (L * 12 + t * 24 + 100) + (TS * (150 * (t + 1) * (t + 1) + 9) + 4 * t + 21) +
        ((E * 24 + 12) + (Cn * (48 * t + 48) + 2 * n + 12) +
          (R * ((Cn * 68 + 48 * t + 36) + 8) + 6) + (Cn * (20 * t + 28) + 14)) ≤
      400 * (b * (m + n + 1)) + 600 * (m + n + 1) + 68 * (R * Cn) := by
    have h1 : 150 * (t + 1) * (t + 1) + 9 ≤ 159 * ((t + 1) * (t + 1)) := by nlinarith
    have h2 : TS * (150 * (t + 1) * (t + 1) + 9) ≤ 159 * (TS * ((t + 1) * (t + 1))) := by
      have := Nat.mul_le_mul_left TS h1
      nlinarith
    have h3 : TS ≤ TS * ((t + 1) * (t + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
    have h4 : n + b ≤ b * (m + n + 1) := by nlinarith
    have e1 : Cn * (48 * t + 48) = 48 * (Cn * t) + 48 * Cn := by ring
    have e2 : R * ((Cn * 68 + 48 * t + 36) + 8) = 68 * (R * Cn) + 48 * (R * t) + 44 * R := by
      ring
    have e3 : Cn * (20 * t + 28) = 20 * (Cn * t) + 28 * Cn := by ring
    rw [e1, e2, e3]
    omega
  have hmt : (m + t) * (n + t) ≤ m * n + 2 * ((m + n + 1) * ℓ) := by
    have e1 : m * t ≤ m * ℓ := Nat.mul_le_mul_left _ htℓ
    have e2 : t * n ≤ ℓ * n := Nat.mul_le_mul_right _ htℓ
    have e3 : t * t ≤ ℓ * (n + 1) := Nat.mul_le_mul htℓ htn
    nlinarith
  have hℓℓ : (m + n + 1) * ℓ ≤ (m + n + 1) * (ℓ * ℓ) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hℓ1)
  have hY : (m + t) * (n + t) ≤ 2 * S := by omega
  have hRC : R * Cn * (ℓ * ℓ) ≤ 4 * (g * g) * (2 * S) := by
    have e1 : ℓ * ℓ ≤ (2 * g * t) * (2 * g * t) := Nat.mul_le_mul hℓt hℓt
    have e2 : (R * t) * (Cn * t) ≤ (m + t) * (n + t) := Nat.mul_le_mul hR hC
    calc R * Cn * (ℓ * ℓ) ≤ R * Cn * ((2 * g * t) * (2 * g * t)) := Nat.mul_le_mul_left _ e1
      _ = 4 * (g * g) * ((R * t) * (Cn * t)) := by ring
      _ ≤ 4 * (g * g) * ((m + t) * (n + t)) := Nat.mul_le_mul_left _ e2
      _ ≤ 4 * (g * g) * (2 * S) := Nat.mul_le_mul_left _ hY
  have hbS : b * (m + n + 1) * (ℓ * ℓ) ≤ b * S := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hS
  calc _ ≤ (400 * (b * (m + n + 1)) + 600 * (m + n + 1) + 68 * (R * Cn)) * (ℓ * ℓ) :=
        Nat.mul_le_mul_right _ hlin
    _ = 400 * (b * (m + n + 1) * (ℓ * ℓ)) + 600 * ((m + n + 1) * (ℓ * ℓ)) +
          68 * (R * Cn * (ℓ * ℓ)) := by ring
    _ ≤ 400 * (b * S) + 600 * S + 68 * (4 * (g * g) * (2 * S)) := by omega
    _ = (544 * (g * g) + 400 * b + 600) * S := by ring

theorem three_pow_le_tableSize {σ : ℕ} (hσ : 0 < σ) (t : ℕ) : 3 ^ t ≤ tableSize σ t := by
  unfold tableSize
  calc 3 ^ t ≤ (3 * σ) ^ t := Nat.pow_le_pow_left (by omega) t
    _ ≤ (3 * σ) ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (t + 1) ^ 2 * (3 * σ) ^ (2 * t) := Nat.le_mul_of_pos_left _ (by positivity)

theorem packedTotalCost_bound {σ : ℕ} (hσ : 0 < σ) (m n : ℕ) :
    packedTotalCost σ m n * ((Nat.log 2 n + 1) * (Nat.log 2 n + 1)) ≤
      packedConst σ * (m * n + (m + n + 1) * ((Nat.log 2 n + 1) * (Nat.log 2 n + 1))) := by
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
  unfold packedTotalCost packedCost preCost convCost colInitCost pRowCost pSumCost packedConst
  exact packed_cost_arith htp (log_two_le_paramT hσ n) htℓ htn (le_max_right _ _)
    (b4_gt_one hσ).le hTS (three_pow_le_tableSize hσ _) hR hC (ceil_le htp) (ceil_le htp)

/-! ### The main theorem -/

/-- **Masek–Paterson with packed boundaries on the word RAM.** For every alphabet size `σ` there
is a constant `C` such that for all strings `u`, `v` over `{0, …, σ-1}` and every word capacity
`W > (3σ)^4 (3(|u| + |v|) + 4)`, the program `mpPackedProgram` started on `initState σ u v`
terminates with `res = editDist u v` after `T` steps, where

  `T · (log₂ |v| + 1)² ≤ C · (|u| |v| + (|u| + |v| + 1)(log₂ |v| + 1)²)`,

that is, `T = O(|u| |v| / log² |v| + |u| + |v|)`. -/
theorem masekPaterson_wordRAM_packed (σ : ℕ) (hσ : 0 < σ) :
    ∃ C : ℕ, ∀ (u v : List ℕ), (∀ a ∈ u, a < σ) → (∀ a ∈ v, a < σ) →
      ∀ W : ℕ, (3 * σ) ^ 4 * (3 * (u.length + v.length) + 4) < W →
        ∃ (s' : State) (T : ℕ), BigStep W mpPackedProgram (initState σ u v) s' T ∧
          s'.vars "res" = editDist u v ∧
          T * (Nat.log 2 v.length + 1) ^ 2 ≤
            C * (u.length * v.length +
              (u.length + v.length + 1) * (Nat.log 2 v.length + 1) ^ 2) := by
  refine ⟨packedConst σ, fun u v hu hv W hW => ?_⟩
  obtain ⟨s', T, hexec, hT, hres⟩ := runs_mpPackedProgram hσ hu hv hW
  refine ⟨s', T, hexec, hres, ?_⟩
  rw [sq]
  exact le_trans (Nat.mul_le_mul_right _ hT) (packedTotalCost_bound hσ _ _)

/-- **The packed variant over any finite alphabet**, encoded by `Fintype.equivFin`:
`T = O(|u| |v| / log² |v| + |u| + |v|)`. -/
theorem masekPaterson_wordRAM_packed_fintype (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    ∃ C : ℕ, ∀ (u v : List α), ∀ W : ℕ,
      (3 * Fintype.card α) ^ 4 * (3 * (u.length + v.length) + 4) < W →
        ∃ (s' : State) (T : ℕ),
          BigStep W mpPackedProgram (initState (Fintype.card α)
            (u.map (fun a => (Fintype.equivFin α a : ℕ)))
            (v.map (fun a => (Fintype.equivFin α a : ℕ)))) s' T ∧
          s'.vars "res" = editDist u v ∧
          T * (Nat.log 2 v.length + 1) ^ 2 ≤
            C * (u.length * v.length +
              (u.length + v.length + 1) * (Nat.log 2 v.length + 1) ^ 2) := by
  obtain ⟨C, hC⟩ := masekPaterson_wordRAM_packed (Fintype.card α) Fintype.card_pos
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
