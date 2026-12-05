/-
Copyright (c) 2026 Sun Yat-sen University. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MasekPaterson.EditTrace
import MasekPaterson.Metric
import MasekPaterson.WagnerFischer
import MasekPaterson.BlockTransition
import MasekPaterson.Equivalence
import MasekPaterson.WRAM.Examples
import MasekPaterson.WRAM.Encoding
import MasekPaterson.WRAM.Final
import MasekPaterson.WRAM.Packed.Final

/-!
# Axiom Verification (`#print axioms`)

This module audits the foundational axioms depended upon by every main theorem in the
`MasekPaterson` repository. All theorems rely exclusively on Lean's standard kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) — **zero `sorryAx` and zero custom axioms**.
-/

-- 1. Declarative Edit Distance & Metric Axioms (`EditTrace.lean`, `Metric.lean`)
#print axioms MasekPaterson.editDist_eq_zero
#print axioms MasekPaterson.editDist_comm
#print axioms MasekPaterson.editDist_triangle
#print axioms MasekPaterson.editDist_append_singleton
#print axioms MasekPaterson.WithLevenshtein.instMetricSpace

-- 2. Wagner–Fischer 2D DP Equivalence (`WagnerFischer.lean`)
#print axioms MasekPaterson.wagnerFischer_eq_editDist

-- 3. Finite `StepDiff`, Bounded Differences & Subgrid Translation Invariance (`BlockTransition.lean`)
#print axioms MasekPaterson.StepDiff.card_stepDiff
#print axioms MasekPaterson.evalSubgrid_boundedSteps
#print axioms MasekPaterson.evalSubgridTable_add_const
#print axioms MasekPaterson.evalSubgrid_add_const
#print axioms MasekPaterson.evalSubgrid_eq_blockStep

-- 4. Tiled Masek–Paterson Block State-Transition Equivalence (`Equivalence.lean`)
#print axioms MasekPaterson.blockStep_curl_zero
#print axioms MasekPaterson.masekPatersonDist_eq_wagnerFischer
#print axioms MasekPaterson.masekPatersonDist_eq_editDist

-- 5. Deep-Embedded Word RAM (`WRAM/Basic.lean`, `WRAM/Logic.lean`, `WRAM/Examples.lean`)
#print axioms MasekPaterson.WRAM.BigStep.det
#print axioms MasekPaterson.WRAM.Runs.bigStep
#print axioms MasekPaterson.WRAM.runs_while
#print axioms MasekPaterson.WRAM.Examples.sumProg_runs

-- 6. Masek–Paterson as a word-RAM program: correctness and O(mn / log n) time (`WRAM/*.lean`)
#print axioms MasekPaterson.WRAM.block_eq_global
#print axioms MasekPaterson.WRAM.runs_blockProg
#print axioms MasekPaterson.WRAM.runs_preprocess
#print axioms MasekPaterson.WRAM.entry_block
#print axioms MasekPaterson.WRAM.runs_mainPhase
#print axioms MasekPaterson.WRAM.runs_setup
#print axioms MasekPaterson.WRAM.runs_mpProgram
#print axioms MasekPaterson.WRAM.totalCost_bound
#print axioms MasekPaterson.WRAM.masekPaterson_wordRAM
#print axioms MasekPaterson.WRAM.masekPaterson_wordRAM_fintype

-- 7. Packed boundaries: correctness and O(mn / log² n) time (`WRAM/Packed/*.lean`)
#print axioms MasekPaterson.WRAM.conv3_packF
#print axioms MasekPaterson.WRAM.entry_out
#print axioms MasekPaterson.WRAM.runs_pBlock
#print axioms MasekPaterson.WRAM.runs_packedPhase
#print axioms MasekPaterson.WRAM.runs_mpPackedProgram
#print axioms MasekPaterson.WRAM.packedTotalCost_bound
#print axioms MasekPaterson.WRAM.masekPaterson_wordRAM_packed
#print axioms MasekPaterson.WRAM.masekPaterson_wordRAM_packed_fintype
