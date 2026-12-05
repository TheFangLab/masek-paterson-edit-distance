# Masek–Paterson Edit Distance in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.0--rc2-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.37.0--rc2-purple)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![CI](https://github.com/TheFangLab/masek-paterson-edit-distance/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/TheFangLab/masek-paterson-edit-distance/actions/workflows/lean_action_ci.yml)

A Lean 4 / Mathlib formalization of the Masek–Paterson ("Four-Russians") algorithm for
unit-cost Levenshtein edit distance over a fixed alphabet. It proves the algorithm **correct**
and proves that it runs in **O(mn / log² n + m + n)** time on a word RAM; for m = n this is
O(n² / log² n). No `sorry`, no custom axioms.

## Main results

**1. Block decomposition is exact** (`Equivalence.lean`). Adjacent entries of the DP table differ
by −1, 0 or +1, and shifting a block's boundary by `k` shifts the whole block by `k`. So each
`t × t` block is a fixed function `blockStep` of its characters and boundary differences, and
chaining blocks gives the edit distance, for every block size `t > 0`:

```lean
theorem masekPatersonDist_eq_editDist :
    ∀ (t : ℕ) (ht : 0 < t) (u v : List α),
      masekPatersonDist t ht u v = editDist u v
```

**2. Running time on a word RAM** (`WRAM/`). The algorithm is a program of a deep-embedded word
RAM in which each operation costs the number of `W`-bit words of its operands. Words have
Θ(log(m+n)) bits and blocks have side t = Θ(log n). A preprocessing step tabulates `blockStep`
for every possible block, and each block is then answered by one table lookup. Two programs
are verified. They share the setup and the table and differ in how block boundaries are stored:

| Program | Boundaries | Cost per block | Total time | Theorem |
| :--- | :--- | :--- | :--- | :--- |
| `mpPackedProgram` | packed in one word per block side | O(1) | O(mn / log² n + m + n) | `masekPaterson_wordRAM_packed` |
| `mpProgram` | one array entry per DP cell | O(t) | O(mn / log n + m + n) | `masekPaterson_wordRAM` |

`mpPackedProgram` builds each table key arithmetically from packed words. The table output is
packed in base 3, so it is turned back into packed form with a second, smaller lookup table.
The main theorem, for an alphabet `{0, …, σ-1}`:

```lean
theorem masekPaterson_wordRAM_packed (σ : ℕ) (hσ : 0 < σ) :
    ∃ C : ℕ, ∀ (u v : List ℕ), (∀ a ∈ u, a < σ) → (∀ a ∈ v, a < σ) →
      ∀ W : ℕ, (3 * σ) ^ 4 * (3 * (u.length + v.length) + 4) < W →
        ∃ (s' : State) (T : ℕ), BigStep W mpPackedProgram (initState σ u v) s' T ∧
          s'.vars "res" = editDist u v ∧
          T * (Nat.log 2 v.length + 1) ^ 2 ≤
            C * (u.length * v.length +
              (u.length + v.length + 1) * (Nat.log 2 v.length + 1) ^ 2)
```

`masekPaterson_wordRAM` states the same for `mpProgram` with exponent 1. The `_fintype`
versions of both theorems apply to strings over any finite alphabet type.

**Scope.** The constant `C` depends on the alphabet size σ. The programs compute the distance
only (no alignment), with unit costs. The word RAM is a model defined in this project.

## Files

| File | Contents |
| :--- | :--- |
| `EditTrace.lean`, `Metric.lean` | `editDist` as minimum edit-script cost; metric space instance |
| `WagnerFischer.lean` | Wagner–Fischer DP and its correctness |
| `BlockTransition.lean`, `Equivalence.lean` | Step bounds, translation invariance, `blockStep`, result 1 |
| `WRAM/Basic.lean`, `WRAM/Logic.lean` | Word RAM syntax, cost semantics, program logic |
| `WRAM/Encoding.lean` … `WRAM/Setup.lean` | Table encoding, block DP, preprocessing, setup, main loop of `mpProgram` |
| `WRAM/Final.lean` | `mpProgram` and its time bound |
| `WRAM/Packed/*.lean` | Packed codes, initialisation, O(1) block step, `mpPackedProgram` and its time bound |
| `AxiomCheck.lean` | `#print axioms` for the main theorems |

## Build and verify

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
git clone https://github.com/TheFangLab/masek-paterson-edit-distance.git
cd masek-paterson-edit-distance
lake exe cache get                                      # prebuilt Mathlib
lake build                                              # check all proofs
LEAN_NUM_THREADS=1 lake env leanchecker MasekPaterson   # re-check with the kernel
```

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. CI checks this for
every declaration with [axiom-audit](https://github.com/leanprover-community/axiom-audit), and
also runs `leanchecker`.

The project pins Lean and Mathlib **v4.37.0-rc2** and will move to v4.37.0 when it is released.
Run `leanchecker` with v4.37.0-rc2 or later; with v4.36.0 it crashes when checking more than one
module.

## References

- W. J. Masek and M. S. Paterson, "A faster algorithm computing string edit distances,"
  *J. Comput. Syst. Sci.* 20(1):18–31, 1980.
- R. A. Wagner and M. J. Fischer, "The string-to-string correction problem,"
  *J. ACM* 21(1):168–173, 1974.

To cite this project, use [`CITATION.cff`](CITATION.cff) (GitHub's "Cite this repository" button).

## License

Copyright (c) 2026 Sun Yat-sen University. Released under the [Apache 2.0 License](LICENSE).
