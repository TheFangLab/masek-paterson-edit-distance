# Masek–Paterson Block State-Transition Equivalence in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.37.0--rc2-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.37.0--rc2-purple)](https://github.com/leanprover-community/mathlib4)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)
[![CI](https://github.com/TheFangLab/masek-paterson-edit-distance/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/TheFangLab/masek-paterson-edit-distance/actions/workflows/lean_action_ci.yml)

A complete, axiom-clean **Lean 4** formalization (over **Mathlib4 v4.37.0-rc2**) of the **Masek–Paterson ("Four-Russians") Block State-Transition Equivalence Theorem** for unit-cost Levenshtein edit distance, bridging:

1. **Declarative Edit Scripts (`EditTrace`)** and the **Metric Space** structure on `WithLevenshtein α`,
2. **2D Wagner–Fischer Dynamic Programming (`wagnerFischer`)**, and
3. **Tiled Masek–Paterson Evaluation (`masekPatersonDist`)** operating exclusively via the zero-anchored finite-domain block transition operator `blockStep` over `StepDiff = {-1, 0, +1}`.

---

## Mathematical Overview

Given two strings $u \in \Sigma^m$ and $v \in \Sigma^n$ over an alphabet $\alpha$ with decidable equality (`[DecidableEq α]`), the Wagner–Fischer dynamic programming table $D(i, j) = \mathrm{editDist}(u_{0..i}, v_{0..j})$ satisfies

$$D(i+1, j+1) = \min\bigl(D(i, j+1) + 1,\; D(i+1, j) + 1,\; D(i, j) + [u_i \neq v_j]\bigr).$$

Masek and Paterson (1980) observed two structural properties that allow $O(mn / \log n)$ evaluation on the word/lookup RAM via $t \times t$ subgrid tiling:

1. **Bounded Adjacent Step Differences (`StepDiff`)**: Every horizontal difference $D(i, j+1) - D(i, j)$ and vertical difference $D(i+1, j) - D(i, j)$ lies in $\{-1, 0, +1\}$, a finite set of cardinality $3$.
2. **Subgrid Translation Invariance (over $\mathbb{Z}$)**: Shifting the top-left corner and top/left boundaries of any $r \times c$ subgrid by an integer offset $+k \in \mathbb{Z}$ shifts **every** cell of the subgrid by $+k$:
   $$\mathcal{G}(d_0 + k,\; L + k,\; T + k,\; u_{\mathrm{blk}},\; v_{\mathrm{blk}}) = \mathcal{G}(d_0,\; L,\; T,\; u_{\mathrm{blk}},\; v_{\mathrm{blk}}) + k.$$
   *(Formulating subgrid evaluation over $\mathbb{Z}$ rather than saturating $\mathbb{N}$ is essential because zero-anchoring a block whose incoming `StepDiff`s contain `-1` produces negative intermediate boundary entries.)*

Consequently, anchoring any $r \times c$ block at $0$ yields a pure finite-domain operator

$$\mathrm{blockStep} : \Sigma^r \times \{-1,0,1\}^r \times \Sigma^c \times \{-1,0,1\}^c \longrightarrow \{-1,0,1\}^c \times \{-1,0,1\}^r$$

independent of the block's absolute offset $D(i_0, j_0)$. Tiling $u$ and $v$ into blocks of size $\le t$ (naturally handling non-divisible boundary blocks of size $1 \le r, c \le t$) and propagating `StepDiff` vectors strictly through `blockStep` recovers the exact Levenshtein distance:

```lean
theorem masekPatersonDist_eq_editDist {α : Type*} [DecidableEq α] :
    ∀ (t : ℕ) (ht : 0 < t) (u v : List α),
      masekPatersonDist t ht u v = editDist u v
```

---

## Repository Architecture

```text
masek-paterson-edit-distance/
├── MasekPaterson.lean                 # Root library umbrella import
├── MasekPaterson/
│   ├── EditTrace.lean                 # Inductive unit-cost edit scripts & minimum editDist
│   ├── Metric.lean                    # WithLevenshtein wrapper & Mathlib MetricSpace instance
│   ├── WagnerFischer.lean             # Computable 2D DP recurrence & wagnerFischer_eq_editDist
│   ├── BlockTransition.lean           # StepDiff (card = 3), translation invariance & blockStep
│   ├── Equivalence.lean               # Tiled masekPatersonDist, curl-zero & main equivalence
│   ├── WRAM/                          # The algorithm as a word-RAM program, with its running time
│   │   ├── Basic.lean                 # Word RAM syntax, big-step semantics with costs, frame lemma
│   │   ├── Logic.lean                 # Runs (correctness + time) rules, while/for loop rules
│   │   ├── Examples.lean              # A small worked example (array sum)
│   │   ├── Encoding.lean              # Packing block inputs/outputs into table keys and entries
│   │   ├── BlockDP.lean               # Anchored block DP on difference codes = global DP codes
│   │   ├── Loops.lean                 # Reusable pack/unpack digit loops
│   │   ├── BlockProg.lean             # O(t²) block DP program
│   │   ├── Preprocess.lean            # Table construction over all keys
│   │   ├── MainLoop.lean              # Block-by-block table lookups and the final sum
│   │   ├── Setup.lean                 # Computing t = max 1 ⌊log_{(3σ)^4} n⌋ and the table size
│   │   └── Final.lean                 # Whole program, correctness and O(mn / log n) time
│   └── AxiomCheck.lean                # #print axioms audit on all main theorems
├── .github/workflows/
│   └── lean_action_ci.yml             # CI: build, axiom audit, leanchecker kernel re-check
├── lakefile.toml                      # Lake package configuration (requires Mathlib v4.37.0-rc2)
├── lake-manifest.json                 # Pinned dependency revisions
├── lean-toolchain                     # leanprover/lean4:v4.37.0-rc2
├── CITATION.cff                       # Citation metadata
├── LICENSE                            # Apache-2.0 License
└── README.md
```

### Key Definitions & Theorems by Module

| Module | Definition / Theorem | Description |
| :--- | :--- | :--- |
| `EditTrace.lean` | `EditTrace`, `editDist` | Inductive edit scripts (`keep`, `sub`, `ins`, `del`) and infimum script cost |
| `EditTrace.lean` | `editDist_eq_zero`, `editDist_comm`, `editDist_triangle` | Identity, symmetry (via `EditTrace.symm`), and triangle inequality (via `EditTrace.comp`) |
| `EditTrace.lean` | `editDist_cons_cons`, `editDist_append_singleton` | Head and tail (`snoc`) Bellman optimality equations |
| `Metric.lean` | `WithLevenshtein α`, `instMetricSpace` | Registered Mathlib `MetricSpace (WithLevenshtein α)` instance |
| `WagnerFischer.lean` | `wagnerFischer`, `wagnerFischer_eq_editDist` | Computable 2D DP table & equivalence with `editDist` |
| `BlockTransition.lean` | `StepDiff`, `StepDiff.card_stepDiff` | Three-state difference type `{-1, 0, +1}` with `Fintype.card StepDiff = 3` |
| `BlockTransition.lean` | `evalSubgrid_boundedSteps` | Proof that adjacent horizontal/vertical DP differences stay in `{-1, 0, 1}` |
| `BlockTransition.lean` | `evalSubgridTable_add_const`, `evalSubgrid_add_const` | Cell-level and boundary-level $+k$ translation invariance on $r \times c$ subgrids |
| `BlockTransition.lean` | `blockStep`, `evalSubgrid_eq_blockStep` | Zero-anchored block transition & exact reconstruction of shifted boundaries |
| `BlockTransition.lean` | `evalSubgrid_append_rows`, `evalSubgrid_append_cols` | Vertical and horizontal subgrid tiling decomposition theorems |
| `Equivalence.lean` | `blockStep_curl_zero` | Discrete curl-zero path independence ($\Delta_L + \Delta_B = \Delta_T + \Delta_R$) |
| `Equivalence.lean` | `masekPatersonDist` | Computable tiled Four-Russians evaluation using **only** `blockStep` propagation |
| `Equivalence.lean` | `masekPatersonDist_eq_editDist` | Main equivalence theorem for all $t > 0$ and $u, v : \mathrm{List}\;\alpha$ |
| `WRAM/Final.lean` | `mpProgram`, `masekPaterson_wordRAM` | The algorithm as a word-RAM program: it outputs `editDist u v` in $O(mn/\log n + m + n)$ steps |
| `WRAM/Final.lean` | `masekPaterson_wordRAM_fintype`, `editDist_map` | The same bound over any finite alphabet; edit distance is invariant under injective renaming |

---

## Running Time on the Word RAM (`WRAM/`)

The `WRAM` modules give the algorithm as a concrete program `mpProgram` of a deep-embedded word
RAM and prove its correctness together with an explicit bound on the number of steps.

**Machine model.** Registers and arrays hold natural numbers. Each operation costs the number of
`W`-bit words of its operands (`words W x = log_W x + 1`), so it costs `1` on values `< W`.
Allocating `k` cells costs `k`. The semantics `BigStep W c s s' T` is deterministic.

**Program.** `mpProgram = setup ;; preprocess ;; mainPhase`:

1. `setup` computes `t = max 1 ⌊log_{(3σ)^4} n⌋` and the table size `K = (t+1)^2 (3σ)^{2t}`.
2. `preprocess` enumerates every key `x < K`, decodes the block it describes, runs the
   `O(t²)` block DP, and stores the packed output codes in `tab[x]`. Because `(3σ)^{4t} ≤ n + (3σ)^4`,
   this costs `O(n + 1)` (for fixed `σ`).
3. `mainPhase` tiles the DP grid into `t × t` blocks. For each block it packs the input into a
   key in `O(t)`, reads `tab[key]`, and unpacks the bottom and right codes. Finally it sums the
   last row's codes.

**Main theorem** (`Final.lean`):

```lean
theorem masekPaterson_wordRAM (σ : ℕ) (hσ : 0 < σ) :
    ∃ C : ℕ, ∀ (u v : List ℕ), (∀ a ∈ u, a < σ) → (∀ a ∈ v, a < σ) →
      ∀ W : ℕ, (3 * σ) ^ 4 * (3 * (u.length + v.length) + 4) < W →
        ∃ (s' : State) (T : ℕ), BigStep W mpProgram (initState σ u v) s' T ∧
          s'.vars "res" = editDist u v ∧
          T * (Nat.log 2 v.length + 1) ≤
            C * (u.length * v.length + (u.length + v.length + 1) * (Nat.log 2 v.length + 1))
```

In words, `T = O(mn / log n + m + n)` for every fixed alphabet size, with words of
`Θ(log(m + n))` bits. `masekPaterson_wordRAM_fintype` states the same result for strings over any
finite type `α`, encoded with `Fintype.equivFin`. It uses `editDist_map`: edit distance does not
change under an injective renaming of the alphabet.

---

## Computable Evaluation Example

`masekPatersonDist` is fully computable and kernel-reducible (`rfl` & `#eval`), including when string lengths are not multiples of the block size $t$ (e.g., `"kitten"` of length $6$ vs `"sitting"` of length $7$ at $t = 2$):

```lean
example : masekPatersonDist 2 (by decide) "kitten".toList "sitting".toList = 3 := rfl

#eval masekPatersonDist 2 (by decide) "kitten".toList "sitting".toList
-- Output: 3
```

---

## Building & Verifying

The project uses **Lean 4 v4.37.0-rc2** and **Mathlib4 v4.37.0-rc2**, pinned by `lean-toolchain`
and `lake-manifest.json`. These are release candidates; the project will move to v4.37.0 once
the stable Lean and Mathlib releases are available.

### Build

Install Lean via [elan](https://github.com/leanprover/elan), then:

```bash
git clone https://github.com/TheFangLab/masek-paterson-edit-distance.git
cd masek-paterson-edit-distance
lake exe cache get   # download prebuilt Mathlib .olean files
lake build
```

### Axiom Audit

All proofs contain **zero `sorry`**, **zero `admit`**, and **zero custom `axiom`s**.
`MasekPaterson/AxiomCheck.lean` runs `#print axioms` on all main theorems; building it
(`lake build`, or `lake env lean MasekPaterson/AxiomCheck.lean`) prints their axiom
dependencies, which are only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
CI additionally runs [axiom-audit](https://github.com/leanprover-community/axiom-audit) over every
declaration in the `MasekPaterson` namespace and fails on any other axiom.

### Kernel Re-check (`leanchecker`)

To replay every declaration of all 18 modules through the Lean kernel again (guarding against
environment hacking):

```bash
lake env leanchecker MasekPaterson
```

`leanchecker` checks modules in parallel, each with its full Mathlib import environment; set
`LEAN_NUM_THREADS=1` to keep memory low (about 2 GB instead of about 28 GB).

Note: use Lean **v4.37.0-rc2 or later** for this step. In v4.36.0, `findOLean` caches package
names that point into `.olean` memory regions, and `leanchecker` frees those regions after each
module, so checking more than one module at once segfaults (exit code 139). This affects Mathlib
prefixes as well (e.g. `leanchecker Mathlib.Logic.Equiv`). v4.37.0-rc2 fixes it by deep-copying
the cache keys.

---

## References

* W. J. Masek and M. S. Paterson, *"A faster algorithm computing string edit distances,"* Journal of Computer and System Sciences, 20(1):18–31, 1980.
* R. A. Wagner and M. J. Fischer, *"The string-to-string correction problem,"* Journal of the ACM, 21(1):168–173, 1974.
* V. L. Arlazarov, E. A. Dinic, M. A. Kronrod, and I. A. Faradzev, *"On economical construction of the transitive closure of a directed graph,"* Doklady Akademii Nauk SSSR, 194(3):487–488, 1970.

## Citation

If you use this formalization, please cite it via [`CITATION.cff`](CITATION.cff)
(GitHub's "Cite this repository" button).

## License

Copyright (c) 2026 Sun Yat-sen University.
Released under the [Apache 2.0 License](LICENSE).
