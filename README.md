# The Map Is Not the Territory: When Zero-`sorry` Lean Proofs Quietly Change the Theorem in Claude's `VP != VNP` and OpenAI's `N^(9/4)` Releases

[![Hexagon Preprint](https://img.shields.io/badge/Hexagon-2612.03980v1-1f6feb)](https://hexagonmath.org/2612.03980v1)
[![Palomar Formalization](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--21--000029-2ea44f)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000029&version=1)
[![Paper Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25391003.svg)](https://doi.org/10.5281/zenodo.25391003)
[![Software Archive DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25391308.svg)](https://doi.org/10.5281/zenodo.25391308)

Self-contained formal verification archive (`126` main Lean 4 theorems + `2` module/extensionality helpers = `128` public theorem declarations across `3` modules, registered on Palomar Registry as [`PALOMAR-2026-12-21-000029`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000029&version=1); `0` `sorry`, `0` `native_decide`, `0` custom axioms, `10/10` upstream `NS1/Machine.lean` SHA-256 spans verified; sharing `7` self-contained `CartesianGridBoundary` theorems with Companion Paper 2's `158` theorems for `279` distinct machine-checked theorems total) and dual Hexagon / archival LaTeX manuscript bundle.

For the constructive matrix-multiplication companion paper (`O(N^2 log N)` projective `F_5^d` hyperplane-incidence algebra, degree-3 `PortAction`/`PortSolve`, hidden-shuffled `22,595`-bit exact determinants, amortized generic-base continued updates with unimodular unit-shear blocks, zero-multiplier `SharedTernaryHornerT4` and `CSD-Horner-T5` engines, pure-Rust multi-core AVX2 + `nvptx64` CUDA PTX open-weight drop-in execution, and Icarus/Yosys-synthesized 0-DSP SystemVerilog RTL), see Companion Paper 2 ([hexagon:2612.05096v1](https://hexagonmath.org/2612.05096v1), [10.5281/zenodo.25364915](https://doi.org/10.5281/zenodo.25364915); Palomar Registry: [`PALOMAR-2026-12-22-000144`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000144&version=1); code & Lean 4 archive: [SteamPunkPhysics/Matrix-Efficiency-Zero-Mul-Engines](https://github.com/SteamPunkPhysics/Matrix-Efficiency-Zero-Mul-Engines), [10.5281/zenodo.25366144](https://doi.org/10.5281/zenodo.25366144)).

---

## Directory Layout

- `LICENSE` & `NOTICE` — Apache License 2.0 (`Apache-2.0`) covering the repository formalization snapshot, with full third-party Apache-2.0 attributions in `NOTICE`.
- `formalization.yaml`, `Challenge.lean`, `Solution.lean`, & `comparator.json` — Palomar Registry / `lake comparator` specification-audit package (`12` principal statements in `Challenge.lean` verified against `Solution.lean` and `PaperProofs`).
- `AI_DISCLOSURE_AND_PROVENANCE.md` — Standardized Hexagon AI collaboration, toolchain, and verification provenance manifest.
- `manuscript/`
  - `main_hexagon.tex` & `main_hexagon.pdf` — **Hexagon 3-Author Edition** (`\author{Shiva Meucci \and Gemini 4 Carbon \and GPT 6.2 Astra}` with Hexagon **Provenance Statement**).
  - `main.tex` & `main.pdf` — **Single-Author Archival Edition** (`\author{Shiva Meucci}` with AI disclosure in **Acknowledgments**).
  - `gears_local_vs_global.jpg` — Figure 1 mechanical gear-loop diagram illustrating local pairwise meshing vs. global odd-cycle deadlock.
- `lean/`
  - `lean-toolchain` (root) — `leanprover/lean4:v4.37.1`
  - `lakefile.toml` & `lake-manifest.json` (root) — Pinned identically to `leanprover-community/mathlib4` `v4.37.1` commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`.
  - `upstream_ns1_spans.json` — Exact upstream commit, line spans, and whitespace-normalized SHA-256 digests for the `10` excerpted `NS1/Machine.lean` declarations.
  - `PaperProofs.lean` — Root import module across all three formal modules (`126` public theorems total):
    - `PaperProofs/ClaudeRefutation.lean` (`64` theorems: `60` original + `4` excerpted `NS1` tree helpers) — Printed-vs.-released `NS1` decoder splits (`29`-node input-independent fixed-program split `claude_29node_input_independent_split`, `31`-node `0` vs. `1`, `0` vs. `2^(k+1)` under iterated guesses, `53`-node short-instance halting divergence, finite-support `187`-node Definition K.1 suffix `[0]`/`[1,0]` multivariate run-tally split and tied-dyadic aliasing, unified dual-evaluator impossibility `no_shared_automaton_across_evaluators`), machine-executed read-only tree probes (`ev_and_strictEv_probeToFm_exact`) & impossibility of universal probe-preserving tree repair, K.5–K.6 dyadic (`16,777,216 -> 1,786`) & finite-field aliasing fibers plus `r`-fold product separation, `O(n^2)` canonical-ray homogeneity (`permRayPoly_agrees_on_canonicalRay`) & permanent extraction (`Lemma K.3`), and end-to-end division-free `TruncSeries` window repair on shared straight-line `DAGCircuit`s (`dag_row_affine_length_window_repair_exact`, `<= N^3 L` circuit cost + `<= 3 N^3 + N^2 q` setup).
    - `PaperProofs/OpenAIRefutation.lean` (`16` main theorems + `1` `F4.ext` helper) — Machine-checked specification audit of OpenAI's November 24, 2026 `omega_F = 9/4` matrix-exponent release (`openai/math` commit `231fff3d8465`): nonzero finite-field polynomials `X_v^|F| - X_v != 0` vanishing at every ground-field matrix point (`lemma24_no_regular_point_over_finiteField`, `lemma24_valid_rational_identity_no_ground_eval`, proving why regular ground-field evaluation points cannot be guaranteed for arbitrary formal division circuits over any finite field and why printed Lemma 2.4 passes to `AlgebraicClosure F`), strict bilinear tensor-rank drop under algebraic extension (`f4MulTensor_no_rank2_over_f2`, `f4MulTensor_rank3_over_f2`, `f4MulTensor_no_rank1_over_f4`, `f4MulTensor_rank2_over_f4`, `extension_rank_bound_does_not_transfer_to_groundField`, proving exact rank `2 < 3` so `AlgebraicClosure F` rank upper bounds do not descend to `F`), unbounded `0`-vs.-`m` cost divergence between the literal-constant wire counter `printedNonscalarCount` (matching printed Lemma 2.4's nonconstant-operand rule on the explicit well-formed division-free `scalarMulChain` and scalar-division witnesses) and Lean's `productQuotientCount` (`unbounded_gap_printedNonscalar_vs_leanProductQuotientCount`, `unbounded_gap_scalarDiv_printedNonscalar_vs_leanProductQuotientCount`), ground-field Zariski closure discreteness on finite index sets collapsing ground-field geometric border rank over finite `F` to ordinary rank (`finiteField_every_subset_zariskiClosed_over_groundField`, `finiteField_groundField_borderRank_collapses_to_rank`), and cell-`(0,0)` separation between `FormalCorrect` `MvPolynomial` syntax and pointwise matrix multiplication (`pointwise_matrixMul_without_formalCorrect_over_finiteField`).
    - `PaperProofs/PermanentBoundaries.lean` (`46` theorems) — Polynomial and rational-branch infinite Cartesian-grid formal permanent forcing (`finite_branch_rational_cartesian_grid_forces_permanent`), characteristic-`5` Frobenius translation-orbit permanent collapse, fixed diagonal-mask permanent reduction (`<= 125 n^2` sites), `5x` sharper `<= 25 n^2` parabola Sidon group-convolution mask over `(F_{5^r})^2` (`parabola_sidon_masked_permanent_exact`, `parabola_sidon_masked_permanent_order_bound`), `(s + 2)` Laurent-border circuit reduction, universal degree-3 (`<= 3` nonzeros/row-col) `(2n^2 - n) x (2n^2 - n)` port-connector permanent and affine-pencil extraction (`degree3_port_connector_permanent_exact`), and flat-branch cycle-difference + joint two-hub unrestricted Walsh contractions (`two_hub_joint_walsh_contraction`), general `b`-hub cycle-arc `(q^d)^b = Q^b` domain cardinality, & conditional two-hub permanent log-size lower-bound sharpening.
  - `verify_lean.py` & `lean_verification_receipt.json` — Automated 10-span `NS1` SHA-256 manifest audit, `lake build`, complete theorem-signature extraction, and `#print axioms` check across all `126` public theorems (`0` `sorry`, `0` `native_decide`, `0` custom axioms).

---

## Reproduction Instructions (From Archive Root)

### 1. Verify All 126 Lean 4 Theorems (`0` `sorry`, Standard Core Axioms Only)

```powershell
lake build
python lean/verify_lean.py
```

### 2. Compile Manuscript Editions (`Hexagon` and `Archival`)

```powershell
Set-Location manuscript
pdflatex -interaction=nonstopmode -halt-on-error main_hexagon.tex
pdflatex -interaction=nonstopmode -halt-on-error main_hexagon.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
Set-Location ..
```
