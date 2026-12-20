module

/-
Root import module for the formal verification suite accompanying Paper 1:
  *The Map Is Not the Territory: The Pitfalls of Lean Proofs and Specification Failures in
   Claude's VP != VNP and OpenAI's N^9/4 Proofs*

Modules (126 public theorems total, 0 `sorry`, 0 custom axioms):
  1. `PaperProofs.ClaudeRefutation` (64 public theorems: 60 original + 4 excerpted `NS1`
     tree-size helpers) — Machine-checked counterexamples to printed-vs.-released `NS1`
     decoder equivalence (29-node input-independent and 31-node value splits, exponential
     nondeterminism, short-instance halting, finite-support 187-node Definition K.1
     `[0]`/`[1,0]` run-set splits, and tied-power per-tally sums), exact operational
     equivalence of `.run`-free `TreeProbe` programs under `Ev` and `StrictEv`, impossibility
     of universal probe-preserving argument rewriting or any shared run-count/weight/tally
     automaton across evaluators, `O(n^2)` canonical-ray polynomial agreement and permanent
     extraction (`Lemma K.3`), division-free `O(N^3 L)` shared straight-line `DAGCircuit`
     `TruncSeries` window repair, and tally-owner dyadic monomial-curve plus prime-field
     `ZMod p` / `ZMod 17` kernel aliasing (`Appendices K.5–K.6`).
  2. `PaperProofs.PermanentBoundaries` (46 public theorems) — Infinite Cartesian-grid formal
     polynomial and rational-branch permanent forcing, characteristic-5 translation-orbit
     Frobenius collapse vs. fixed diagonal-mask permanent extraction (both the `125 k^2`
     routed group mask and the `5×` sharper `25 k^2` characteristic-5 parabola Sidon mask
     over `(𝔽_{5^r})^2`), universal degree-3 (`≤ 3` nonzeros per row and column) bipartite
     port-connector permanent embedding of order `2 n^2 - n`, and `(s + 2)` Laurent-border
     circuits, plus flat-branch cycle-difference Walsh contraction, joint two-hub
     unrestricted Walsh contraction, `b`-open-hub cycle-arc `(q^d)^b = Q^b` scaling, and
     conditional two-hub permanent log-size sharpening.
  3. `PaperProofs.OpenAIRefutation` (16 main public theorems + 1 `F4.ext` helper) — Machine-checked
     specification audit of OpenAI's November 24, 2026 `ω_F = 9/4` proof vs. formalization:
     finite-field vanishing-ideal obstruction showing regular ground-field evaluation points cannot
     be guaranteed for arbitrary formal division circuits, non-transfer of extension-field bilinear
     rank on the `𝔽_4 / 𝔽_2` multiplication tensor (exact `rank_{F4} = 2` vs. exact `rank_{𝔽_2} = 3`),
     unbounded scalar-multiplication and scalar-division cost gaps between the literal-constant wire
     counter `printedNonscalarCount` (agreeing with printed Lemma 2.4's nonconstant-operand rule on
     the explicit well-formed division-free `scalarMulChain` and scalar-division witnesses) and
     `productQuotientCount` (both computing `X_v` identically), ground-field Zariski-closure
     discreteness on finite index sets collapsing ground-field geometric border rank to exact rank
     over every finite field, and Kronecker-localized `(0, 0)` pointwise-vs.-formal matrix
     multiplication separation.
-/
public import PaperProofs.ClaudeRefutation
public import PaperProofs.PermanentBoundaries
public import PaperProofs.OpenAIRefutation
