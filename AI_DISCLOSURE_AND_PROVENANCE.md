# AI Disclosure and Provenance Manifest (Paper 1 — Hexagon Release)

**Title:** *The Map Is Not the Territory: When Zero-`sorry` Lean Proofs Quietly Change the Theorem in Claude's `VP != VNP` and OpenAI's `N^(9/4)` Releases*  
**Primary Human Author & Research Director:** Shiva Meucci  
**AI Collaboration Models:** Google `Gemini 4 Carbon`, OpenAI `GPT 6.2 Astra`  
**Date:** December 17, 2026  
**Companion Constructive Matrix Paper (arXiv):** Shiva Meucci, *The `N^2.25` Barrier Is a Model, Not a Law: Exact `O(N^2 log N)` Incidence Kernels, Zero-Multiplier Engines, and Sub-2-Byte LLM Acceleration*, December 2026 (`paper2_arxiv_matrix_breakthrough/`).

---

## 1. Provenance Statement (Hexagon Standard Format)

Human-directed research conceived, scoped, and supervised by **Shiva Meucci**. AI systems (**Google Gemini 4 Carbon** and **OpenAI GPT 6.2 Astra**) were used for Lean 4 formalization engineering against `Mathlib4`, specification counterexample isolation, constructive `DAGCircuit` series-repair verification, certificate orchestration, and manuscript drafting. All mathematical frameworks, counterexample targets, structural reductions, and verification requirements were directed by the human author; every formal theorem in `lean/` is independently checked by the Lean 4 kernel (`v4.28.0-rc1`).

---

## 2. Models, Toolchains, and Verification Environment

- **AI Systems Used:**
  - Google `Gemini 4 Carbon` — Manuscript architecture, proof orchestration, specification audit synthesis, and Lean 4 formalization integration.
  - OpenAI `GPT 6.2 Astra` — Iterative formalization exploration, adversarial technical review, counterexample isolation, and baseline cross-checking.
- **Formal Proof Kernel & Pinned Library Dependency:**
  - Lean 4 Toolchain: `leanprover/lean4:v4.28.0-rc1` (`Lean version 4.28.0-rc1`, `Lake version 5.0.0-src+3b0f286`)
  - Library Dependency: `leanprover-community/mathlib4` pinned identically to commit `507f18fc9044549fc730d8d0270521e3b090360a` in both `lean/lakefile.toml` and `lean/lake-manifest.json`.
  - Upstream Excerpt & Citation Provenance: `10/10` whitespace-normalized SHA-256 spans of `anthropics/formal-math` (`11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, `vp-vnp/NS1/Machine.lean`, Apache-2.0) verified against `lean/upstream_ns1_spans.json`; Case Study II upstream references pinned to `openai/math` commit `231fff3d84657fd4e36282e32c099d048bbe6b68` (`The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026.pdf` SHA-256 `ddde9ab7755596c6f0210c148985f9761f2c291582e4d0a045987ad1766e5a01`, `lean/docs/379.md` SHA-256 `46db2c1905f4687a732cba2eb11f50777fb5b64aefc99b9f5a3b4824cb7e1a8c`).
  - Audit Coverage: `126` public theorems across `3` modules (`ClaudeRefutation.lean` [64, including 4 excerpted `NS1` tree helpers], `OpenAIRefutation.lean` [16], and `PermanentBoundaries.lean` [46]; sharing `7` self-contained `CartesianGridBoundary` theorems with Companion Paper 2's `118` theorems for `237` distinct theorems total), `lake build` exit code `0`, `0` `sorry`, `0` `native_decide`, `0` custom axioms (`#print axioms` subset of `{propext, Classical.choice, Quot.sound}`).

---

## 3. Manuscript Editions and Hexagon Deposit Archives

- **`manuscript/main_hexagon.tex` -> `manuscript/main_hexagon.pdf` (Hexagon Primary 3-Author Edition):**
  - Displays the three-party collaboration byline (`Shiva Meucci`, `Gemini 4 Carbon`, `GPT 6.2 Astra`) and the Hexagon **Provenance Statement** block.
- **`manuscript/main.tex` -> `manuscript/main.pdf` (Single-Author Archival Mirror):**
  - Human-author byline (`\author{Shiva Meucci}`) with model disclosure in **Acknowledgments**.
- **Hexagon Deposit Packaging:**
  - `paper1_hexagon_manuscript_source.zip` bundles `main.tex`, `main_hexagon.tex`, and `gears_local_vs_global.jpg` for `hexagonmath.org` manuscript deposit (which excludes code/Lean files from the manuscript source upload).
  - `paper1_hexagon_release_package.zip` provides the complete self-contained verification archive (both built PDFs, all `126` Lean 4 theorems, `upstream_ns1_spans.json`, `lean_verification_receipt.json`, `AI_DISCLOSURE_AND_PROVENANCE.md`, and `LICENSE`). List `Shiva Meucci` under the ORCID-linked human contributor metadata field when depositing on `hexagonmath.org`.
