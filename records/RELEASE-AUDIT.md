# Release audit — 2026-12-07

## Scope

Research archive v0.1.0, assembled from the supplied Arctan research and formalization snapshot. The unrelated CLS35 materials in the input archive are not copied into this release. Original research files and logs are retained without alteration and checked against `RESEARCH_SHA256SUMS.txt`. The previous handoff is historical; the latest `research/scientific-closure-audit.md` governs final research status. No public repository was changed by this packaging step.

## Checks performed in this environment

- Generated six two-panel vector figures and their numerical CSV data using `numerics/make_figures.py`. The provenance of plotted points is described in figure captions and `docs/REPRODUCIBILITY.md`.
- Re-ran the four Coulomb reference-line checks and two arctangent-gap checks at width 3.7 (d=4e-4 and 5e-5) using the original script functions. All assertions passed; see `COULOMB-SUBSET-RERUN.txt`. These checks are floating-point finite-chain calculations.
- Compiled the English manuscript twice with pdfLaTeX and the Chinese manuscript twice with XeLaTeX. Final drafts each have 14 pages. The 70 labeled references (including 53 equation labels and six figure labels) agree in both versions; final build logs contain no undefined references or overfull-box warnings. Rendered and visually inspected all pages. Author metadata and author blocks are absent.
- Checked original research hashes. Retained original interval certificate scripts and logs without asserting a new full independent interval rerun. The new figure-generation data are separate from the archived computations.
- Targeted literature checks and attribution: motivating model and problem in PRB 111, 014201, standard Airy/difference-equation/Coulomb tools, and Luck's published pure Airy finite part. The paper does not claim this standard constant as original.
- Source-only Lean snapshot: preserved the three supplied modules and toolchain configuration. No Lean executable was available for independent build or axiom audit.

## Remaining verification boundaries

The source scientific closure audit is project-internal. The manuscripts reorganize the reported analytical proofs and selected supporting calculations; this packaging step is not a line-by-line independent certification of every lemma, and it is not peer review. The full original interval and large-chain numerical jobs were not rerun. A comprehensive priority review remains necessary before journal submission. The near-critical pinning neighborhood is existential for fixed width, the entire intermediate-coupling range remains open, and the model is not generalized to arbitrary bounded potentials. No author identity or distribution license has been assigned without instructions.

## AI disclosure update — 2026-12-07

Added a brief Codex assistance disclosure to both README files and both manuscript sources. Recompiled both manuscripts twice; each remains 14 pages. No undefined-reference or overfull-box warnings appeared, and the disclosure and reference pages were visually checked. The public repository has not yet been created or uploaded.
