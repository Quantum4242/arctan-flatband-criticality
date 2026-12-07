# Critical localization and spectral scaling of an anisotropic arctangent flat-band lattice

**Research archive v0.1.0 · December 2026** · [中文说明](README.zh-CN.md)

This project develops an analytical critical spectral theory for the nearest-neighbor square lattice with an anisotropic arctangent onsite potential, as specified in Eqs. (12) and (19) of A. Mallick and A. Andreanov, *Physical Review B* **111**, 014201 (2025), [DOI](https://doi.org/10.1103/PhysRevB.111.014201), [arXiv:2409.11336](https://arxiv.org/abs/2409.11336). It addresses the arctangent localization problem discussed in Sec. IV.B, not the classification of every bounded anisotropic potential.

## AI assistance

This work was completed with the assistance of OpenAI Codex.

## Manuscripts

- [English paper (PDF)](papers/paper-en.pdf) · [LaTeX](papers/paper-en.tex)
- [中文论文 (PDF)](papers/paper-zh.pdf) · [LaTeX](papers/paper-zh.tex)
- [Detailed research proofs, original scripts and logs](research/README.md)
- [Results and verification map](docs/RESULTS.md) · [Reproduction](docs/REPRODUCIBILITY.md) · [Literature and scope](docs/LITERATURE.md)

## Model and principal conclusions

With hopping set to one, longitudinal coordinate $z=n_1+n_2$, transverse momentum $k\in[-\pi,\pi]$, and fixed width $\xi>0$, the fiber operator is

$$ (H_k\psi)_z=\lambda\arctan(z/\xi)\psi_z-J_k(\psi_{z+1}+\psi_{z-1}),\qquad J_k=2|\cos(k/2)|. $$

For $J_k>0$ the square-summable zero mode exists exactly when $\lambda>4J_k/\pi$; equality is excluded. At $J_k=0$ the diagonal fiber has a zero mode for $\lambda>0$. The two-dimensional zero flat band becomes isolated above $\lambda_*=8/\pi$.

Write $c_0=4\xi/\pi$, $\epsilon=\lambda/(4J/\pi)-1$, $d=\lambda\pi/4-J$ and $\delta=\lambda/\lambda_*-1$.

- On the localized side, the turning distance $T\sim c_0/(2\epsilon)$ and the IPR satisfies $P_2\sim\log T/(\pi^2T)$, with a model-specific finite part. Finite chains exhibit distinct fixed-scale and Airy-wall regimes.
- Near criticality the first positive fiber gap has leading law $\Delta\sim4\sqrt{2}J\epsilon^{3/2}/c_0$. Its next-order expansion (fixed $\xi$, $J$ in a compact neighborhood of 2) is

$$ \Delta^2=\frac{32d^3}{c_0^2J}\left[1-\left(\frac{5}{2J}+\frac{10}{c_0^2J}\right)d+O(d^{3/2}\log(1/d))\right]. $$

- For every fixed $\xi>0$, sufficiently close to the transition on the supercritical side, the two-dimensional minimum is uniquely at $k=0$. The curvature satisfies $K_\delta\sim(3\sqrt{2}/c_0)\sqrt\delta$. A separate strong-coupling theorem is also recorded; the entire intermediate coupling interval is not classified.
- At the scale $E_*=8\sqrt{2}\,\delta^{3/2}/c_0$, the integrated positive spectral count per transverse cell satisfies

$$ \frac{N_\delta(x)}{\sqrt\delta}\longrightarrow\frac1\pi\sum_{1\le j<x}\sqrt{8[(x/j)^{2/3}-1]}. $$

  At the actual lowest edge $D_\delta$, the density behaves as $1/(\pi\sqrt{2K_\delta s})$ for energy $D_\delta+s$ as $s\downarrow0$. Its coefficient diverges as $\delta^{-1/4}$.

![Threshold geometry and point-spectrum regions](figures/01_model.png)

![Low-energy dispersion and integrated count](figures/06_transverse.png)

The illustrations use analytic curves, original discrete finite-chain computations, and preserved numerical logs, with their origins specified in the paper captions.

## Verification status and limitations

The supplied analytical proof records include a project-internal scientific closure audit. Two narrow $\xi=5$ coupling intervals have separate interval-computation certificates; other plotted computations are floating-point checks. The new figures are reproducible from their included script and CSV files. **The Lean development is partial**, covering foundational model and recurrence infrastructure; it has not been independently built in this packaging environment, and the main critical asymptotic theorems are not claimed to be formally verified. See [formalization status](formalization/README.md).

This archive is not a peer-reviewed publication or a complete priority certification. Standard Airy and Coulomb–Pollaczek methods and previously published constants are attributed in the manuscripts. The explicit size of the analytic pinning neighborhood and full-coupling uniqueness remain open here.

## Related research

[anisotropic-flatband-cls (CLS35)](https://github.com/Quantum4242/anisotropic-flatband-cls) studies a different odd potential with infinite-range hopping and an exact real-space compact eigenstate. The two projects share the motivating paper, but neither is an update to the other's Hamiltonian or proof. This repository does not claim compact support for the arctangent zero mode.

## Contents

| Directory | Contents |
| --- | --- |
| `papers/` | Bilingual manuscripts, sources and build instructions |
| `figures/` | Six two-panel vector figures, two README previews |
| `numerics/` | Figure-generation program, CSV data, dependencies |
| `research/` | Unchanged supplied analytical notes, scripts and logs |
| `formalization/` | Supplied partial Lean source snapshot |
| `records/` | Historical handoff, integrity hashes and release audit |
| `docs/` | Results, reproducibility, literature and scope |

For reference, cite the manuscript title, version 0.1.0 and the public repository URL/commit or release identifier after publication. Author and license information has intentionally not been assigned in this archive.
