# Critical localization and spectral scaling of an anisotropic arctangent flat-band lattice

**Research archive v0.2.0 · December 2026** · [中文说明](README.zh-CN.md)

## Abstract

The localization–delocalization transition of zero-energy flat-band states in a bounded anisotropic potential was identified numerically by Mallick and Andreanov [*Phys. Rev. B* **111**, 014201 (2025)](https://doi.org/10.1103/PhysRevB.111.014201). Here we establish an analytical theory of this transition for their nearest-neighbor square-lattice model with an arctangent potential along the $(1,1)$ direction (Eqs. 12 and 19; [Sec. IV.B](https://arxiv.org/html/2409.11336v2#S4.SS2)). We prove that a square-summable zero mode along the potential direction exists precisely for $\lambda>(8/\pi)|\cos(k/2)|$, where $\lambda>0$ is the potential strength in units of the hopping and $k$ is the transverse momentum. In the infinite two-dimensional lattice, the zero-energy eigenspace persists at every positive coupling, but is spectrally isolated only for $\lambda>8/\pi$. On approaching the transition from the localized side, the analysis yields a $3/2$ power law for the excitation gap and a logarithmically corrected linear law for the inverse participation ratio. Discrete Coulomb comparison and turning-point analysis provide higher-order gap and finite-size asymptotics. These results characterize both the location of the transition and the critical behavior of the eigenstates and low-energy spectrum.

The exact localization threshold and two-dimensional spectral characterization are covered by the supplied Lean 4 audit; the critical asymptotics are analytical results with the verification scope described below.

## Manuscripts

- [English paper (PDF)](papers/paper-en.pdf) · [LaTeX](papers/paper-en.tex)
- [中文论文 (PDF)](papers/paper-zh.pdf) · [LaTeX](papers/paper-zh.tex)
- [Detailed research proofs, original scripts and logs](research/README.md)
- [Results and verification map](docs/RESULTS.md) · [Reproduction](docs/REPRODUCIBILITY.md) · [Literature and scope](docs/LITERATURE.md)

## Model and principal conclusions

With hopping set to one, longitudinal coordinate $z=n_1+n_2$, transverse momentum $k\in[-\pi,\pi]$, positive coupling $\lambda>0$, and fixed width $\xi>0$, the fiber operator is

$$ (H_k\psi)_z=\lambda\arctan(z/\xi)\psi_z-J_k(\psi_{z+1}+\psi_{z-1}),\qquad J_k=2|\cos(k/2)|. $$

For $J_k>0$ the square-summable zero mode exists exactly when $\lambda>4J_k/\pi$; equality is excluded. At $J_k=0$ the diagonal fiber has a zero mode for $\lambda>0$. The two-dimensional zero flat band becomes isolated above $\lambda_*=8/\pi$.

Write $c_0=4\xi/\pi$, $\epsilon=\lambda/(4J/\pi)-1$, $d=\lambda\pi/4-J$ and $\delta=\lambda/\lambda_*-1$.

- On the localized side, the turning distance $T\sim c_0/(2\epsilon)$ and the IPR satisfies $P_2\sim\log T/(\pi^2T)$, with a model-specific finite part. Finite chains exhibit distinct fixed-scale and Airy-wall regimes.
- Near criticality the first positive fiber gap has leading law $\Delta\sim4\sqrt{2}J\epsilon^{3/2}/c_0$. Its next-order expansion (fixed $\xi$, $J$ in a compact neighborhood of 2) is

$$ \Delta^2=\frac{32d^3}{c_0^2J}\left[1-\left(\frac{5}{2J}+\frac{10}{c_0^2J}\right)d+O(d^{3/2}\log(1/d))\right]. $$

- For every fixed $\xi>0$, sufficiently close to the transition on the supercritical side, the two-dimensional minimum is uniquely at $k=0$. The curvature satisfies $K_\delta\sim(3\sqrt{2}/c_0)\sqrt\delta$. A separate strong-coupling theorem is also recorded; the entire intermediate coupling interval is not classified.
- At the scale $E_*=8\sqrt{2}\,\delta^{3/2}/c_0$, the integrated positive spectral count per transverse cell below energy $xE_*$ satisfies

$$ \frac{N_\delta(xE_*)}{\sqrt\delta}\longrightarrow\frac1\pi\sum_{1\le j<x}\sqrt{8[(x/j)^{2/3}-1]}. $$

  At the actual lowest edge $D_\delta$, the density behaves as $1/(\pi\sqrt{2K_\delta s})$ for energy $D_\delta+s$ as $s\downarrow0$. Its coefficient diverges as $\delta^{-1/4}$.

![Threshold geometry and point-spectrum regions](figures/01_model.png)

![Low-energy dispersion and integrated count](figures/06_transverse.png)

The illustrations use analytic curves, original discrete finite-chain computations, and preserved numerical logs, with their origins specified in the paper captions.

## Lean milestone (v0.2.0)

The supplied Lean 4.36.0 audit reports **20 mathematical modules and 500 declarations**, with only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms. This includes the exact fiber localization threshold, essential spectral bands, isolated simple first positive eigenvalue below the band, gap variational principle and concavity, the physical two-dimensional spectrum as the union of fiber spectra, and an actual square-summable two-dimensional zero eigenstate for every positive coupling. The two-dimensional zero eigenvalue is isolated exactly for $\lambda>8/\pi$. The diagonal kernel-projection Fourier identity is also audited. See [theorem and audit map](formalization/README.md) and [supplied audit log](formalization/verification-zero-band.txt).

The new exact total zero-band weight and Coulomb-tail helper source modules are preserved separately from the recorded audit. The asymptotic results below remain analytical research, not audited Lean theorems.

## Verification status and limitations

The supplied analytical proof records include a project-internal scientific closure audit. Two narrow $\xi=5$ coupling intervals have separate interval-computation certificates; other plotted computations are floating-point checks. The new figures are reproducible from their included script and CSV files. **The Lean development is partial**; the supplied audit now covers the localization transition and two-dimensional spectral theory. No independent Lean build was performed during this packaging step; the critical asymptotic theorems are not yet covered by that audit. See [formalization status](formalization/README.md).

This archive is not a peer-reviewed publication or a complete priority certification. Standard Airy and Coulomb–Pollaczek methods and previously published constants are attributed in the manuscripts. The explicit size of the analytic pinning neighborhood and full-coupling uniqueness remain open here.

## Related research

[anisotropic-flatband-cls (CLS35)](https://github.com/Quantum4242/anisotropic-flatband-cls) is the independent companion study motivated by the same PRB article. It constructs a 35-site zero-energy eigenstate supported in both real-space coordinates for a designed odd potential with an infinite-range, absolutely summable hopping kernel. Its integrated Lean theorem concerns that construction and connectivity.

The present follow-up addresses a different question posed in Sec. IV.B: the localization transition and critical spectrum of the article's specified nearest-neighbor arctangent model. Square-summability along the field direction is not compact support in the full two-dimensional lattice. Neither study is a new version of the other's Hamiltonian; the CLS35 Lean audit does not certify the present critical asymptotic results, and this study does not claim a CLS in the arctangent model.

## Contents

| Directory | Contents |
| --- | --- |
| `papers/` | Bilingual manuscripts, sources and build instructions |
| `figures/` | Six two-panel vector figures, two README previews |
| `numerics/` | Figure-generation program, CSV data, dependencies |
| `research/` | Unchanged supplied analytical notes, scripts and logs |
| `formalization/` | Audited spectral-theory snapshot, two additional source modules, logs and dependency lock |
| `records/` | Historical handoff, integrity hashes and release audit |
| `docs/` | Results, reproducibility, literature and scope |

For reference, cite the manuscript title, version 0.2.0 and the public repository URL/commit or release identifier after publication. Author and license information has intentionally not been assigned in this archive.

## AI assistance

This work was completed with the assistance of OpenAI Codex.
