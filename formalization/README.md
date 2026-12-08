# Lean 4 — localization transition and two-dimensional spectral theory

**Archive v0.2.0 · 2026-12-08.** The supplied local audit log [`verification-zero-band.txt`](verification-zero-band.txt) reports **500 declarations** from **20 mathematical modules** with transitive axioms restricted to `propext`, `Classical.choice`, `Quot.sound`. The source root and audit are preserved unchanged. The packaging environment did not independently compile Lean. The two additional modules below are outside that recorded audit.

## Verified scope (according to supplied logs)

| Result | Main declaration / source |
|---|---|
| Original model, gauge, self-adjointness | [`Model.lean`](Arctan/Model.lean), [`Hilbert.lean`](Arctan/Hilbert.lean) |
| Exact fiber zero-mode threshold, equality excluded, diagonal endpoint | `paper_zero_mode_iff` in [`Threshold.lean`](Arctan/Threshold.lean) |
| Essential spectrum and isolated zero mode | `essentialSpectrum_eq_bands` in [`WeylBands.lean`](Arctan/WeylBands.lean), `supercritical_zero_isolated` in [`Isolation.lean`](Arctan/Isolation.lean) |
| First positive isolated simple eigenvalue strictly below the positive essential band (J>0) | `supercritical_gap_lt_band`, `supercritical_gap_isolated_simple` in [`WeylBands.lean`](Arctan/WeylBands.lean) |
| Exact scaling, spectral symmetry and J=0 gap | [`Symmetry.lean`](Arctan/Symmetry.lean) |
| Fixed negative-chiral variational principle, 2-Lipschitz gap, concavity of gap squared minus 4J squared, uniform physical gap | [`Variational.lean`](Arctan/Variational.lean) |
| Physical Cartesian/rotated lattice operators, finite Fourier/Parseval bridge | [`Lattice.lean`](Arctan/Lattice.lean), [`FourierParseval.lean`](Arctan/FourierParseval.lean), [`Quasimodes.lean`](Arctan/Quasimodes.lean) |
| Full complex spectrum equals union of fiber spectra, isolation iff lambda > 8/pi, positive gap attained | [`LatticeSpectrum.lean`](Arctan/LatticeSpectrum.lean) |
| Continuous functional calculus, strong kernel-cutoff limit and diagonal Fourier bridge | [`KernelProjectionLimit.lean`](Arctan/KernelProjectionLimit.lean), [`FourierMoments.lean`](Arctan/FourierMoments.lean), [`DiagonalCFC.lean`](Arctan/DiagonalCFC.lean) |
| Actual two-dimensional square-summable zero eigenvector for every positive coupling; site-resolved kernel projection integral | `cartesian_zero_eigenvector`, `lattice_kernelMass_fourier_bridge` in [`ZeroBand.lean`](Arctan/ZeroBand.lean) |

The infinite-chain recurrence and compact/Fredholm infrastructure are also included. See [original progress with archive note](PROGRESS.md), [axiom audit source](Arctan/Audit.lean), and [latest audit log](verification-zero-band.txt). Earlier supplied logs for 158, 261 and 418 declarations and intermediate builds are retained.

## Additional source modules: not in the recorded 500-declaration audit

- [`ZeroBandTrace.lean`](Arctan/ZeroBandTrace.lean): includes `zero_mass_per_cell_formula` for the exact summed zero-band weight per transverse cell, including the equality case. The input ZIP includes a compiled `.olean` of this module, but its build and transitive axiom audit are not included in the latest formal build script and audit. Its source is preserved as a next-integration target, not a certified milestone.
- [`CoulombTailEstimates.lean`](Arctan/CoulombTailEstimates.lean): pointwise cubic tail defect and transfer-energy identities/monotonicity. Likewise a supplied `.olean` exists, but this module is outside the recorded audit.

No new proof or audit declaration was added during packaging. The main Coulomb gap asymptotics, exact pinning and curvature, Airy and participation-ratio asymptotics, integrated state count and DOS, and interval certificates remain outside the audited Lean results. Analytical research is unchanged in `../research/`.

## Reproduce the audited build

The toolchain is `leanprover/lean4:v4.36.0`; Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` is pinned in the supplied Lake configuration and manifest. From this directory, with a matching Lean installation and dependencies:

```sh
lake exe cache get
lake build
lake env lean Arctan/Audit.lean
```

The supplied Windows script compiles the 20 modules with warnings treated as errors, then the root and audit:

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\check-local.ps1 -LeanRoot 'E:/lean-4.36.0-windows' -MathlibRoot 'E:/mathlib4-4.36.0'
```

Adjust the paths for your environment. These commands are reproduction instructions, not a claim of a new build in the packaging environment. The additional modules can be built separately after this baseline, then incorporated into the root, module list and audit; do not count them as audited until that succeeds.

All provided Lean files, lockfile, build script and original logs are byte-preserved. Only the repository-relative link in `PROGRESS.md` and its archive note were updated. Generated `.lake` files, exploratory scratch files and unrelated CLS sources are excluded. Verify checksums from the repository root with `sha256sum -c records/FORMALIZATION_SHA256SUMS.txt`.

This work was completed with the assistance of OpenAI Codex.
