# Lean 4 — partial source snapshot

The files are the supplied working snapshot, not a completed formalization. No Lean compiler was available in the manuscript packaging environment; no new `lake build` or `#print axioms` run is claimed. There is no independent compilation log in the supplied snapshot.

- `Arctan/Model.lean`: Cartesian/rotated expressions, phase gauge, odd onsite term, hopping and chiral symmetry.
- `Arctan/Hilbert.lean`: square-summable space, bounded fiber operators, unitary gauge and intertwining.
- `Arctan/Recurrence.lean`: difference recurrence, Casoratian identities, eigenspace simplicity and zero-hopping case.

These descriptions refer to the source declarations, not an audited list of kernel-verified results. The critical threshold proof, uniform Airy/Coulomb asymptotics, variational concavity and complete two-dimensional spectral results are not covered by this source snapshot. A text scan alone cannot certify absence of unproved dependencies.

The supplied `lean-toolchain` specifies Lean 4.36.0; `lakefile.toml` pins a Mathlib commit. The original `check-local.ps1` accepts `-LeanRoot` and `-MathlibRoot` arguments for a matching locally built Windows Mathlib installation. Defaults are original local paths and may need overriding. The three modules can be checked in dependency order; a complete reproducible Lake root, manifest, build and axiom audit must be confirmed as the formalization progresses. Do not infer success from the project configuration alone.

This is independent of the earlier CLS35 formalization; its proof status does not transfer to Arctan.
