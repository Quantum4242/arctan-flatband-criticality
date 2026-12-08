# Results and verification map / 成果与验证映射

The following maps the manuscript to the original supplied notes. **A** denotes an analytical derivation recorded and reviewed within the project, not independent peer review. **I** denotes a reported interval certificate with its code and logs; **N** denotes a floating-point numerical check, not a proof. No main asymptotic theorem is claimed to have been verified by Lean in this release. The complete source index is [research/README.md](../research/README.md).

| Manuscript result | Detailed derivation / proof | Evidence |
|---|---|---|
| Model reduction, square-summable zero-mode threshold including equality, finite/infinite distinction | [arctan-results](../research/arctan-results.md), [two-dimensional-spectrum](../research/two-dimensional-spectrum.md) | A |
| Oscillatory envelope, turning point and Airy matching; fixed-alpha crossover | [arctan-results](../research/arctan-results.md), [core-proof-review](../research/core-proof-review.md) | A; N: `arctan-replay.txt`, `fixed-alpha-output.txt` |
| IPR intercept and attribution of the pure Airy fourth-moment constant | [wall-cancellation-audit](../research/wall-cancellation-audit.md) | A; N: `wall-cancellation-output.txt` |
| Wall normalization, fixed-index finite-chain excitation corrections | [normalization-correction](../research/normalization-correction.md), [finite-chain-spectrum](../research/finite-chain-spectrum.md), [finite-wall-second-order](../research/finite-wall-second-order.md), [wall-second-order-audit](../research/wall-second-order-audit.md) | A; N: `finite-gap-output.txt`, `wall-second-order-holdout.txt` |
| Nonlogarithmic second-order IPR and reduced coefficient zeros (nonnegative wall coordinate) | [ipr-constant-term](../research/ipr-constant-term.md), [wall-cancellation-audit](../research/wall-cancellation-audit.md) | A; I for zero intervals; N for chain checks |
| Participation moments and position distribution | [participation-moments](../research/participation-moments.md) | A; N: `high-moments-output.txt` |
| First gap and central-window quantization | [gap-spectrum](../research/gap-spectrum.md), [spectral-audit](../research/spectral-audit.md) | A; N: `gap-spectrum-output.txt` |
| Fixed-coupling accumulation at positive essential edge | [edge-spectrum](../research/edge-spectrum.md) | A; N: `edge-spectrum-output.txt` |
| Fixed-site amplitudes, spectral weights and weak local measure | [local-amplitude](../research/local-amplitude.md), [local-spectral-weights](../research/local-spectral-weights.md), [core-proof-review](../research/core-proof-review.md) | A; N: `local-amplitude-output.txt`, `local-spectral-weights-output.txt` |
| Two-dimensional isolation, global gap scaling | [two-dimensional-spectrum](../research/two-dimensional-spectrum.md), [spectral-audit](../research/spectral-audit.md) | A; N: `transverse-gap-output.txt` |
| Discrete Coulomb comparison, four-order squared-gap expansion, near-critical exact pinning and curvature | [coulomb-pinning](../research/coulomb-pinning.md), [scientific-closure-audit](../research/scientific-closure-audit.md) | A; N: `coulomb-pinning-output.txt` |
| Independent narrow parameter-interval certificates at width 5 | [pinned-gap-certificate](../research/pinned-gap-certificate.md) | I: original `check_pinned_gap_certificate.py`, `pinned-gap-certificate-output.txt` |
| Integrated spectral count, fixed-layer integrated weight and strong-coupling pinning | [transverse-integrated-spectrum](../research/transverse-integrated-spectrum.md) | A; N: `2d-spectral-scaling-output.txt` |
| Lowest-edge DOS, joint limit centered at actual edge | [scientific-closure-audit](../research/scientific-closure-audit.md) | A |

**Supersession:** `research/transverse-integrated-spectrum.md` and older notes include intermediate open proof targets; use the later Coulomb proof and scientific closure audit for their final status. The historical handoff is preserved for provenance, not as the final proof. The manuscripts present the main argument and selected technical appendices; full supporting calculations are in `research/`.

**Limits:** all statements involving critical pinning take sufficiently small positive distance for each fixed width; no explicit threshold radius or full-coupling classification is claimed. In the fixed-coupling edge accumulation limit the level index tends to infinity, unlike the near-critical fixed-index law. Finite chain zero modes are not automatically infinite-chain eigenstates. Integrated count and fixed-layer weight use different normalizations. The archived certificate and root brackets have not been fully independently rerun for this packaging step.

## v0.2.0 Lean evidence (supplied audit)

The above analytical and numerical provenance remains unchanged. In addition, the supplied 500-declaration audit covers the exact fiber zero-mode threshold, essential bands and isolated zero mode, strict first positive isolated simple eigenvalue, fixed-space variational principle and Lipschitz/concavity estimates, actual two-dimensional fiber-union spectrum, all-positive-coupling zero eigenvector and isolation threshold, and diagonal kernel-projection Fourier bridge. See [precise theorem map](../formalization/README.md) and [audit log](../formalization/verification-zero-band.txt). The exact summed zero-band weight and Coulomb-tail modules are outside that recorded audit. The asymptotic, numerical and interval-certificate results have not been upgraded to Lean-verified status.
