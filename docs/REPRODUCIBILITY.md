# Reproduction / 复现指南

Run commands at the repository root unless stated otherwise. Python 3 with NumPy, SciPy, Matplotlib, Numba and mpmath is needed; versions used in the new plotting run are pinned in `numerics/requirements.txt`.

```sh
python -m pip install -r numerics/requirements.txt
python numerics/make_figures.py
```

This generates six two-panel vector PDFs and the CSV files in `numerics/`. Figure 1 is analytical geometry. Figures 2, 3(a) and 6(a) include fresh floating-point finite-chain tridiagonal calculations. Figure 3(b), Figure 4(b), Figure 5 and Figure 6(b) read the original supplied logs; Figure 4(a) evaluates Airy functions. All are theoretical/numerical results, not experimental measurements. The two README PNGs are renders of figures 1 and 6; they can be recreated with `pdftoppm -singlefile -png -r 180 figures/01_model.pdf figures/01_model` and the analogous command for `06_transverse`.

## Original proof and numerical checks

The `research/` directory preserves the source notes and scripts with their original filenames and relative links. From that directory, for example:

```sh
python check_fixed_alpha.py
python check_coulomb_pinning.py
python check_pinned_gap_certificate.py
```

The latter two respectively check the Coulomb comparison and holdout gaps, and the two earlier parameter-interval certificates. `check_wall_cancellation.py` includes interval evaluations of reduced-coefficient zeros. Some full-size runs have very large recurrence lengths and substantial runtime; read each script before running. Do not mistake an ordinary double-precision Sturm count for interval certification. The original logs are preserved, not all regenerated during this packaging step.

Verify original research-file integrity on systems with `sha256sum`:

```sh
cd research
sha256sum -c ../records/RESEARCH_SHA256SUMS.txt
```

See [paper build instructions](../papers/README.md) and [Lean status](../formalization/README.md). The release audit records exactly which checks were performed during packaging.

## Lean v0.2.0

See [formalization README](../formalization/README.md) for the pinned Lean/Mathlib environment and build commands. The original local audit covers 20 mathematical modules and 500 declarations; two additional source modules are outside that audit. From the repository root, verify the packaged snapshot with:

```sh
sha256sum -c records/FORMALIZATION_SHA256SUMS.txt
```
