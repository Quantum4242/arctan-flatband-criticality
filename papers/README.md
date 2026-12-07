# Manuscripts

- `paper-en.tex` / `paper-en.pdf`: English research manuscript.
- `paper-zh.tex` / `paper-zh.pdf`: Chinese research manuscript with matching equation and figure labels.

Both use native LaTeX mathematics, internal cross-references and shared vector figures. The manuscripts are unsigned: no author, affiliation or email is supplied. They are academically formatted standalone drafts, not official APS publication proofs or submissions.

Build from this directory with a TeX Live installation providing `newtx`, `ctex` with Fandol, and the standard packages listed in the preambles:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper-en.tex
pdflatex -interaction=nonstopmode -halt-on-error paper-en.tex
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex
xelatex -interaction=nonstopmode -halt-on-error paper-zh.tex
```

Keep `../figures/` in the same relative location. References are included directly in the source, so no BibTeX run is required. Full technical records and source data accompany the papers in `../research/` and `../numerics/`.
