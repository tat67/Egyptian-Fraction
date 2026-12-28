# Manuscript with the accelerated computation

[Read the PDF](semiprime_astra.pdf) or [download the complete TeX source](semiprime_astra.tex). Page 37 links to the [immutable source and evidence tree](https://github.com/tat67/Egyptian-Fraction/tree/3e1462a83829792162b54d0e364511cdd2d86acd/astra). The code and its verification status are described in [the accompanying README](../README.md).

The starting text is [arXiv:2612.20843v2](https://arxiv.org/abs/2612.20843v2), whose self-contained source differs from the older repository manuscript. The addendum preserves the original 36 pages and explains the independent computation, the limits of the Lean audit and the role of GPT-6.3 Astra. This is a repository revision. The arXiv record is unchanged.

## Build

Run from this directory with latexmk, pdfLaTeX and TeX Live including Latin Modern, TikZ, the recommended fonts and LaTeX extra packages. All tables and references are embedded. No bibliography processor, external figures or shell escape are required. Verify the distributed hashes before rebuilding because PDF timestamps can vary.

```sh
sha256sum -c SHA256SUMS
latexmk -pdf -interaction=nonstopmode -halt-on-error -no-shell-escape semiprime_astra.tex
```

The reference build used pdfTeX 1.40.26 and latexmk 4.86. It produced 37 pages with no unresolved references or overfull boxes. The only package warning concerned disabled shell escape for epstopdf. The source link uses the full commit hash even though the displayed text abbreviates it to 12 characters.
