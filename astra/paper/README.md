# Manuscript with the accelerated computation

[Read the PDF](semiprime_astra.pdf) or [download the complete TeX source](semiprime_astra.tex). Page 37 links to the [immutable source and evidence tree](https://github.com/tat67/Egyptian-Fraction/tree/3e1462a83829792162b54d0e364511cdd2d86acd/astra). The code and its verification status are described in [the accompanying README](../README.md).

The starting text is [arXiv:2612.20843v2](https://arxiv.org/abs/2612.20843v2), whose self-contained source differs from the older repository manuscript. The revision retains the 36-page main text and appendices, with the initial and revision dates on page 1, an additional AI disclosure on page 33 and corrected subscripts for the Lean identifiers on page 36. The addendum on page 37 explains the independent computation, the limits of the Lean audit and the role of GPT-6.3 Astra. This is a repository revision. The arXiv record is unchanged.

## Finding the evidence

The links on page 37 use the fixed commit [3e1462a83829](https://github.com/tat67/Egyptian-Fraction/tree/3e1462a83829792162b54d0e364511cdd2d86acd/astra). In print, join `astra/`, the directory in the middle column and the filename on the right.

- [Reproduction instructions](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/README.md#L22) and [C++ source](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/comparison/solve_gpt.cpp)
- [Executable search](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/Audit/Jobs.lean#L50) and [exhaustiveness theorems](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/Audit/Result.lean#L13-L14)
- [Remaining numerical obligation](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/Audit/Result.lean#L39-L42). This theorem proves an equivalence. The closed length equality is still a compiled result.
- [79 output](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/Audit/Raw79.lean#L709), [83 output](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/Audit/Raw83.lean#L709) and [counts for the explicit lists](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/Audit/Verdict.lean#L23-L27)
- [Axiom dependencies](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/logs/axioms.log), [build checks](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/logs/star271-verified.log) and [fresh replay](https://github.com/tat67/Egyptian-Fraction/blob/3e1462a83829792162b54d0e364511cdd2d86acd/astra/audit/logs/star271-fresh.log)

## Build

Run from this directory with latexmk, pdfLaTeX and TeX Live including Latin Modern, TikZ, the recommended fonts and LaTeX extra packages. All tables and references are embedded. No bibliography processor, external figures or shell escape are required. Verify the distributed hashes before rebuilding because PDF timestamps can vary.

```sh
sha256sum -c SHA256SUMS
latexmk -pdf -interaction=nonstopmode -halt-on-error -no-shell-escape semiprime_astra.tex
```

The reference build used pdfTeX 1.40.26 and latexmk 4.86. It produced 37 pages with no unresolved references or overfull boxes. The only package warning concerned disabled shell escape for epstopdf. The source link uses the full commit hash even though the displayed text abbreviates it to 12 characters.
