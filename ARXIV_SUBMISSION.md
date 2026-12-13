# Submitting the paper to arXiv

This guide covers the manuscript in [`paper/`](paper/README_PAPER.md). The upload file is [`paper/arxiv/arxiv_source.tar.gz`](paper/arxiv/arxiv_source.tar.gz). Rebuild it with `bash paper/make_arxiv.sh`, which also test-compiles it the way arXiv does: pdfLaTeX only, with the bibliography embedded in `main.tex`.

## 1. Before you submit (the author's own checks)

arXiv holds the listed author responsible for everything in the submission. Since May 2026 it bans authors for one year when a submission shows unchecked AI output: hallucinated references, leftover chatbot comments, or unedited placeholder instructions. See the reports in [Nature](https://www.nature.com/articles/d41586-026-01595-5) and [TechCrunch](https://techcrunch.com/2026/05/16/research-repository-arxiv-will-ban-authors-for-a-year-if-they-let-ai-do-all-the-work/).

The manuscript was drafted with Claude Code, so the author should do the following personally:

* **Read the whole PDF** and make sure you can stand behind every claim. The computational status of each result is stated in Figure 1 and Sections 6–10.
* **Author name.** The paper lists **John Doe**. arXiv expects real names, and the name in the metadata must match the PDF. If "John Doe" is a stand-in, change `\author{...}` in `paper/main.tex` and rebuild.
* **AI disclosure (Section 13).** Review the descriptions of Claude Code and OpenAI Codex use and confirm the verification scope.
* **References.** All 13 entries were checked on 2026-09-30 against publisher, arXiv or library listings found by web search, and each is cited for what it contains. Direct access to arXiv and to publisher sites was blocked in the environment that prepared the paper. It is still worth opening each item yourself, in particular the preprints Watanabe (arXiv:2009.03275), Li (arXiv:2606.15159) and Czenky et al. (arXiv:2507.03727).
* **Optional.**
  * Johnson (1978) is now mentioned only as recorded in Watanabe's abstract. Secondary sources give it as a letter to the editor in *Crux Mathematicorum* 4 (1978), p. 190, and the Crux back issues are online at the Canadian Mathematical Society. If you check that page, you can cite the letter directly again.
  * You can also compare Watanabe's 17 examples with the 17 solutions of type (i) in Appendix A. By Theorem B they must be among the 23.

## 2. Code and data link

The manuscript cites [the original computational snapshot](https://github.com/tat67/Egyptian-Fraction/tree/e7d2e000c493431a11809c5bae9f94bcc5c0a3b1). The additional [verification files](fullcheck/) are on this branch. No new tag is needed.

## 3. arXiv account and endorsement

1. Register at <https://arxiv.org/user/register> with your real name and affiliation.
2. First-time submitters to a category usually need an **endorsement**.
   * For mathematics, since 10 December 2025 an institutional e-mail address alone no longer grants automatic endorsement. See the [arXiv blog](https://blog.arxiv.org/arxiv/2025/12/10/updated-endorsement-policy-for-arxiv-mathematics).
   * When you start the submission, arXiv shows an endorsement code. Send it to an established author in **math.NT**, who endorses you at <https://arxiv.org/auth/endorse>.

## 4. The submission form

1. *Start new submission*. Confirm that you are an author, and choose a license. The default "arXiv.org perpetual, non-exclusive license" keeps journal options open; CC BY 4.0 is also common.
2. **Primary category: math.NT** (Number Theory). A cross-list is optional, for example cs.LO for the Lean part.
3. **Upload** `paper/arxiv/arxiv_source.tar.gz` and let arXiv process it. Check the generated PDF carefully:
   * 36 pages;
   * the references present;
   * Figure 1;
   * Appendix B (the verbatim Lean code with Unicode symbols).
4. **Metadata**. Paste the fields below.
5. Preview, then submit. Submissions received before the daily cutoff are announced the next weekday.

| field | value |
|---|---|
| Title | `Integral sums of reciprocals of distinct squarefree semiprimes: The minimum of 47 terms and all representations of 1 with 47 or 48 terms` |
| Authors | Use the final author name from the manuscript. |
| Comments | `36 pages, 1 figure. Code, data and Lean 4 formalization: https://github.com/tat67/Egyptian-Fraction/tree/e7d2e000c493431a11809c5bae9f94bcc5c0a3b1` |
| MSC class | `11D68 (Primary) 11Y50, 68V20 (Secondary)` |
| Report number, Journal-ref, DOI | leave empty |

Use the [revised abstract](paper/abstract.txt) for the abstract field.

## 5. After the announcement

* Mistakes can be corrected by a *replacement*, which creates version v2. Earlier versions stay visible.
* When the paper is published, add the journal reference and DOI to the arXiv metadata.
