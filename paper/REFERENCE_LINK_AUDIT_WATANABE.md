# Watanabe manuscript: changes and reference-link audit

Date: 2026-12-13 (JST). Base: `84ee5888f3b87151e7eda09c6b2fdd8427127ec4`.

The new standalone manuscript, `main_watanabe.tex`, assumes the current author is the same person as the sole author of arXiv:2009.03275. Its author field and self-references in the abstract, introduction and discussion are revised accordingly. The 2020 citation remains in the bibliography. Mathematical claims, proofs, computations and AI disclosure are unchanged. No affiliation has been inferred.

All 13 bibliography entries have explicit hyperlinks. The following is a destination/metadata audit (not a test of the compiled PDF's annotations).

| Reference | Destination | Result |
|---|---|---|
| Butler, Erdős & Graham (2015) | https://math.colgate.edu/~integers/p51/p51.pdf | Journal PDF retrieved; first-page title and authors match. |
| Czenky et al. (2025) | https://arxiv.org/abs/2507.03727 | arXiv record retrieved; match. |
| de Moura & Ullrich (2021) | https://link.springer.com/chapter/10.1007/978-3-030-79876-5_37 | Publisher record retrieved; match. |
| Erdős & Graham (1980) | https://ci.nii.ac.jp/ncid/BA00634411 | CiNii catalogue retrieved; title, authors, series and year match; not full text. |
| Graham (1964) | https://academic.oup.com/plms/article-abstract/s3-14/2/193/1490777 | Publisher search result; DOI, title and bibliographic data match. |
| Graham (2013) | https://link.springer.com/chapter/10.1007/978-3-642-39286-3_9 | Publisher record retrieved; match; pp. 289–309. |
| Guy (2004) | https://link.springer.com/book/10.1007/978-0-387-26677-0 | Publisher record; title, third edition and author match. |
| Li (2026) | https://arxiv.org/abs/2606.15159 | arXiv search metadata matches, but direct page retrieval failed in this environment. A matching v2 alternate record is available at https://arxiv.symmetricfunctions.com/paper/2606.15159v2 . |
| Pollard (1975) | https://link.springer.com/article/10.1007/BF01933667 | Publisher record retrieved; match. |
| Rabin (1980) | https://www.sciencedirect.com/science/article/pii/0022314X80900840 | Publisher search metadata matches; direct retrieval failed. Alternate university record: https://cris.huji.ac.il/en/publications/probabilistic-algorithm-for-testing-primality/ . |
| Sorenson & Webster (2017) | https://arxiv.org/abs/1509.00864 | arXiv record retrieved; match; published DOI 10.1090/mcom/3134. |
| The mathlib Community (2020) | https://doi.org/10.1145/3372885.3373824 | DOI matches the paper and project citation; direct retrieval failed. Open preprint retrieved: https://arxiv.org/abs/1910.09336 . |
| Watanabe (2020) | https://arxiv.org/abs/2009.03275 | arXiv record retrieved; author Tatsuru Watanabe, revised 9 September 2020; 17 representations with 47 terms and the minimality conjecture confirmed as content of the abstract. |

## Build

From the repository root, run `bash paper/build_watanabe.sh` (requires latexmk and a TeX Live installation with the packages used by the manuscript). It will generate `paper/paper_watanabe.pdf` without replacing `paper/paper.pdf` or `paper/main.tex`.

The PDF has not been compiled or uploaded in the editing environment because the repository source cannot be transferred to its local TeX runtime. After building, verify the displayed author, the PDF metadata, bibliography hyperlinks and layout before submission. Publisher full text may require subscription. This audit verifies bibliography identification, not independent mathematical correctness.
