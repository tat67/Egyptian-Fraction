#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error -jobname=paper_watanabe main_watanabe.tex
test -s paper_watanabe.pdf
printf 'Generated %s/paper_watanabe.pdf\n' "$PWD"
