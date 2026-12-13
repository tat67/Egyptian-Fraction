#!/usr/bin/env bash
# The revised manuscript embeds its tables, formatting and bibliography.
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
tar -czf "$build/arxiv_source.tar.gz" main.tex
tar -xzf "$build/arxiv_source.tar.gz" -C "$build"
(
  cd "$build"
  for i in 1 2 3; do
    pdflatex -interaction=nonstopmode -halt-on-error main.tex > /dev/null || { tail -40 main.log; exit 1; }
  done
  if grep -nE 'undefined|Overfull|Underfull|^!|Rerun to get' main.log; then
    exit 1
  fi
  grep 'Output written on' main.log
)
mkdir -p arxiv
cp "$build/arxiv_source.tar.gz" arxiv/
cp "$build/main.pdf" main.pdf
