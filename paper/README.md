# Paper

`main.tex` is a draft of the paper for arXiv and for journal submission;
`refs.bib` is its bibliography.

```sh
make              # main.pdf (pdflatex, bibtex)
make arxiv.tar.gz # the source bundle arXiv takes: main.tex and main.bbl
make clean
```

It needs TeX Live with the collections `latex-base`, `latex-recommended`,
`latex-extra`, `fonts-recommended`, `bibtex-extra` and `lmodern`. The PDF
is not kept in the repository.

## Rules for this draft

- Every theorem the paper names is a declaration in `MetaGraph/`. A claim
  goes in the paper only as proved (in Lean or Pia), measured, or cited,
  as in the rest of the repository.
- **Authors.** The first author is fixed. Nobody else is named, as an
  author or in the acknowledgements, until they have agreed to it.
- Red notes in the PDF are open items. `\draftfalse` in `main.tex` hides
  them.
- Entries in `refs.bib` are grouped by how well they were checked.

Open items before submission: #73.
