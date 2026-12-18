# Paper

`main.tex` is the paper, for arXiv and for journal submission. It went
out of draft on 2026-12-18, with the release `paper-v0.3`;
`refs.bib` is its bibliography.

```sh
make              # main.pdf (pdflatex, bibtex)
make arxiv.tar.gz # the source bundle arXiv takes: main.tex and main.bbl;
                  # checks that it builds alone and lists the open notes
make clean
```

It needs TeX Live with the collections `latex-base`, `latex-recommended`,
`latex-extra`, `fonts-recommended`, `bibtex-extra` and `lmodern`. The PDF
is not kept in the repository.

## Rules for this draft

- Every theorem the paper names is a declaration in `MetaGraph/`. A claim
  goes in the paper only as proved (in Lean or Pia), measured, or cited,
  as in the rest of the repository.
- **Self-contained.** The paper is written for a reader with neither Lean
  nor access to this repository. Each definition and result is stated in
  ordinary notation, each result has a proof or a proof sketch that
  follows the Lean proof, and a `Lean:` line (the `\mc` macro) names the
  declarations it transcribes. When a Lean statement changes, change the
  statement in the paper with it: the transcription is by hand and no
  tool checks it.
- **Authors.** Dean Michael Berris (first author) and Sagar Kulkarni,
  both at d-Matrix, added at the owner's request on 2026-12-17. The
  acknowledgements thank Sree Ganesan, Jeremy Roberson and Mehrnoosh
  Heidarpour (d-Matrix) for reviews of the draft, added at the owner's
  request on 2026-12-18. Nobody else is named, as an author or in the
  acknowledgements, until they have agreed to it.
- `\drafttrue` in `main.tex` shows open `\todo` notes in red and makes
  the date line read "draft of (today); not yet submitted". The paper is
  out of draft (`\draftfalse`).
- **Date.** 18 December 2026, the day the paper went out of draft at the
  owner's direction, written out in `\date` so later builds keep it.
  Change it when a revised version is published.
- **Archive.** The Zenodo archive is of the repository, and its creator
  is the first author alone (`.zenodo.json`, and the `authors` of
  `CITATION.cff`), as the owner directed on 2026-12-18. The paper's two
  authors are in `preferred-citation` of `CITATION.cff`.
- **AI assistance.** The acknowledgements state it, with the wording the
  owner confirmed on 2026-12-18, and name the harness and the models, as
  recorded in the `Co-Authored-By` trailers of the commits.
- Entries in `refs.bib` are grouped by how they were checked; the header
  of the file defines the groups. Every entry's record is checked. Three
  are marked "not read": the record is checked but the text was not
  read, and each is cited only for the attribution later papers give it.
  The first author accepted those three as cited on 2026-12-18.

Open items before submission: #73.

## arXiv

`make arxiv.tar.gz` makes the upload, and `arxiv-metadata.md` has the
text for arXiv's form (title, authors, plain-text abstract, suggested
categories and licence). When the abstract in `main.tex` changes, change
it there too. An author submits it; the bundle is ready only when the
target reports no open notes.

## Releases

The paper names the release it describes (`paper-v0.N`), and the
`version:` field of `CITATION.cff` names the same one. When the paper or
the artifact it describes changes materially, bump both in one pull
request and merge it. The workflow `.github/workflows/paper.yml` then
builds the PDF, creates the tag and the release on the merge commit, and
attaches the PDF. It does nothing when the tag already exists, and it
fails a pull request in which the two names differ or the paper does not
build.

Zenodo archives every published release and mints a DOI for it, which
cannot be undone, so the bump is the decision to release. Afterwards add
the new DOI to the table in the top-level `README.md`.

The paper cites the DOI that resolves to the latest archive, since the
DOI of a release exists only after the release is published.
