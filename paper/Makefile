# Builds main.pdf. Needs pdflatex and bibtex (TeX Live: latex-base,
# latex-recommended, latex-extra, fonts-recommended, bibtex-extra, lmodern).
main.pdf: main.tex refs.bib
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	bibtex main
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex

# The files arXiv wants: the source and the generated bibliography.
# The bundle is unpacked into a fresh directory and compiled there the way
# arXiv does it (pdflatex only, no bibtex, no refs.bib), so a bundle this
# target produces is known to build on its own. It then lists the open
# \todo notes, which must be gone before the bundle is submitted.
arxiv.tar.gz: main.pdf
	tar czf $@ main.tex main.bbl
	mkdir arxiv-check && tar xzf $@ -C arxiv-check
	cd arxiv-check && for i in 1 2 3; do \
	  pdflatex -interaction=nonstopmode -halt-on-error main.tex >/dev/null || exit 1; done
	@! grep -E 'Warning.*(undefined|Citation)|Overfull' arxiv-check/main.log
	@echo "arxiv.tar.gz builds on its own:" \
	  `grep -o 'Output written.*' arxiv-check/main.log`
	@rm -r arxiv-check
	@if grep '\\todo{' main.tex | grep -qv newcommand; then \
	  echo "NOT READY TO SUBMIT, open notes:"; \
	  grep -n '\\todo{' main.tex | grep -v newcommand | cut -c1-90; fi

clean:
	rm -f main.aux main.bbl main.blg main.log main.out main.pdf arxiv.tar.gz

.PHONY: clean
