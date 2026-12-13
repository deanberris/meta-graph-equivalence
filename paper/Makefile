# Builds main.pdf. Needs pdflatex and bibtex (TeX Live: latex-base,
# latex-recommended, latex-extra, fonts-recommended, bibtex-extra, lmodern).
main.pdf: main.tex refs.bib
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	bibtex main
	pdflatex -interaction=nonstopmode -halt-on-error main.tex
	pdflatex -interaction=nonstopmode -halt-on-error main.tex

# The files arXiv wants: the source and the generated bibliography.
arxiv.tar.gz: main.pdf
	tar czf $@ main.tex main.bbl

clean:
	rm -f main.aux main.bbl main.blg main.log main.out main.pdf arxiv.tar.gz

.PHONY: clean
