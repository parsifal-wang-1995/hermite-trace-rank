# Rebuild the manuscripts with TeX Live and latexmk.
PYTHON ?= python3
BUILD_DIR ?= .build
STEMS = start-here recovering-supports first-reading beyond-degree three-sites real-symmetries one-normal
PDFS = $(STEMS:%=%.pdf)

.PHONY: all verify reader
all: $(PDFS)

verify:
	$(PYTHON) -B verify_study.py

reader: all $(BUILD_DIR)/reading-map.pdf assemble.py
	$(PYTHON) -B assemble.py "$(BUILD_DIR)/reading-map.pdf" reading-edition.pdf

$(BUILD_DIR)/reading-map.pdf: reading-map.tex style.tex | $(BUILD_DIR)
	latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir="$(BUILD_DIR)" reading-map.tex

start-here.pdf: recovering-supports.tex
first-reading.pdf: beyond-degree.tex

%.pdf: %.tex style.tex | $(BUILD_DIR)
	latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir="$(BUILD_DIR)" "$*.tex"
	cp "$(BUILD_DIR)/$@" "$@"

$(BUILD_DIR):
	mkdir -p "$@"
