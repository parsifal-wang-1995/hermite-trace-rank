# Rebuild the reviewed manuscripts and run the companion proofs.
PYTHON ?= python3
BUILD_DIR ?= .build
STEMS = start-here recovering-supports three-sites
PDFS = $(STEMS:%=%.pdf)

.PHONY: all verify proofs full
all: $(PDFS)

verify:
	$(PYTHON) -B verify.py

proofs:
	bash lean/verify.sh

full: verify
	bash lean/verify.sh --full

start-here.pdf: recovering-supports.tex

%.pdf: %.tex style.tex | $(BUILD_DIR)
	latexmk -pdf -silent -interaction=nonstopmode -halt-on-error -outdir="$(BUILD_DIR)" "$*.tex"
	cp "$(BUILD_DIR)/$@" "$@"

$(BUILD_DIR):
	mkdir -p "$@"
