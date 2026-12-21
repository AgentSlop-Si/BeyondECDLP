PREPRINT_DIR := preprints/Eisenstein-and-Cyclotomic-Subexponential-Discrete-Logarithms-December-17-2026
CSC ?= csc.exe

.PHONY: source check-source paper check-lean examples verify

source:
	rm -f "$(PREPRINT_DIR)/hexagon-source.zip"
	(cd "$(PREPRINT_DIR)/build" && zip -q -X ../hexagon-source.zip *.tex)
	(cd "$(PREPRINT_DIR)" && sha256sum hexagon-source.zip > hexagon-source.sha256)

check-source:
	(cd "$(PREPRINT_DIR)" && sha256sum -c SHA256SUMS.txt && sha256sum -c hexagon-source.sha256)

paper:
	mkdir -p dist/beyond-ecdlp
	cp "$(PREPRINT_DIR)/build/"*.tex dist/beyond-ecdlp/
	(cd dist/beyond-ecdlp && pdflatex -no-shell-escape -interaction=nonstopmode main.tex && pdflatex -no-shell-escape -interaction=nonstopmode main.tex && pdflatex -no-shell-escape -interaction=nonstopmode main.tex)

check-lean:
	(cd "$(PROJECT_LEAN)" && lake build GlvNetFwht && lake env lean audit_glvnet_axioms.lean)

examples:
	$(CSC) /nologo /optimize+ /warnaserror+ /reference:System.Numerics.dll /out:dist_Exp24.exe "$(PROJECT_EXPERIMENTS)/Exp24_V14UnconditionalUpgradesAndBarriers.cs" && ./dist_Exp24.exe && rm -f dist_Exp24.exe

verify: check-source check-lean examples
