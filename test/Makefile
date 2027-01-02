
all: run

.PHONY: run
run: rizin-testbins
	rz-test -L -e db/extras/ghidra_deobf_z3 db/extras

.PHONY: run-z3
run-z3: rizin-testbins
	rz-test -L db/extras/ghidra_deobf_z3

.PHONY: i
i: rizin-testbins
	rz-test -i -e db/extras/ghidra_deobf_z3 db/extras

rizin-testbins:
	git clone https://github.com/rizinorg/rizin-testbins --depth 1 rizin-testbins
