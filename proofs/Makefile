# -*- Makefile -*-
# Check the EasyCrypt proofs (scenarios of tests.config), and extract the
# EasyCrypt models of the Jasmin sources in ../src/fips202.

# --------------------------------------------------------------------
EASYCRYPT ?= easycrypt
JOBS      ?=
REPORT    ?=
CPUFACTOR ?=
ECFLAGS   ?=
ECRUNTEST ?= $(EASYCRYPT) runtest $(if $(JOBS),-jobs $(JOBS),) $(if $(REPORT),-report $(REPORT),) \
  $(if $(CPUFACTOR),-cpu-factor $(CPUFACTOR),) $(ECFLAGS)

# CPUFACTOR=<n>: the prover timeouts of the project files, multiplied by n, on
# a machine slower than the one they are set for. REPORT=<file>: the per-file
# report of runtest (YAML).

CONFIG    := tests.config
# the scenarios: the sections [test-<name>] of tests.config, in its order
SCENARIOS := $(shell sed -n 's/^\[test-\(.*\)\]$$/\1/p' $(CONFIG))

# --------------------------------------------------------------------
.PHONY: default check all scenarios $(SCENARIOS) clean

default: check

# `check`/`all` run every scenario in a single runtest invocation; each
# scenario is also a target on its own (e.g. `make fips202`).
check all:
	$(ECRUNTEST) $(CONFIG) $(SCENARIOS)

$(SCENARIOS):
	$(ECRUNTEST) $(CONFIG) $@

# the names of the scenarios, on one line
scenarios:
	@echo $(SCENARIOS)

# --------------------------------------------------------------------
# Extraction. The models are committed: `make extract` writes them again in
# place; `make check-extraction` fails if a file under proofs/ then differs
# from the committed one.
#
# The correctness models come from the jasmin2ec of Jasmin main (JASMIN2EC),
# those of fips202-barray from that of a Jasmin release (JASMIN2EC_BARRAY),
# and the safety models (`-m safety`) from that of the Jasmin branch
# safety-assert2 (JASMIN2EC_SAFETY). The *_ASIZE models are the array variants
# at the dummy size _ASIZE = 999, which the proofs abstract over the size
# (checked by the *_checkXtr.ec files).

JASMIN2EC        ?= jasmin2ec-main
JASMIN2EC_BARRAY ?= jasmin2ec-release
JASMIN2EC_SAFETY ?= jasmin2ec-safety

KECCAK := -I Keccak=../src/fips202

# The array theories of arrays/ are those of the old model and the byte arrays
# (BArray, SBArray) of the safety models; the other array theories that
# jasmin2ec writes go to SCRATCH.
SCRATCH := .extraction-arrays
OLD     := $(JASMIN2EC) --array-model=old --output-array=arrays
BARRAY  := $(JASMIN2EC_BARRAY) --array-model=barray --output-array=$(SCRATCH)
SAFETY  := $(JASMIN2EC_SAFETY) -m safety --array-model=barray --output-array=$(SCRATCH)

.PHONY: extract extract-correctness extract-barray extract-safety \
        check-extraction extraction-unchanged
.NOTPARALLEL: # the extractions share SCRATCH

extract: extract-correctness extract-barray extract-safety

extract-correctness:
	$(OLD) $(KECCAK) fips202/extracted/toEC_keccak1600.jazz \
	  -o fips202/extracted/Keccak1600_Jazz.ec
	$(OLD) $(KECCAK) fips202/extracted/toEC_keccak1600_ASIZE.jazz \
	  -o fips202/extracted/Keccak1600_Jazz_ASIZE.ec

extract-barray:
	rm -rf $(SCRATCH) && mkdir $(SCRATCH)
	$(BARRAY) $(KECCAK) fips202-barray/extracted/toEC_keccak1600.jazz \
	  -o fips202-barray/extracted/Keccak1600_Jazz.ec
	$(BARRAY) $(KECCAK) fips202-barray/extracted/toEC_keccak1600_ASIZE.jazz \
	  -o fips202-barray/extracted/Keccak1600_Jazz_ASIZE.ec
	rm -rf $(SCRATCH)

extract-safety:
	rm -rf $(SCRATCH) && mkdir $(SCRATCH)
	$(SAFETY) $(KECCAK) safety/fips202/extracted/toEC_keccak1600.jazz \
	  -o safety/fips202/extracted/Keccak1600_Jazz_safety.ec
	$(SAFETY) $(KECCAK) safety/fips202/extracted/toEC_keccak1600_ASIZE.jazz \
	  -o safety/fips202/extracted/Keccak1600_Jazz_ASIZE_safety.ec
	cp $(SCRATCH)/BArray*.ec $(SCRATCH)/SBArray*.ec arrays/
	rm -rf $(SCRATCH)

check-extraction: extract
	@$(MAKE) --no-print-directory extraction-unchanged

# no file under proofs/ differs from the committed one
extraction-unchanged:
	@if [ -n "$$(git status --porcelain -- .)" ]; then \
	  echo "the committed models are not the extraction of ../src/fips202:"; \
	  git status --short -- .; \
	  exit 1; \
	fi
	@echo "extracted models up to date"

# --------------------------------------------------------------------
clean:
	find . -name '*.eco' -print0 | xargs -0 rm -f
