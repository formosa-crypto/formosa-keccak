# -*- Makefile -*-
# The checks that CI runs (README.md, Checking), each in the development
# shell of flake.nix named on its right.
include Makefile.conf

# a clone of formosa-libjade that has the commit named in flake.nix
LIBJADE ?= ../formosa-libjade

# --------------------------------------------------------------------
.PHONY: default proofs extraction sync ct test bench clean

default: proofs

proofs:                                         # default
	$(MAKE) -C proofs check

extraction:                                     # extraction
	$(MAKE) -C proofs check-extraction

# src/fips202, proofs/fips202 and proofs/safety are those of formosa-libjade
sync:                                           # any
	scripts/sync-libjade.py --check $(LIBJADE)

# --------------------------------------------------------------------
# Constant time: the C-ABI entry points in both modes of jasmin-ct (--sct:
# speculative constant time), then every variant of every procedure (the
# programs that the models are extracted from) without --sct.
JKCP    := $(wildcard src/fips202/*/JKCP.jazz)
HARNESS := proofs/fips202/extracted/toEC_keccak1600.jazz proofs/fips202/extracted/toEC_keccak1600_ASIZE.jazz

ct:                                             # bench
	@set -e; for f in $(JKCP); do for m in "" --sct; do \
	  echo "jasmin-ct $$m $$f"; \
	  $(JASMINCT) $(JCTFLAGS) $$m --doit $(JPATH) $$f; \
	done; done
	@set -e; for f in $(HARNESS); do \
	  echo "jasmin-ct --infer $$f"; \
	  $(JASMINCT) $(JCTFLAGS) --infer --doit $(JPATH) $$f; \
	done

test:                                           # bench
	$(MAKE) -C test/amd64/ref run
	$(MAKE) -C test/amd64/avx2 run

bench:                                          # bench
	$(MAKE) -C submodules/XKCP x86-64/libXKCP.so
	$(MAKE) -C bench run

# --------------------------------------------------------------------
clean:
	$(MAKE) -C proofs clean
	$(MAKE) -C test/amd64/ref realclean
	$(MAKE) -C test/amd64/avx2 realclean
