# formosa-keccak
Implementation of Keccak and related functions (SHA3, SHAKE, etc.)


## Caution! Work in progres...


## Layout

| Path | Content |
| --- | --- |
| `src/fips202` | the Jasmin sources for x86-64: single lane (`ref`), AVX2 (`avx2`) and AVX2 4-way (`avx2`), with their C-ABI entry points (`JKCP.jazz`) ¹ |
| `src/armv7m` | the Jasmin sources for ARMv7-M |
| `proofs/fips202` | FIPS 202 in EasyCrypt (`spec`), and functional correctness of `src/fips202`, on the models with one array type per element type (`--array-model=old`) ¹ |
| `proofs/fips202-barray` | functional correctness on the models with byte arrays (`--array-model=barray`) |
| `proofs/safety/fips202` | safety of `src/fips202` (`-m safety`, byte arrays) ¹ |
| `proofs/core`, `proofs/arrays` | the EasyCrypt lemmas and array theories that these proofs need ¹ |
| `test`, `bench` | tests, and benchmarks against [XKCP](https://github.com/XKCP/XKCP) |

¹ From [formosa-libjade](https://github.com/formosa-crypto/formosa-libjade),
unchanged, at the commit named in `flake.nix`: changes go to formosa-libjade
first. The only exception is the line in `CHANGED` of `scripts/sync-libjade.py`.
To move to the current commit of a clone of it:

```
scripts/sync-libjade.py <clone>
nix flake lock
make -C proofs extract
```

and then check the proofs of `proofs/fips202-barray` again.


## Toolchain

`flake.nix` gives the toolchain of that commit of formosa-libjade, in three
shells (`nix develop --impure .#<shell>`), with EasyCrypt pinned and one more
`jasmin2ec`. CI runs everything in them.

| Shell | Tools |
| --- | --- |
| `default`, for the proofs | EasyCrypt `2d0a390` (input `easycrypt`); Z3 4.13 and CVC5 1.3; the EasyCrypt library of Jasmin (eclib), from Jasmin `main` |
| `extraction` | `jasmin2ec-main` (Jasmin `main`) for the models of `proofs/fips202`, `jasmin2ec-release` (Jasmin 2026.09.1, input `jasmin-release`) for those of `proofs/fips202-barray`, `jasmin2ec-safety` (branch `safety-assert2`) for the safety models |
| `bench`, for tests, benchmarks and constant time | `jasminc` and `jasmin-ct` 2026.09.0, clang, xsltproc |

This EasyCrypt is commit `53ad286` of `main` plus the operator kinds
`uextract`, `uinsert` and `oflist` of `bind op`, which `main` does not have (tag
`jasmincode-pin` of `github.com/bacelar/easycrypt`). `proofs/fips202-barray`
needs them: see [its README](proofs/fips202-barray/README.md#checking).

Without nix: install these versions of the tools, run `easycrypt why3config`,
and point EasyCrypt to the eclib of Jasmin `main`:

```
export EC_RDIRS="Jasmin:<jasmin>/eclib"
```


## Checking

| Command | Shell | What it checks |
| --- | --- | --- |
| `make -C proofs <scenario>` | `default` | the proofs: `core`, `fips202`, `fips202-safety`, `fips202-barray` (`proofs/tests.config`) |
| `make extraction` | `extraction` | the committed models are the extraction of `src/fips202` |
| `make sync LIBJADE=<clone>` | any | the files from formosa-libjade are unchanged, except the line in `CHANGED` |
| `make ct` | `bench` | constant time, with and without speculation (`jasmin-ct`) |
| `make test` | `bench` | the tests |
| `make bench` | `bench` | the benchmarks (needs the submodule `submodules/XKCP`) |

For example `nix develop --impure -c make -C proofs fips202 JOBS=8`. The
options of the proof runs are described in `proofs/Makefile`.
