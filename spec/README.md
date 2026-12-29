# Local copy of selected files from crypto-specs

The part of [`crypto-specs`](https://github.com/formosa-crypto/crypto-specs)
needed to use its FIPS 202 specification (`FIPS202_SHA3_Spec.ec`), so that
projects depending on it do not need the nested submodule. The files are
unmodified copies from commit `fb05059`, in the same directory layout.

The proofs in `proof/` do not use this copy: they need more of
`crypto-specs`, and take it from `submodules/crypto-specs`.
