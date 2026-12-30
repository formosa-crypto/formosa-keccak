require import AllCore List Int IntDiv.

from Jasmin require import JModel_x86.

from CryptoSpecs require import FIPS202_SHA3 FIPS202_Keccakf1600.
from CryptoSpecs require import Keccakf1600_Spec.

from Keccak require import Keccakf1600_ref.
from Keccak require import Keccak1600_ref.
from Keccak require import Keccak1600_avx2x4.

require import Keccak_bindings.

from JazzEC require import Keccak1600_Jazz.
from JazzEC require import BArray3 BArray32 BArray40 BArray160 BArray192 BArray200 BArray208 BArray224 BArray800 BArray808 SBArray208_200 SBArray808_800.
require import Keccak1600_barrays.
from JazzEC require import Array100.

from Keccak require import Avx2_extra.
from Keccak require import Keccakf1600_avx2x4_ref.
from Keccak require import Keccakf1600_avx2x4_alt.
from Keccak require import Keccakf1600_avx2x4_nat.

lemma keccakf1600_avx2x4_ll: islossless M._keccakf1600_avx2x4.
proof.
proc.
seq 1: true => //; first by inline*; auto.
if; first by call keccakf1600_avx2x4_alt_ll.
if; first by call keccakf1600_avx2x4_nat_ll.
by call keccakf1600_avx2x4_ref_ll.
qed.

hoare keccakf1600_avx2x4_h _a:
  M._keccakf1600_avx2x4
 : st4x a = _a
 ==> st4x res = st4x_map keccak_f1600_op _a.
proof.
proc.
seq 1: (st4x a = _a); first by inline*; auto.
if; first by ecall (keccakf1600_avx2x4_alt_h (st4x a)).
if; first by ecall (keccakf1600_avx2x4_nat_h (st4x a)).
by ecall (keccakf1600_avx2x4_ref_h (st4x a)).
qed.

phoare keccakf1600_avx2x4_ph _a:
 [ M._keccakf1600_avx2x4
 : st4x a = _a
 ==> st4x res = st4x_map keccak_f1600_op _a
 ] = 1%r.
proof.
by conseq keccakf1600_avx2x4_ll (keccakf1600_avx2x4_h _a).
qed.

