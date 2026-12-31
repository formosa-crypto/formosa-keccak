require import AllCore IntDiv CoreMap List Distr.
from Jasmin require import JModel_x86 Jcheck JSafety.

(** Sanity check: the module MM of the abstract theory KeccakUpdstateAvx2x4Safety (Keccak1600x4_safety.ec)
    is the abstraction over the array size of the procedures extracted at
    _ASIZE = 999 (Keccak1600_Jazz_ASIZE_safety), and the safety
    specifications stated there over MM are those of the extraction. This is
    also how a client uses the library at a given size: instantiate the theory,
    prove its own extraction equivalent to MM (sim) and transfer the safety
    lemmas (conseq). *)

from JazzEC require import Keccak1600_Jazz_ASIZE_safety.
from JazzEC require import BArray999.
require import Keccak1600x4_safety.

clone import KeccakUpdstateAvx2x4Safety as A999
 with op _ASIZE <- 999,
      theory A <- BArray999
      proof _ASIZE_ge0 by done, _ASIZE_u64 by done.

equiv a999__add_bcast_updstate_avx2x4_eq:
 M._add_bcast_updstate_avx2x4 ~ MM._add_bcast_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999__absorb_bcast_updstate_avx2x4_eq:
 M._absorb_bcast_updstate_avx2x4 ~ MM._absorb_bcast_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999__add_updstate_avx2x4_eq:
 M._add_updstate_avx2x4 ~ MM._add_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999__absorb_updstate_avx2x4_eq:
 M._absorb_updstate_avx2x4 ~ MM._absorb_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999__dump_updstate_avx2x4_eq:
 M._dump_updstate_avx2x4 ~ MM._dump_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999__squeeze_updstate_avx2x4_eq:
 M._squeeze_updstate_avx2x4 ~ MM._squeeze_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_absorb_bcast_updstate_avx2x4_eq:
 M.absorb_bcast_updstate_avx2x4 ~ MM.absorb_bcast_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_absorb_updstate_avx2x4_eq:
 M.absorb_updstate_avx2x4 ~ MM.absorb_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_squeeze_updstate_avx2x4_eq:
 M.squeeze_updstate_avx2x4 ~ MM.squeeze_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

lemma a999__add_bcast_updstate_avx2x4_safety _st _b_st _at _buf _b_buf _off _upto :
  Keccak1600_Jazz_ASIZE_safety._add_bcast_updstate_avx2x4_spec _st _b_st _at _buf _b_buf _off _upto.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._add_bcast_updstate_avx2x4_spec.
move: (A999._add_bcast_updstate_avx2x4_proof _st _b_st _at _buf _b_buf _off _upto); rewrite /A999._add_bcast_updstate_avx2x4_spec => h.
by conseq a999__add_bcast_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999__absorb_bcast_updstate_avx2x4_safety _st _b_st _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety._absorb_bcast_updstate_avx2x4_spec _st _b_st _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._absorb_bcast_updstate_avx2x4_spec.
move: (A999._absorb_bcast_updstate_avx2x4_proof _st _b_st _buf _b_buf _len); rewrite /A999._absorb_bcast_updstate_avx2x4_spec => h.
by conseq a999__absorb_bcast_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999__add_updstate_avx2x4_safety _st _b_st _at _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _off _upto :
  Keccak1600_Jazz_ASIZE_safety._add_updstate_avx2x4_spec _st _b_st _at _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _off _upto.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._add_updstate_avx2x4_spec.
move: (A999._add_updstate_avx2x4_proof _st _b_st _at _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _off _upto); rewrite /A999._add_updstate_avx2x4_spec => h.
by conseq a999__add_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999__absorb_updstate_avx2x4_safety _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len :
  Keccak1600_Jazz_ASIZE_safety._absorb_updstate_avx2x4_spec _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._absorb_updstate_avx2x4_spec.
move: (A999._absorb_updstate_avx2x4_proof _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len); rewrite /A999._absorb_updstate_avx2x4_spec => h.
by conseq a999__absorb_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999__dump_updstate_avx2x4_safety _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _off _st _b_st _at _upto :
  Keccak1600_Jazz_ASIZE_safety._dump_updstate_avx2x4_spec _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _off _st _b_st _at _upto.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._dump_updstate_avx2x4_spec.
move: (A999._dump_updstate_avx2x4_proof _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _off _st _b_st _at _upto); rewrite /A999._dump_updstate_avx2x4_spec => h.
by conseq a999__dump_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999__squeeze_updstate_avx2x4_safety _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len :
  Keccak1600_Jazz_ASIZE_safety._squeeze_updstate_avx2x4_spec _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._squeeze_updstate_avx2x4_spec.
move: (A999._squeeze_updstate_avx2x4_proof _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len); rewrite /A999._squeeze_updstate_avx2x4_spec => h.
by conseq a999__squeeze_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999_absorb_bcast_updstate_avx2x4_safety _st _b_st _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety.absorb_bcast_updstate_avx2x4_spec _st _b_st _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.absorb_bcast_updstate_avx2x4_spec.
move: (A999.absorb_bcast_updstate_avx2x4_proof _st _b_st _buf _b_buf _len); rewrite /A999.absorb_bcast_updstate_avx2x4_spec => h.
by conseq a999_absorb_bcast_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999_absorb_updstate_avx2x4_safety _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len :
  Keccak1600_Jazz_ASIZE_safety.absorb_updstate_avx2x4_spec _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.absorb_updstate_avx2x4_spec.
move: (A999.absorb_updstate_avx2x4_proof _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len); rewrite /A999.absorb_updstate_avx2x4_spec => h.
by conseq a999_absorb_updstate_avx2x4_eq h => /> /#.
qed.

lemma a999_squeeze_updstate_avx2x4_safety _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len :
  Keccak1600_Jazz_ASIZE_safety.squeeze_updstate_avx2x4_spec _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.squeeze_updstate_avx2x4_spec.
move: (A999.squeeze_updstate_avx2x4_proof _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _len); rewrite /A999.squeeze_updstate_avx2x4_spec => h.
by conseq a999_squeeze_updstate_avx2x4_eq h => /> /#.
qed.
