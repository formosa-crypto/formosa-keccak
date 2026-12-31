require import AllCore IntDiv CoreMap List Distr.
from Jasmin require import JModel_x86 Jcheck JSafety.

(** Sanity check: the module MM of the abstract theory KeccakArrayAvx2x4Safety (Keccak1600x4_safety.ec)
    is the abstraction over the array size of the procedures extracted at
    _ASIZE = 999 (Keccak1600_Jazz_ASIZE_safety), and the safety
    specifications stated there over MM are those of the extraction. This is
    also how a client uses the library at a given size: instantiate the theory,
    prove its own extraction equivalent to MM (sim) and transfer the safety
    lemmas (conseq). *)

from JazzEC require import Keccak1600_Jazz_ASIZE_safety.
from JazzEC require import BArray999.
require import Keccak1600x4_safety.

clone import KeccakArrayAvx2x4Safety as A999
 with op _ASIZE <- 999,
      theory A <- BArray999
      proof _ASIZE_ge0 by done, _ASIZE_u64 by done.

equiv a999___addstate_bcast_avx2x4_eq:
 M.__addstate_bcast_avx2x4 ~ MM.__addstate_bcast_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999___absorb_bcast_avx2x4_eq:
 M.__absorb_bcast_avx2x4 ~ MM.__absorb_bcast_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999___addstate_avx2x4_eq:
 M.__addstate_avx2x4 ~ MM.__addstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999___absorb_avx2x4_eq:
 M.__absorb_avx2x4 ~ MM.__absorb_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999___dumpstate_avx2x4_eq:
 M.__dumpstate_avx2x4 ~ MM.__dumpstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999___squeeze_avx2x4_eq:
 M.__squeeze_avx2x4 ~ MM.__squeeze_avx2x4
 : ={arg} ==> ={res}
by sim.

lemma a999___addstate_bcast_avx2x4_safety _st _b_st _aT _buf _b_buf _offset __LEN __TRAILB :
  Keccak1600_Jazz_ASIZE_safety.__addstate_bcast_avx2x4_spec _st _b_st _aT _buf _b_buf _offset __LEN __TRAILB.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__addstate_bcast_avx2x4_spec.
move: (A999.__addstate_bcast_avx2x4_proof _st _b_st _aT _buf _b_buf _offset __LEN __TRAILB); rewrite /A999.__addstate_bcast_avx2x4_spec => h.
by conseq a999___addstate_bcast_avx2x4_eq h => /> /#.
qed.

lemma a999___absorb_bcast_avx2x4_safety _st _b_st _aT _buf _b_buf __TRAILB __RATE8 :
  Keccak1600_Jazz_ASIZE_safety.__absorb_bcast_avx2x4_spec _st _b_st _aT _buf _b_buf __TRAILB __RATE8.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__absorb_bcast_avx2x4_spec.
move: (A999.__absorb_bcast_avx2x4_proof _st _b_st _aT _buf _b_buf __TRAILB __RATE8); rewrite /A999.__absorb_bcast_avx2x4_spec => h.
by conseq a999___absorb_bcast_avx2x4_eq h => /> /#.
qed.

lemma a999___addstate_avx2x4_safety _st _b_st _aT _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _offset __LEN __TRAILB :
  Keccak1600_Jazz_ASIZE_safety.__addstate_avx2x4_spec _st _b_st _aT _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _offset __LEN __TRAILB.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__addstate_avx2x4_spec.
move: (A999.__addstate_avx2x4_proof _st _b_st _aT _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _offset __LEN __TRAILB); rewrite /A999.__addstate_avx2x4_spec => h.
by conseq a999___addstate_avx2x4_eq h => /> /#.
qed.

lemma a999___absorb_avx2x4_safety _st _b_st _aT _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 __TRAILB __RATE8 :
  Keccak1600_Jazz_ASIZE_safety.__absorb_avx2x4_spec _st _b_st _aT _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 __TRAILB __RATE8.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__absorb_avx2x4_spec.
move: (A999.__absorb_avx2x4_proof _st _b_st _aT _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 __TRAILB __RATE8); rewrite /A999.__absorb_avx2x4_spec => h.
by conseq a999___absorb_avx2x4_eq h => /> /#.
qed.

lemma a999___dumpstate_avx2x4_safety _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _offset __LEN _st _b_st :
  Keccak1600_Jazz_ASIZE_safety.__dumpstate_avx2x4_spec _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _offset __LEN _st _b_st.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__dumpstate_avx2x4_spec.
move: (A999.__dumpstate_avx2x4_proof _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 _offset __LEN _st _b_st); rewrite /A999.__dumpstate_avx2x4_spec => h.
by conseq a999___dumpstate_avx2x4_eq h => /> /#.
qed.

lemma a999___squeeze_avx2x4_safety _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 __RATE8 :
  Keccak1600_Jazz_ASIZE_safety.__squeeze_avx2x4_spec _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 __RATE8.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__squeeze_avx2x4_spec.
move: (A999.__squeeze_avx2x4_proof _st _b_st _buf0 _b_buf0 _buf1 _b_buf1 _buf2 _b_buf2 _buf3 _b_buf3 __RATE8); rewrite /A999.__squeeze_avx2x4_spec => h.
by conseq a999___squeeze_avx2x4_eq h => /> /#.
qed.
