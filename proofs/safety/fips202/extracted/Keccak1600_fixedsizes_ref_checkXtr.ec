require import AllCore IntDiv CoreMap List Distr.
from Jasmin require import JModel_x86 Jcheck JSafety.

(** Sanity check: the module MM of the abstract theory KeccakArrayRefSafety (Keccak1600_safety.ec)
    is the abstraction over the array size of the procedures extracted at
    _ASIZE = 999 (Keccak1600_Jazz_ASIZE_safety), and the safety
    specifications stated there over MM are those of the extraction. This is
    also how a client uses the library at a given size: instantiate the theory,
    prove its own extraction equivalent to MM (sim) and transfer the safety
    lemmas (conseq). *)

from JazzEC require import Keccak1600_Jazz_ASIZE_safety.
from JazzEC require import BArray999.
require import Keccak1600_safety.

clone import KeccakArrayRefSafety as A999
 with op _ASIZE <- 999,
      theory A <- BArray999
      proof _ASIZE_ge0 by done, _ASIZE_u64 by done.

equiv a999___addstate_eq:
 M.__addstate ~ MM.__addstate
 : ={arg} ==> ={res}
by sim.

equiv a999___absorb_eq:
 M.__absorb ~ MM.__absorb
 : ={arg} ==> ={res}
by sim.

equiv a999___dumpstate_eq:
 M.__dumpstate ~ MM.__dumpstate
 : ={arg} ==> ={res}
by sim.

equiv a999___squeeze_eq:
 M.__squeeze ~ MM.__squeeze
 : ={arg} ==> ={res}
by sim.

lemma a999___addstate_safety _st _b_st _aT _buf _b_buf _offset __LEN __TRAILB :
  Keccak1600_Jazz_ASIZE_safety.__addstate_spec _st _b_st _aT _buf _b_buf _offset __LEN __TRAILB.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__addstate_spec.
move: (A999.__addstate_proof _st _b_st _aT _buf _b_buf _offset __LEN __TRAILB); rewrite /A999.__addstate_spec => h.
by conseq a999___addstate_eq h => /> /#.
qed.

lemma a999___absorb_safety _st _b_st _aT _buf _b_buf __TRAILB __RATE8 :
  Keccak1600_Jazz_ASIZE_safety.__absorb_spec _st _b_st _aT _buf _b_buf __TRAILB __RATE8.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__absorb_spec.
move: (A999.__absorb_proof _st _b_st _aT _buf _b_buf __TRAILB __RATE8); rewrite /A999.__absorb_spec => h.
by conseq a999___absorb_eq h => /> /#.
qed.

lemma a999___dumpstate_safety _buf _b_buf _offset __LEN _st _b_st :
  Keccak1600_Jazz_ASIZE_safety.__dumpstate_spec _buf _b_buf _offset __LEN _st _b_st.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__dumpstate_spec.
move: (A999.__dumpstate_proof _buf _b_buf _offset __LEN _st _b_st); rewrite /A999.__dumpstate_spec => h.
by conseq a999___dumpstate_eq h => /> /#.
qed.

lemma a999___squeeze_safety _st _b_st _buf _b_buf __RATE8 :
  Keccak1600_Jazz_ASIZE_safety.__squeeze_spec _st _b_st _buf _b_buf __RATE8.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__squeeze_spec.
move: (A999.__squeeze_proof _st _b_st _buf _b_buf __RATE8); rewrite /A999.__squeeze_spec => h.
by conseq a999___squeeze_eq h => /> /#.
qed.
