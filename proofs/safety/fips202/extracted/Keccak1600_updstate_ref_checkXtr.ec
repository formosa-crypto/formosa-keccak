require import AllCore IntDiv CoreMap List Distr.
from Jasmin require import JModel_x86 Jcheck JSafety.

(** Sanity check: the module MM of the abstract theory KeccakUpdstateRefSafety (Keccak1600_safety.ec)
    is the abstraction over the array size of the procedures extracted at
    _ASIZE = 999 (Keccak1600_Jazz_ASIZE_safety), and the safety
    specifications stated there over MM are those of the extraction. This is
    also how a client uses the library at a given size: instantiate the theory,
    prove its own extraction equivalent to MM (sim) and transfer the safety
    lemmas (conseq). *)

from JazzEC require import Keccak1600_Jazz_ASIZE_safety.
from JazzEC require import BArray999.
require import Keccak1600_safety.

clone import KeccakUpdstateRefSafety as A999
 with op _ASIZE <- 999,
      theory A <- BArray999
      proof _ASIZE_ge0 by done, _ASIZE_u64 by done.

equiv a999__add_updstate_eq:
 M._add_updstate ~ MM._add_updstate
 : ={arg} ==> ={res}
by sim.

equiv a999__absorb_updstate_eq:
 M._absorb_updstate ~ MM._absorb_updstate
 : ={arg} ==> ={res}
by sim.

equiv a999__dump_updstate_eq:
 M._dump_updstate ~ MM._dump_updstate
 : ={arg} ==> ={res}
by sim.

equiv a999__squeeze_updstate_eq:
 M._squeeze_updstate ~ MM._squeeze_updstate
 : ={arg} ==> ={res}
by sim.

equiv a999__squeeze_state_eq:
 M._squeeze_state ~ MM._squeeze_state
 : ={arg} ==> ={res}
by sim.

equiv a999_absorb_updstate_eq:
 M.absorb_updstate ~ MM.absorb_updstate
 : ={arg} ==> ={res}
by sim.

equiv a999_squeeze_updstate_eq:
 M.squeeze_updstate ~ MM.squeeze_updstate
 : ={arg} ==> ={res}
by sim.

lemma a999__add_updstate_safety _st _b_st _at _buf _b_buf _off _upto :
  Keccak1600_Jazz_ASIZE_safety._add_updstate_spec _st _b_st _at _buf _b_buf _off _upto.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._add_updstate_spec.
move: (A999._add_updstate_proof _st _b_st _at _buf _b_buf _off _upto); rewrite /A999._add_updstate_spec => h.
by conseq a999__add_updstate_eq h => /> /#.
qed.

lemma a999__absorb_updstate_safety _st _b_st _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety._absorb_updstate_spec _st _b_st _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._absorb_updstate_spec.
move: (A999._absorb_updstate_proof _st _b_st _buf _b_buf _len); rewrite /A999._absorb_updstate_spec => h.
by conseq a999__absorb_updstate_eq h => /> /#.
qed.

lemma a999__dump_updstate_safety _buf _b_buf _off _st _b_st _at _upto :
  Keccak1600_Jazz_ASIZE_safety._dump_updstate_spec _buf _b_buf _off _st _b_st _at _upto.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._dump_updstate_spec.
move: (A999._dump_updstate_proof _buf _b_buf _off _st _b_st _at _upto); rewrite /A999._dump_updstate_spec => h.
by conseq a999__dump_updstate_eq h => /> /#.
qed.

lemma a999__squeeze_updstate_safety _st _b_st _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety._squeeze_updstate_spec _st _b_st _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._squeeze_updstate_spec.
move: (A999._squeeze_updstate_proof _st _b_st _buf _b_buf _len); rewrite /A999._squeeze_updstate_spec => h.
by conseq a999__squeeze_updstate_eq h => /> /#.
qed.

lemma a999__squeeze_state_safety _st _b_st _r8 _at _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety._squeeze_state_spec _st _b_st _r8 _at _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety._squeeze_state_spec.
move: (A999._squeeze_state_proof _st _b_st _r8 _at _buf _b_buf _len); rewrite /A999._squeeze_state_spec => h.
by conseq a999__squeeze_state_eq h => /> /#.
qed.

lemma a999_absorb_updstate_safety _st _b_st _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety.absorb_updstate_spec _st _b_st _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.absorb_updstate_spec.
move: (A999.absorb_updstate_proof _st _b_st _buf _b_buf _len); rewrite /A999.absorb_updstate_spec => h.
by conseq a999_absorb_updstate_eq h => /> /#.
qed.

lemma a999_squeeze_updstate_safety _st _b_st _buf _b_buf _len :
  Keccak1600_Jazz_ASIZE_safety.squeeze_updstate_spec _st _b_st _buf _b_buf _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.squeeze_updstate_spec.
move: (A999.squeeze_updstate_proof _st _b_st _buf _b_buf _len); rewrite /A999.squeeze_updstate_spec => h.
by conseq a999_squeeze_updstate_eq h => /> /#.
qed.
