require import AllCore IntDiv CoreMap List Distr.
from Jasmin require import JModel_x86 Jcheck JSafety.

(** Sanity check: the module MM of the abstract theory ReadWriteArraySafety (Keccak1600_common_safety.ec)
    is the abstraction over the array size of the procedures extracted at
    _ASIZE = 999 (Keccak1600_Jazz_ASIZE_safety), and the safety
    specifications stated there over MM are those of the extraction. This is
    also how a client uses the library at a given size: instantiate the theory,
    prove its own extraction equivalent to MM (sim) and transfer the safety
    lemmas (conseq). *)

from JazzEC require import Keccak1600_Jazz_ASIZE_safety.
from JazzEC require import BArray999.
require import Keccak1600_common_safety.

clone import ReadWriteArraySafety as A999
 with op _ASIZE <- 999,
      theory A <- BArray999
      proof _ASIZE_ge0 by done, _ASIZE_u64 by done.

equiv a999___a_ilen_read_upto8_at_eq:
 M.__a_ilen_read_upto8_at ~ MM.__a_ilen_read_upto8_at
 : ={arg} ==> ={res}
by sim.

equiv a999___a_ilen_read_upto16_at_eq:
 M.__a_ilen_read_upto16_at ~ MM.__a_ilen_read_upto16_at
 : ={arg} ==> ={res}
by sim.

equiv a999___a_ilen_read_upto32_at_eq:
 M.__a_ilen_read_upto32_at ~ MM.__a_ilen_read_upto32_at
 : ={arg} ==> ={res}
by sim.

equiv a999___a_ilen_read_bcast_upto8_at_eq:
 M.__a_ilen_read_bcast_upto8_at ~ MM.__a_ilen_read_bcast_upto8_at
 : ={arg} ==> ={res}
by sim.

equiv a999___a_ilen_write_upto8_eq:
 M.__a_ilen_write_upto8 ~ MM.__a_ilen_write_upto8
 : ={arg} ==> ={res}
by sim.

equiv a999___a_ilen_write_upto16_eq:
 M.__a_ilen_write_upto16 ~ MM.__a_ilen_write_upto16
 : ={arg} ==> ={res}
by sim.

equiv a999___a_ilen_write_upto32_eq:
 M.__a_ilen_write_upto32 ~ MM.__a_ilen_write_upto32
 : ={arg} ==> ={res}
by sim.

equiv a999___a_rlen_read_upto8_eq:
 M.__a_rlen_read_upto8 ~ MM.__a_rlen_read_upto8
 : ={arg} ==> ={res}
by sim.

equiv a999___a_rlen_write_upto8_eq:
 M.__a_rlen_write_upto8 ~ MM.__a_rlen_write_upto8
 : ={arg} ==> ={res}
by sim.

lemma a999___a_ilen_read_upto8_at_safety _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_upto8_at_spec _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_upto8_at_spec.
move: (A999.__a_ilen_read_upto8_at_proof _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT); rewrite /A999.__a_ilen_read_upto8_at_spec => h.
by conseq a999___a_ilen_read_upto8_at_eq h => /> /#.
qed.

lemma a999___a_ilen_read_upto16_at_safety _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_upto16_at_spec _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_upto16_at_spec.
move: (A999.__a_ilen_read_upto16_at_proof _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT); rewrite /A999.__a_ilen_read_upto16_at_spec => h.
by conseq a999___a_ilen_read_upto16_at_eq h => /> /#.
qed.

lemma a999___a_ilen_read_upto32_at_safety _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_upto32_at_spec _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_upto32_at_spec.
move: (A999.__a_ilen_read_upto32_at_proof _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT); rewrite /A999.__a_ilen_read_upto32_at_spec => h.
by conseq a999___a_ilen_read_upto32_at_eq h => /> /#.
qed.

lemma a999___a_ilen_read_bcast_upto8_at_safety _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_bcast_upto8_at_spec _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_read_bcast_upto8_at_spec.
move: (A999.__a_ilen_read_bcast_upto8_at_proof _buf _b_buf _offset _dELTA _lEN _tRAIL _cUR _aT); rewrite /A999.__a_ilen_read_bcast_upto8_at_spec => h.
by conseq a999___a_ilen_read_bcast_upto8_at_eq h => /> /#.
qed.

lemma a999___a_ilen_write_upto8_safety _buf _b_buf _offset _dELTA _lEN _w :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_write_upto8_spec _buf _b_buf _offset _dELTA _lEN _w.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_write_upto8_spec.
move: (A999.__a_ilen_write_upto8_proof _buf _b_buf _offset _dELTA _lEN _w); rewrite /A999.__a_ilen_write_upto8_spec => h.
by conseq a999___a_ilen_write_upto8_eq h => /> /#.
qed.

lemma a999___a_ilen_write_upto16_safety _buf _b_buf _offset _dELTA _lEN _w :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_write_upto16_spec _buf _b_buf _offset _dELTA _lEN _w.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_write_upto16_spec.
move: (A999.__a_ilen_write_upto16_proof _buf _b_buf _offset _dELTA _lEN _w); rewrite /A999.__a_ilen_write_upto16_spec => h.
by conseq a999___a_ilen_write_upto16_eq h => /> /#.
qed.

lemma a999___a_ilen_write_upto32_safety _buf _b_buf _offset _dELTA _lEN _w :
  Keccak1600_Jazz_ASIZE_safety.__a_ilen_write_upto32_spec _buf _b_buf _offset _dELTA _lEN _w.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_ilen_write_upto32_spec.
move: (A999.__a_ilen_write_upto32_proof _buf _b_buf _offset _dELTA _lEN _w); rewrite /A999.__a_ilen_write_upto32_spec => h.
by conseq a999___a_ilen_write_upto32_eq h => /> /#.
qed.

lemma a999___a_rlen_read_upto8_safety _a _b_a _off _len :
  Keccak1600_Jazz_ASIZE_safety.__a_rlen_read_upto8_spec _a _b_a _off _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_rlen_read_upto8_spec.
move: (A999.__a_rlen_read_upto8_proof _a _b_a _off _len); rewrite /A999.__a_rlen_read_upto8_spec => h.
by conseq a999___a_rlen_read_upto8_eq h => /> /#.
qed.

lemma a999___a_rlen_write_upto8_safety _buf _b_buf _off _data _len :
  Keccak1600_Jazz_ASIZE_safety.__a_rlen_write_upto8_spec _buf _b_buf _off _data _len.
proof.
rewrite /Keccak1600_Jazz_ASIZE_safety.__a_rlen_write_upto8_spec.
move: (A999.__a_rlen_write_upto8_proof _buf _b_buf _off _data _len); rewrite /A999.__a_rlen_write_upto8_spec => h.
by conseq a999___a_rlen_write_upto8_eq h => /> /#.
qed.
