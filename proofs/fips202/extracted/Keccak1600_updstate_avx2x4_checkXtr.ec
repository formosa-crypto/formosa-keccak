require import AllCore IntDiv List.

from Jasmin require import JModel_x86.

(** This script performs a sanity check to verify if the modules
 used for correctness proofs are in sync. with the Jasmin source code *)

from JazzEC require import Keccak1600_Jazz_ASIZE.
from JazzEC require Keccak1600_Jazz.
from JazzEC require import Array999 WArray999.

from Keccak require import Keccak1600_updstate_avx2x4.

clone import KeccakUpdstateAvx2x4 as A999updstateavx2x4
 with op _ASIZE <- 999,
      theory A <- Array999,
      theory WA <- WArray999
      proof _ASIZE_ge0 by done, _ASIZE_u64 by done.

(* The ASIZE extraction instantiates KECCAK_PERMUTATION with a different
   scalar component (3+512, from toEC_keccak1600_avx2.jazz) than the memory
   extraction (2+512, the default): the x4 dispatcher masks the scalar byte
   out, so both dispatch identically, but [sim] cannot see through the
   distinct literals.  The lemma below bridges the two dispatchers, and is
   passed as a hint to [sim] in the equivalences that use the permutation. *)
equiv a999_keccakf1600_avx2x4_eq:
 M._keccakf1600_avx2x4 ~ Keccak1600_Jazz.M._keccakf1600_avx2x4
 : ={arg} ==> ={res}.
proof.
proc.
seq 1 1: (={a} /\ ={kECCAK_F}).
 by inline*; auto => />; congr; circuit.
if => //; first by sim.
if => //; first by sim.
by sim.
qed.

(* MM calls the (size-independent) decoder of the memory model *)
equiv a999_ststatus_data_avx2x4_eq:
 M._ststatus_data_avx2x4 ~ Keccak1600_Jazz.M._ststatus_data_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_add_updstate_avx2x4_eq:
 M._add_updstate_avx2x4 ~ MM._add_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_add_bcast_updstate_avx2x4_eq:
 M._add_bcast_updstate_avx2x4 ~ MM._add_bcast_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_absorb_updstate_avx2x4_eq:
 M._absorb_updstate_avx2x4 ~ MM._absorb_updstate_avx2x4
 : ={arg} ==> ={res}.
proof.
proc.
sim (M._keccakf1600_avx2x4 ~ Keccak1600_Jazz.M._keccakf1600_avx2x4 : true).
by conseq a999_keccakf1600_avx2x4_eq.
qed.

equiv a999_absorb_bcast_updstate_avx2x4_eq:
 M._absorb_bcast_updstate_avx2x4 ~ MM._absorb_bcast_updstate_avx2x4
 : ={arg} ==> ={res}.
proof.
proc.
sim (M._keccakf1600_avx2x4 ~ Keccak1600_Jazz.M._keccakf1600_avx2x4 : true).
by conseq a999_keccakf1600_avx2x4_eq.
qed.

equiv a999_dump_updstate_avx2x4_eq:
 M._dump_updstate_avx2x4 ~ MM._dump_updstate_avx2x4
 : ={arg} ==> ={res}
by sim.

equiv a999_squeeze_updstate_avx2x4_eq:
 M._squeeze_updstate_avx2x4 ~ MM._squeeze_updstate_avx2x4
 : ={arg} ==> ={res}.
proof.
proc.
sim (M._keccakf1600_avx2x4 ~ Keccak1600_Jazz.M._keccakf1600_avx2x4 : true).
by conseq a999_keccakf1600_avx2x4_eq.
qed.

equiv a999_absorb_updstate_avx2x4_export_eq:
 M.absorb_updstate_avx2x4 ~ MM.absorb_updstate_avx2x4
 : ={arg} ==> ={res}.
proof. proc; call a999_absorb_updstate_avx2x4_eq; auto. qed.

equiv a999_absorb_bcast_updstate_avx2x4_export_eq:
 M.absorb_bcast_updstate_avx2x4 ~ MM.absorb_bcast_updstate_avx2x4
 : ={arg} ==> ={res}.
proof. proc; call a999_absorb_bcast_updstate_avx2x4_eq; auto. qed.

equiv a999_squeeze_updstate_avx2x4_export_eq:
 M.squeeze_updstate_avx2x4 ~ MM.squeeze_updstate_avx2x4
 : ={arg} ==> ={res}.
proof. proc; call a999_squeeze_updstate_avx2x4_eq; auto. qed.
