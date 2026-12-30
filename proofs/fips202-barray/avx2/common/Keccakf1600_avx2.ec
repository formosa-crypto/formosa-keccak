require import AllCore IntDiv List.

from Jasmin require import JModel_x86.


from CryptoSpecs require import FIPS202_SHA3 FIPS202_Keccakf1600 Keccak1600_arrays.

require import Keccak_bindings.

from Keccak require import Keccak1600_avx2.

from JazzEC require import Keccak1600_Jazz.
from JazzEC require import BArray3 BArray32 BArray40 BArray160 BArray192 BArray200 BArray208 BArray224 BArray800 BArray808 SBArray208_200 SBArray808_800.
require import Keccak1600_barrays.
require import Keccak_barray_bindings.
from Keccak require import Keccakf1600_ref.
from JazzEC require import Array4 Array5 Array7 Array24 Array25.

from Keccak require import Avx2_extra.
require import XArray25.

lemma stavx2_from_st25_iota st rc:
 (stavx2_from_st25 st).[0 <- (stavx2_from_st25 st).[0] `^` VPBROADCAST_4u64 rc]
 = stavx2_from_st25 (st.[0 <- st.[0] `^` rc]).
proof.
apply Array7.ext_eq => i Hi.
rewrite get_setE 1://.
case: (i=0) => [->|E].
 rewrite /stavx2_from_st25 !u256_pack4E !get_of_list 1..2://= /=.
 rewrite /VPBROADCAST_4u64 xorb4u64E /=; congr.
 apply W4u64.Pack.all_eq_eq.
 by rewrite /all_eq /= !nth_mapN2 1..4:// /= -iotaredE /=.
 rewrite /stavx2_from_st25 !get_of_list 1..2:// /= /#.
qed.

lemma stavx2INV_iota st w:
 stavx2INV st =>
 u256_broadcastP w =>
 stavx2INV st.[0 <- st.[0] `^` w].
proof.
move=> Hinv Hb.
rewrite /stavx2INV get_setE 1:// /=.
by apply u256_broadcastP_xor.
qed.

op stavx2_keccak_pround = stF_avx2 keccak_pround_op.

abbrev keccak_round_i i st =
 foldl (fun s i => keccak_round_op rc_spec.[i] s) st (iota_ 0 i).

import BitEncoding BitChunking.

lemma stavx2_bvP (_a: W256.t Array7.t):
 (map
     (fun (temp : bool list) =>
        (of_list W256.zero (map W256.bits2w (chunk 256 temp)))%Array7)
     (chunk 1792 (flatten [flatten (map W256.w2bits (to_list _a))])))
 = [_a].
proof.
rewrite flatten1 chunk_size 1://= /=.
 rewrite (size_flatten_ctt 256).
  by move=> bs /mapP => [[w [_ ->]]].
 by rewrite size_map size_to_list.
rewrite flattenK 1://.
 move=> bs /mapP [l [Hl ->]].
 by rewrite /w2bits size_mkseq.
by rewrite -map_comp /(\o) /= map_id to_listK.
qed.

(** Actual correctness proof *)

lemma keccakf1600_pround_avx2_ll: islossless M.__keccakf1600_pround_avx2 
by islossless.

(*pragma +Circuit:timing.*)

hoare keccak_pround_avx2_h _a:
 M.__keccakf1600_pround_avx2 :
 stavx2 state = _a /\ stavx2INV _a ==> stavx2 res = stavx2_keccak_pround _a.
proof.
proc.
by circuit.
qed.

lemma keccakf1600_avx2_ll': islossless M.__keccakf1600_avx2.
proof.
proc.
wp; while (true) (24-r).
 by move=> z; wp; call keccakf1600_pround_avx2_ll; auto => /> &m H /#.
by wp; call keccakf1600_pround_avx2_ll; auto => /> r H /#.
qed.

hoare keccakf1600_avx2_h' _a:
 M.__keccakf1600_avx2 :
 stavx2 state = _a /\ stavx2INV _a
 ==> stavx2 res = stavx2_from_st25 (keccak_f1600_op (stavx2_to_st25 _a)).
proof.
proc.
wp; while (0 < r <= 24 /\
           round_constants = kECCAK1600_RC /\
           stavx2INV (stavx2 state) /\
           stavx2 state = stavx2_from_st25 (keccak_round_i r (stavx2_to_st25 _a))).
 wp; ecall (keccak_pround_avx2_h (stavx2 state)); auto => |> &m Hr0 _ _ Hst Hr s1 Hs1.
 rewrite kECCAK1600_RC_E 1:/# stavx2_xor256d //= Hs1 Hst.
 split; first smt().
 rewrite -andaE; split.
  rewrite stavx2INV_iota.
   by rewrite /stavx2_keccak_pround stavx2INV_from_st25.
  by rewrite u256_broadcastP_VPBROADCAST.
 move=> Hinv; rewrite iotaSr /= 1:/#. 
 rewrite foldl_rcons /stavx2_keccak_pround /=. 
 pose st:= foldl _ _ _.
 rewrite !stavx2_from_st25K stavx2_from_st25_iota; congr.
 by rewrite/keccak_round_op /keccak_iota_op.
wp; ecall (keccak_pround_avx2_h (stavx2 state)); auto => |> &hr stINV s1 Hs1.
have K0 := kECCAK1600_RC_E 0 _; first done.
move: K0 => /= K0.
rewrite K0 stavx2_xor256d //= Hs1.
move: (stavx2 state{hr}) stINV => sa stINV.
split; first split.
 rewrite stavx2INV_iota /=.
   by rewrite /stavx2_keccak_pround stavx2INV_from_st25.
  by rewrite u256_broadcastP_VPBROADCAST.
 rewrite /= /stavx2_keccak_pround /keccak_round_op /keccak_iota_op iota1 /=.
 by rewrite stavx2_from_st25_iota.
move => r st ????; have ->: r = 24 by smt().
smt().
qed.

phoare keccakf1600_avx2_ph' _a:
 [ M.__keccakf1600_avx2 :
 stavx2 state = _a /\ stavx2INV _a
 ==> stavx2 res = stavx2_from_st25 (keccak_f1600_op (stavx2_to_st25 _a))
 ] = 1%r.
proof. by conseq keccakf1600_avx2_ll' (keccakf1600_avx2_h' _a). qed.

lemma keccakf1600_avx2_ll: islossless M._keccakf1600_avx2.
proof. by proc; call keccakf1600_avx2_ll'. qed.

hoare keccakf1600_avx2_h _a:
 M._keccakf1600_avx2 :
 stavx2 state = stavx2_from_st25 _a ==> stavx2 res = stavx2_from_st25 (keccak_f1600_op _a).
proof.
proc.
ecall (keccakf1600_avx2_h' (stavx2 state)); auto => |> &hr Hst; split.
 by rewrite Hst stavx2INV_from_st25.
by move=> ? r ->; rewrite Hst stavx2_from_st25K.
qed.

(* FINAL CORRECTNESS THEOREM *)
phoare keccakf1600_avx2_ph _a:
 [ M._keccakf1600_avx2 :
 stavx2 state = stavx2_from_st25 _a ==> stavx2 res = stavx2_from_st25 (keccak_f1600_op _a)
 ] = 1%r.
proof. by conseq keccakf1600_avx2_ll (keccakf1600_avx2_h _a). qed.


lemma stavx2_pack_ll: islossless M.__stavx2_pack by islossless.

hoare stavx2_pack_h _st:
 M.__stavx2_pack
 : st25 st=_st ==> stavx2 res = stavx2_from_st25 _st.
proof. by proc; circuit. qed.

phoare stavx2_pack_ph _st:
 [ M.__stavx2_pack
 : st25 st=_st ==> stavx2 res = stavx2_from_st25 _st
 ] = 1%r.
proof. by conseq stavx2_pack_ll (stavx2_pack_h _st). qed.

lemma stavx2_unpack_ll: islossless M.__stavx2_unpack by islossless.

hoare stavx2_unpack_h _st:
 M.__stavx2_unpack
 : stavx2 state=_st ==> st25 res = stavx2_to_st25 _st.
proof. by proc; circuit. qed.

phoare stavx2_unpack_ph _st:
 [ M.__stavx2_unpack
 : stavx2 state=_st ==> st25 res = stavx2_to_st25 _st
 ] = 1%r.
proof. by conseq stavx2_unpack_ll (stavx2_unpack_h _st). qed.

lemma keccakf1600_st25_avx2_ll: islossless M._keccakf1600_st25_avx2.
proof.
proc.
call stavx2_unpack_ll.
call keccakf1600_avx2_ll'.
by call stavx2_pack_ll; auto.
qed.

hoare keccakf1600_st25_avx2_h _a:
 M._keccakf1600_st25_avx2 :
 st25 st25=_a ==> st25 res = keccak_f1600_op _a.
proof.
proc.
ecall (stavx2_unpack_h (stavx2 state)).
ecall (keccakf1600_avx2_h' (stavx2 state)).
ecall (stavx2_pack_h (st25 st25)).
auto => |> &hr s1 -> ; split => [|_ s2 -> s3 ->].
 by rewrite stavx2INV_from_st25.
by rewrite !stavx2_from_st25K.
qed.

phoare keccakf1600_st25_avx2_ph _a:
 [ M._keccakf1600_st25_avx2 :
 st25 st25=_a ==> st25 res = keccak_f1600_op _a
 ] = 1%r.
proof. by conseq keccakf1600_st25_avx2_ll (keccakf1600_st25_avx2_h _a). qed.

