(******************************************************************************
   Keccakf1600_ref.ec:

   Correctness proof for the Keccak REF implementation
******************************************************************************)
require import List Real Int IntDiv CoreMap.

from Jasmin require import JModel_x86.

from CryptoSpecs require import FIPS202_Keccakf1600 Keccakf1600_Spec.

from JazzEC require import Keccak1600_Jazz.
from JazzEC require import BArray3 BArray32 BArray40 BArray160 BArray192 BArray200 BArray208 BArray224 BArray800 BArray808 SBArray208_200 SBArray808_800.
require import Keccak1600_barrays.
from JazzEC require import Array5 Array24 Array25.

(** lemmata (move?) *)

lemma ROL_64_by0 (w: W64.t): w `|<<<|` 0 = w.
proof. by apply  W64.all_eq_eq; rewrite /all_eq /=. qed.

lemma ROL_64_val w i:
 (ROL_64 w (W8.of_int i)).`3 = w `|<<<|` (i %% 64).
proof.
rewrite /ROL_64 /shift_mask /=.
rewrite modz_dvd 1:/#.
case: (i %% 64 = 0) => [->|//].
by apply W64.all_eq_eq; rewrite /all_eq.
qed.

lemma ROR_ROL_64 (x:W64.t) i:
 0 < i < 64 =>
 x `|>>>|` W64.shift_mask (W8.of_int i)
 = x `|<<<|` W64.shift_mask (W8.of_int (64-i)).
proof.
move=> H.
rewrite wordP => k Hk.
rewrite rorwE rolwE Hk /=; congr. 
by rewrite /shift_mask !of_uintK /#.
qed.

hoare rol_u64_h _x _r:
 M.__rol_u64_ref
 : x = _x /\ i = _r%%64
 ==> res = _x  `|<<<|` _r%%64.
proof.
(* This script is independent of KECCAK_FEATURES *)
proc; simplify.
seq 1: #pre; first by inline*; auto.
if => //.
 case: (i=0).
 by rcondf 1; auto => /> &m _ ->; rewrite ROL_64_by0.
 rcondt 1; auto => /> &m _ E.
 rewrite /RORX_64 ROR_ROL_64 1:/#; congr.
 by rewrite /shift_mask of_uintK /= /#.
case: (i=0).
 by rcondf 1; auto => /> &m _ ->; rewrite ROL_64_by0.
rcondt 1; auto => /> &m _ E.
rewrite /ROL_64 /shift_mask /=.
by rewrite !modz_dvd 1..2:/# E.
qed.

lemma rol_u64_ll: islossless M.__rol_u64_ref
 by islossless.

phoare rol_u64_ph _x _r:
 [ M.__rol_u64_ref
 : x = _x /\ i = _r%%64 ==> res = _x  `|<<<|` _r%%64 ] = 1%r
by conseq rol_u64_ll (rol_u64_h _x _r).

hoare andn_u64_h _a _b:
 M.__andn_u64_ref :
 a = _a /\ b = _b ==> res = invw _a `&` _b.
proof.
(* This script is independent of KECCAK_FEATURES *)
proc; simplify.
seq 1: #pre; first by inline*; auto.
by if => //; auto.
qed.

lemma andn_u64_ll: islossless M.__andn_u64_ref
by islossless.

phoare andn_u64_ph _a _b:
 [ M.__andn_u64_ref :
   a = _a /\ b = _b ==> res = invw _a `&` _b ] = 1%r.
proof. by conseq andn_u64_ll (andn_u64_h _a _b). qed.

(* *)

hoare theta_sum_ref_h _a:
 M.__theta_sum_ref :
  st25 a = _a ==> st5 res = keccak_C _a.
proof.
proc.
do 6! unroll for ^while.
auto => />.
by move=> &hr; rewrite -Array5.ext_eq_all /all_eq /keccak_C /init_5_64 /st5 /st25 /=.
qed.

hoare theta_rol_ref_h _c:
 M.__theta_rol_ref :
  st5 c = _c ==> st5 res = keccak_D _c.
proof.
proc.
unroll for ^while.
wp; ecall (rol_u64_h (BArray40.get64 d 4) 1). 
wp; ecall (rol_u64_h (BArray40.get64 d 3) 1). 
wp; ecall (rol_u64_h (BArray40.get64 d 2) 1). 
wp; ecall (rol_u64_h (BArray40.get64 d 1) 1). 
wp; ecall (rol_u64_h (BArray40.get64 d 0) 1). 
auto => /> &hr.
rewrite -Array5.ext_eq_all /all_eq /keccak_D /init_5_64 /st5 /=.
smt(W64.xorwC).
qed.

hoare keccak_rho_offsets_h _i:
  M.keccakf1600_rho_offsets:
  0 <= i < 25 /\ i = _i ==> res = to_uint rhotates.[_i].
proof.
proc.
while (0 <= t <= 24 /\ i=_i /\ 0 <= x < 5 /\ 0 <= y < 5 /\
       (x,y,r) = foldl (fun (a:_*_*_) t =>
                           ( a.`2
                           , (2*a.`1+3*a.`2)%%5
                           , if i=idx(a.`1,a.`2) then (t+1)*(t+2) %/ 2 %% 64 else a.`3)) 
                       (1,0,0) (iota_ 0 t)).
 auto => &m [[Ht [Hi [Hx [Hy IH]]]] Hc]; split.
  move=> P /=; split; first smt().
  by rewrite iotaSr 1:/# foldl_rcons /= -IH /= /#. 
 move=> P /=; split; first smt().
 by rewrite iotaSr 1:/# foldl_rcons /= -IH /= /#. 
auto => /> Hi0 Hi1; split.
 by rewrite -iotaredE /=.
move=> r t x y ???; have ->: t=24 by smt().
move => _ _ _ _.
have: _i \in iota_ 0 25 by smt(mem_iota).
move: {Hi0 Hi1} _i; apply/List.allP.
by rewrite -iotaredE /rhotates /= /#.
qed.

lemma rhotates_idx_mod64 _i:
 0 <= _i < 25 =>
 to_uint rhotates.[_i] %% 64 = to_uint rhotates.[_i].
proof.
move=> Hi; have: _i \in iota_ 0 25.
 by rewrite mem_iota; smt(idx_bnd).
by move: {Hi} _i ; rewrite -allP -iotaredE /= initiE /=.
qed.

hoare rhotates_spec_h _x _y:
  M.keccakf1600_rhotates :
  x = _x /\ y = _y /\ 0<=_x<5 /\ 0<=_y<5 ==> res = to_uint rhotates.[idx(_x,_y)].
proof.
proc.
call (keccak_rho_offsets_h (idx(_x,_y))).
by inline*; auto => /> * /#.
qed.

hoare rol_sum_ref_h _a _y:
 M.__rol_sum_ref :
  st25 a = _a /\ st5 d = keccak_D (keccak_C _a) /\ y = _y /\ 0 <= y < 5
  ==> forall x, 0 <= x < 5 => (st5 res).[x] = (keccak_pi_op (keccak_rho_op (keccak_theta_op _a))).[idx(x,_y)].
proof.
proc; simplify.
while (#pre /\ 0 <= x <= 5 /\
       forall i, 0 <= i < x =>
        BArray40.get64 b i =
        rol_64 (_a.[idx (i + 3 * _y, i)] 
                `^` (keccak_D (keccak_C _a)).[(i+3*_y)%%5])
        (rhotates.[idx (i + 3 * _y, i)])).
 wp; ecall (rol_u64_h (BArray40.get64 b x) r).
 wp; ecall (rhotates_spec_h x_ y_).
 auto => /> &m Hd Hy1 Hy2 Hx1 _ IH Hx2; split; first smt().
 move=> Hz1 Hz2; split.
  by rewrite rhotates_idx_mod64 /#.
 move => _; split; first by smt().
 move => i Hi1 Hi2.
 case: (i = x{m}) => E.
  rewrite E BArray40.get_set64E 1,2:/# ifT 1:/#.
  rewrite BArray40.get_set64E 1,2:/# ifT 1:/#.
  rewrite BArray40.get_set64E 1,2:/# ifT 1:/#.
  rewrite -Hd st5E 1:/# st25E 1:/# rhotates_idx_mod64 1:/# modz_mod.
  by do 3! congr; smt().
 rewrite BArray40.get_set64E 1,2:/# ifF 1:/#.
 rewrite BArray40.get_set64E 1,2:/# ifF 1:/#.
 by rewrite BArray40.get_set64E 1,2:/# ifF 1:/# IH 1:/#.
auto => /> &hr Hd Hy1 Hy2; split; first by smt().
move => A k ???; have ->:k=5 by smt().
move => IH x Hx1 Hx2.
rewrite st5E 1:/# IH 1:/#.
move: (st25 a{hr}) => sa.
pose R:= rhotates.[_] (*obs: lock reduction *).
rewrite /= Array25.initiE 1:/#; beta. 
rewrite -/(idx_op (x,_y)) -/(invidx_op _) idxK' /=.
rewrite Array25.initiE 1:/# //= !modz_mod.
rewrite Array25.initiE 1:/# //=; congr; congr; smt(). 
qed.

hoare set_row_ref_h _a _e _b _y:
 M.__set_row_ref :
  st25 e = _e /\ st5 b = _b /\ y = _y /\ 0 <= y < 5
  /\ (forall x, 0 <= x < 5 =>
      _b.[x] = (keccak_pi_op (keccak_rho_op (keccak_theta_op _a))).[idx(x,_y)])
  /\ (forall k, 0 <= k < 5*_y => _e.[k] = (keccak_pround_op _a).[k])
  ==> forall k, 0 <= k < 5*_y + 5 => (st25 res).[k] = (keccak_pround_op _a).[k].
proof.
proc; simplify.
while (#[/2:6]pre /\ 0 <= x <= 5 /\ 
       forall k, 0 <= k < x+5*_y => (st25 e).[k] = (keccak_pround_op _a).[k]).
 wp; ecall (andn_u64_h (BArray40.get64 b x1) (BArray40.get64 b x2)).
 auto => /> &m Hy1 Hy2 Hb Hx1 _ IH Hx2; split; first smt().
 move=> k Hk1 Hk2.
 rewrite st25_set64 1:/# Array25.get_setE 1:/#.
 case: (k = x{m}+_y*5) => E.
  by rewrite -!st5E 1..3:/# !Hb 1..3:/# eq_sym initiE 1:/# /= E /= xorwC /#.
 by rewrite -IH /#.
by auto => /> &hr Hy1 Hy2 _ H e k ???; have ->: k=5; smt().
qed.

hoare pround_ref_h _a:
 M._pround_ref :
  st25 a = _a ==> st25 res = keccak_pround_op _a.
proof.
proc; simplify.
while (0 <= y <= 5 /\ #pre /\
       st5 d = keccak_D (keccak_C _a) /\
       forall k, 0 <= k < 5*y =>
        (st25 e).[k] = (keccak_pround_op _a).[k]).
 wp; ecall (set_row_ref_h (st25 a) (st25 e) (st5 b) y).
 simplify; ecall (rol_sum_ref_h (st25 a) y); simplify.
 auto => /> &m Hy1 _ Hd IH Hy2 b Hb e He; split; smt().
wp; ecall (theta_rol_ref_h (st5 c)).
ecall (theta_sum_ref_h (st25 a)).
auto => /> &m c Hc d Hd; split; first smt().
move=> e y ???; have ->: y=5 by smt().
by move=> /= H; apply Array25.ext_eq => k Hk; apply H.
qed.

lemma pround_ref_ll: islossless M._pround_ref.
proof.
proc; inline*.
do 43! unroll for ^while.
by islossless.
qed.

require import List.
import BitEncoding.BitChunking.

(* the extracted round-constant table is the spec's *)
lemma kECCAK1600_RC_E i:
 0 <= i < 24 => BArray192.get64 kECCAK1600_RC i = rc_spec.[i].
proof.
move=> Hi; rewrite BArray192.get64_of_list64 1:/BArray192.size //.
rewrite /rc_spec Array24.get_of_list 1://.
have: i \in iota_ 0 24 by smt(mem_iota).
move: {Hi} i; apply/List.allP.
by rewrite -iotaredE /=.
qed.

abbrev keccak_double_round A i =
 keccak_round_op rc_spec.[2*i+1] (keccak_round_op rc_spec.[2*i] A).

hoare __keccakf1600_ref_h _a:
 M.__keccakf1600_ref :
  st25 a = _a ==> st25 res = keccak_f1600_op _a.
proof.
proc.
while (2 <= c <= 24 /\ 2 %| c /\
       keccak_f1600_op _a = foldl keccak_double_round (st25 a) (range (c %/ 2) 12)).
 wp; ecall (pround_ref_h (st25 e)).
 wp; ecall (pround_ref_h (st25 a)).
 auto => /> &m Hc1 _ Hc_2 IH.
 move=> Hc2 r1 E1 r2; rewrite /swap_ /= => E2.
 have K: forall i, 0 <= i < 24 => BArray192.get64 kECCAK1600_RC i = rc_spec.[i] by exact kECCAK1600_RC_E.
 move: K => /= K.
 move: E2; rewrite st25_xor0 E1 K 1:/# => E2.
 rewrite st25_xor0 E2 K 1:/#.
 split; first smt().
 split; first smt().
 move: IH; rewrite (range_cat (c{m} %/ 2 + 1)) 1..2:/#.
 by rewrite rangeS foldl_cat /= => -> /#.
wp; ecall (pround_ref_h (st25 e)).
wp; ecall (pround_ref_h (st25 a)).
auto => /> &hr r1 E1 r2; rewrite /swap_ /= => E2.
have K0 := kECCAK1600_RC_E 0 _; first done.
have K1 := kECCAK1600_RC_E 1 _; first done.
move: K0 K1 => /= K0 K1.
move: E2; rewrite st25_xor0 E1 K0 => E2.
rewrite st25_xor0 E2 K1; move: (st25 a{hr}) => sa; split.
 (* fold the two explicit rounds, so that both sides unfold to the same nest *)
 rewrite -/(keccak_iota_op rc_spec.[0] (keccak_pround_op sa)) -/(keccak_round_op rc_spec.[0] sa).
 rewrite -/(keccak_iota_op rc_spec.[1] (keccak_pround_op (keccak_round_op rc_spec.[0] sa))).
 rewrite -/(keccak_round_op rc_spec.[1] (keccak_round_op rc_spec.[0] sa)).
 by rewrite /keccak_f1600_op /range -iotaredE /=.
move => a c /= ????.
have ->/=: c = 24 by smt().
by rewrite range_geq //= => ->.
qed.

lemma __keccakf1600_ref_ll: islossless M.__keccakf1600_ref.
proof.
proc.
have Hll:= pround_ref_ll.
wp; while (0 <= c <= 24) (23 - c).
 move=> z.
 wp; call pround_ref_ll.
 wp; call pround_ref_ll.
 by auto => /> &m ?_ ? /#.
wp; call pround_ref_ll.
wp; call pround_ref_ll.
by auto => /> c ??? /#.
qed.

phoare __keccakf1600_ref_ph _a:
 [ M.__keccakf1600_ref
 : st25 a = _a
 ==> st25 res = keccak_f1600_op _a
 ] = 1%r.
proof. by conseq __keccakf1600_ref_ll (__keccakf1600_ref_h _a). qed.

lemma keccakf1600_ref_ll: islossless M._keccakf1600_ref.
proof.
proc; inline _keccakf1600_ref.
by call __keccakf1600_ref_ll.
qed.

hoare keccakf1600_ref_h _a:
 M._keccakf1600_ref :
  st25 a = _a ==> st25 res = keccak_f1600_op _a.
proof.
proc; inline _keccakf1600_ref.
by call (__keccakf1600_ref_h _a).
qed.
