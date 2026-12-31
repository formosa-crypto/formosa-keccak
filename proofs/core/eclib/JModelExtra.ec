(* -------------------------------------------------------------------- *)
(* Lane-wise facts on the AVX2 instructions of JModel_x86.              *)
(* -------------------------------------------------------------------- *)
require import AllCore List IntDiv.
from Jasmin require import JModel_x86.
require import JWordExtra CircuitBindings.

(* -------------------------------------------------------------------- *)
(* Packing with signed saturation (VPACKSS), then VPERMQ                *)
(* -------------------------------------------------------------------- *)

(* the signed saturation of VPACKSS *)
op sat16 (x : W32.t) : W16.t =
  if x \slt W32.of_int W16.min_sint then W16.of_int W16.min_sint
  else if W32.of_int W16.max_sint \sle x then W16.of_int W16.max_sint
  else x \bits16 0.

lemma sat16E (x : W32.t) : -32768 <= W32.to_sint x <= 32767 =>
  W16.to_sint (sat16 x) = W32.to_sint x.
proof.
move=> hx; rewrite /sat16 /(\slt) /(\sle) !W32.of_sintK /= /smod /=.
rewrite ifF 1:/#.
case: (32767 <= to_sint x) => h; 1: by rewrite W16.of_sintK /smod /= /#.
rewrite W2u16.bits16_div // /= W16.of_sintK /smod /=.
move: hx h; rewrite W32.to_sintE /smod /=.
by have := W32.to_uint_cmp x; smt().
qed.

lemma packss_bits16 (a : W128.t) (j : int) : 0 <= j < 4 =>
  packss_4u32 a \bits16 j = sat16 (a \bits32 j).
proof.
move=> hj; rewrite /packss_4u32.
have : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 by smt().
by move=> [|[|[|]]] -> /=; rewrite /sat16 -bits16_32 /=.
qed.

lemma packss8_bits16 (w1 w2 : W256.t) (k : int) : 0 <= k < 16 =>
  VPACKSS_8u32 w1 w2 \bits16 k =
  sat16 ((if k %% 8 < 4 then w1 else w2) \bits32 (4 * (k %/ 8) + k %% 4)).
proof.
move=> hk; rewrite bits16_128 // /VPACKSS_8u32 W2u128.map2bE 1:/# /VPACKSS_4u32.
rewrite bits16_W2u64 (_ : 0 <= k %% 8 < 8) 1:/# /=.
case: (k %% 8 < 4) => h.
+ rewrite (_ : k %% 8 %/ 4 = 0) 1:/# /= packss_bits16 1:/# bits32_128 1:/#.
  by congr; congr; smt().
rewrite (_ : k %% 8 %/ 4 = 1) 1:/# /= packss_bits16 1:/# bits32_128 1:/#.
by congr; congr; smt().
qed.

lemma VPERMQ_216E (w : W256.t) :
  VPERMQ w (W8.of_int 216) = W4u64.pack4 [w \bits64 0; w \bits64 2; w \bits64 1; w \bits64 3].
proof.
by rewrite /VPERMQ /=.
qed.

(* the lanes of the packed polynomial: VPACKSS then VPERMQ 0xD8 *)
lemma packss_permq_bits16 (w1 w2 : W256.t) (k : int) : 0 <= k < 16 =>
  VPERMQ (VPACKSS_8u32 w1 w2) (W8.of_int 216) \bits16 k =
  sat16 (if k < 8 then w1 \bits32 k else w2 \bits32 (k - 8)).
proof.
move=> hk; rewrite VPERMQ_216E.
have : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/
       k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 by smt().
by move=> [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|]]]]]]]]]]]]]]] -> /=; rewrite packss8_bits16.
qed.

(* -------------------------------------------------------------------- *)
(* Extraction and sign extension of a half                              *)
(* -------------------------------------------------------------------- *)

lemma truncateu128_bits128 (w : W256.t) : truncateu128 w = w \bits128 0.
proof. by rewrite /truncateu128 W2u128.bits128_div. qed.

lemma VEXTRACTI128_1 (w : W256.t) : VEXTRACTI128 w (W8.of_int 1) = w \bits128 1.
proof. by rewrite /VEXTRACTI128 /b2i W8.of_intwE. qed.

lemma truncateu64_bits64 (w : W128.t) : truncateu64 w = w \bits64 0.
proof. by rewrite /truncateu64 W2u64.bits64_div. qed.

lemma VPEXTR_64_0 (w : W128.t) : VPEXTR_64 w (W8.of_int 0) = w \bits64 0.
proof. by rewrite /VPEXTR_64. qed.

lemma VPEXTR_64_1 (w : W128.t) : VPEXTR_64 w (W8.of_int 1) = w \bits64 1.
proof. by rewrite /VPEXTR_64. qed.

lemma VPMOVSX_8u16_8u32_bits32 (h : W128.t) (k : int) : 0 <= k < 8 =>
  VPMOVSX_8u16_8u32 h \bits32 k = W32.of_int (W16.to_sint (h \bits16 k)).
proof.
move=> hk; rewrite /VPMOVSX_8u16_8u32 W8u32.get_pack8 1:size_map 1:W8u16.size_to_list //.
rewrite (nth_map W16.zero) 1:W8u16.size_to_list 1:/# /MOVSX_u32s16.
by rewrite W8u16.nth_to_list.
qed.

(* the sign extensions of the two halves of a register of 16-bit lanes *)
lemma VPMOVSX_8u16_8u32_halves (w : W256.t) (k : int) : 0 <= k < 16 =>
  (if k < 8 then VPMOVSX_8u16_8u32 (truncateu128 w) \bits32 k
   else VPMOVSX_8u16_8u32 (VEXTRACTI128 w (W8.of_int 1)) \bits32 (k - 8)) =
  W32.of_int (W16.to_sint (w \bits16 k)).
proof.
move=> hk; rewrite (bits16_128 w k) // truncateu128_bits128 VEXTRACTI128_1.
case: (k < 8) => h.
+ by rewrite VPMOVSX_8u16_8u32_bits32 1:/# (_ : k %/ 8 = 0) 1:/# (_ : k %% 8 = k) 1:/#.
by rewrite VPMOVSX_8u16_8u32_bits32 1:/# (_ : k %/ 8 = 1) 1:/# (_ : k %% 8 = k - 8) 1:/#.
qed.

(* -------------------------------------------------------------------- *)
(* Additions and subtractions, lane by lane                             *)
(* -------------------------------------------------------------------- *)

lemma VPADD_16u16_bits16 (a b : W256.t) (k : int) : 0 <= k < 16 =>
  VPADD_16u16 a b \bits16 k = (a \bits16 k) + (b \bits16 k).
proof. by move=> hk; rewrite /VPADD_16u16 W16u16.map2bE. qed.

lemma VPSUB_16u16_bits16 (a b : W256.t) (k : int) : 0 <= k < 16 =>
  VPSUB_16u16 a b \bits16 k = (a \bits16 k) - (b \bits16 k).
proof. by move=> hk; rewrite /VPSUB_16u16 W16u16.map2bE. qed.

lemma VPADD_8u32_bits32 (a b : W256.t) (k : int) : 0 <= k < 8 =>
  VPADD_8u32 a b \bits32 k = (a \bits32 k) + (b \bits32 k).
proof. by move=> hk; rewrite /VPADD_8u32 W8u32.map2bE. qed.

lemma VPSUB_8u32_bits32 (a b : W256.t) (k : int) : 0 <= k < 8 =>
  VPSUB_8u32 a b \bits32 k = (a \bits32 k) - (b \bits32 k).
proof. by move=> hk; rewrite /VPSUB_8u32 W8u32.map2bE. qed.

lemma VPADD_4u64E (u w : W256.t) :
    VPADD_4u64 u w
  = W4u64.pack4 [
      (u \bits64 0) + (w \bits64 0); (u \bits64 1) + (w \bits64 1);
      (u \bits64 2) + (w \bits64 2); (u \bits64 3) + (w \bits64 3)
    ].
proof. by cbv delta. qed.

(* -------------------------------------------------------------------- *)
(* Comparisons and their masks (MOVEMASK)                               *)
(* -------------------------------------------------------------------- *)

lemma VPCMPGT_8u32_msb (x y : W256.t) (i : int) : 0 <= i < 8 =>
  msb (VPCMPGT_8u32 x y \bits32 i) = (W32.to_sint (y \bits32 i) < W32.to_sint (x \bits32 i)).
proof.
move=> hi; rewrite /VPCMPGT_8u32 W8u32.map2bE // /wcmp /=.
by case: (to_sint (y \bits32 i) < to_sint (x \bits32 i)) => _; rewrite /msb /= ?W32.of_uintK.
qed.

lemma VPCMPEQ_8u32_bits32E (x y : W256.t) (i : int) : 0 <= i < 8 =>
  VPCMPEQ_8u32 x y \bits32 i = if x \bits32 i = y \bits32 i then W32.onew else W32.zero.
proof.
move=> hi; rewrite /VPCMPEQ_8u32 W8u32.map2bE // /wcmp /=.
move: (x \bits32 i) (y \bits32 i) => a b; case: (a = b) => [-> /=|hne].
- by apply W32.to_uint_eq; rewrite W32.of_uintK W32.to_uint_onew.
rewrite ifF // /W32.to_sint /W32.smod /=.
by have := W32.to_uint_eq a b; have := W32.to_uint_cmp a; have := W32.to_uint_cmp b; smt().
qed.

lemma movemask_8u32_bit (x : W256.t) (b : int) :
  (zeroextu64 (MOVEMASK_8u32 x)).[b] = (0 <= b < 8 /\ msb (x \bits32 b)).
proof.
rewrite zeroextu64_bit /MOVEMASK_8u32 /=.
case: (0 <= b < 8) => hb.
+ rewrite (_ : 0 <= b < 32) 1:/# W32.get_bits2w 1:/#.
  have : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7 by smt().
  by move=> [|[|[|[|[|[|[|]]]]]]] -> /=.
case: (0 <= b < 32) => hb1 //=.
by rewrite W32.get_bits2w 1:/# nth_default /#.
qed.

(* the masks of the positive and of the negative lanes *)
lemma mask_pos (w : W256.t) (b : int) :
  (zeroextu64 (MOVEMASK_8u32 (VPCMPGT_8u32 w W256.zero))).[b] =
  (0 <= b < 8 /\ 0 < W32.to_sint (w \bits32 b)).
proof.
rewrite movemask_8u32_bit; case: (0 <= b < 8) => // hb.
by rewrite VPCMPGT_8u32_msb // W8u32.get_zero to_sint32_0.
qed.

lemma mask_neg (w : W256.t) (b : int) :
  (zeroextu64 (MOVEMASK_8u32 (VPCMPGT_8u32 W256.zero w))).[b] =
  (0 <= b < 8 /\ W32.to_sint (w \bits32 b) < 0).
proof.
rewrite movemask_8u32_bit; case: (0 <= b < 8) => // hb.
by rewrite VPCMPGT_8u32_msb // W8u32.get_zero to_sint32_0.
qed.

(* the mask of the non-zero lanes *)
lemma mask_nz (c : W256.t) (b : int) :
  (zeroextu64 (MOVEMASK_8u32 (VPCMPEQ_8u32 c W256.zero)) `^` W64.of_int 255).[b]
  = (0 <= b < 8 /\ c \bits32 b <> W32.zero).
proof.
rewrite W64.xorwE movemask_8u32_bit (_ : 255 = 2 ^ 8 - 1) // W64.of_int_powm1 //.
case: (0 <= b < 8) => hb /=; last by smt().
rewrite VPCMPEQ_8u32_bits32E // W8u32.get_zero (_ : 0 <= b < 64) 1:/# (_ : b < 8) 1:/# /=.
by case: (c \bits32 b = W32.zero) => _; rewrite /msb ?W32.to_uint_onew ?W32.to_uint0.
qed.

(* -------------------------------------------------------------------- *)
(* Flags (SETcc)                                                         *)
(* -------------------------------------------------------------------- *)

lemma setcc_flag (b : bool) :
  W64.zero `|` zeroextu64 (SETcc b) = if b then W64.one else W64.zero.
proof.
by case: b => _; rewrite /SETcc /=; apply W64.to_uint_eq; rewrite to_uint_zeroextu64.
qed.

(* -------------------------------------------------------------------- *)
(* The DOIT count of the hint bits of a block (MOVEMASK_32u8, product)  *)
(* -------------------------------------------------------------------- *)

(* the hint weight of a block, summed with DOIT instructions: eight bits *)
lemma to_uint_hint_count8 (x : W32.t) :
  0 <= to_uint (zeroextu64 ((((x `>>` W8.of_int 3) `&` W32.of_int 286331153)
                             * W32.of_int 286331153) `>>` W8.of_int 28)) <= 8.
proof.
have h : (((x `>>` W8.of_int 3) `&` W32.of_int 286331153) * W32.of_int 286331153)
           `>>` W8.of_int 28 \ule W32.of_int 8 by circuit.
by move: h; rewrite W2u32.to_uint_zeroextu64 W32.uleE /=; smt(W32.to_uint_cmp).
qed.

(* -------------------------------------------------------------------- *)
(* The lane mask of a block from DOIT instructions (lane_signs.jinc)    *)
(* -------------------------------------------------------------------- *)

(* the low byte of the byte mask *)
op lane_signs (g : W64.t) : W64.t = g `&` W64.of_int 255.

lemma lane_signs_ule (g : W64.t) : lane_signs g \ule W64.of_int 255.
proof. by rewrite /lane_signs /=; circuit. qed.

(* the PEXT mask of the matrix A sampler: bit 4k+3 for each of the 8 lanes *)
lemma lane_signs_bit (i : int) :
  (W64.of_int 2290649224).[i] = (0 <= i < 32 /\ i %% 4 = 3).
proof.
rewrite W64.of_intwE /int_bit; case: (0 <= i < 64) => hi /=; last by smt().
have : i \in iota_ 0 64 by rewrite mem_iota /#.
rewrite -iotaredE /=; do 63! (case=> [-> // |]).
by move=> ->.
qed.

(* so PEXT with it gives a byte *)
lemma pext_lane_signs_ule (x : W64.t) :
  PEXT_64 x (W64.of_int 2290649224) \ule W64.of_int 255.
proof.
have hf : filter (fun i => (W64.of_int 2290649224).[i]) (iota_ 0 64)
          = mkseq (fun k => 4 * k + 3) 8.
+ rewrite (eq_filter _ (fun i => 0 <= i < 32 /\ i %% 4 = 3)) => [i /=|].
  + by rewrite lane_signs_bit.
  by rewrite -iotaredE /mkseq -iotaredE.
pose w := PEXT_64 x (W64.of_int 2290649224).
rewrite (_ : w = lane_signs w) 2:lane_signs_ule //.
apply W64.wordP => b hb.
rewrite /lane_signs /w W64.andwE (_ : 255 = 2 ^ 8 - 1) // W64.of_int_powm1 // hb.
rewrite /PEXT_64 /= hf.
case: (b < 8) => //= hb8.
by rewrite W64.get_bits2w // nth_default // size_map size_mkseq /#.
qed.

(* -------------------------------------------------------------------- *)
(* Packing to bytes with signed saturation (VPACKSS_16u16)              *)
(* -------------------------------------------------------------------- *)

(* the signed saturation of VPACKSS_16u16 *)
op sat8 (x : W16.t) : W8.t =
  if x \slt W16.of_int W8.min_sint then W8.of_int W8.min_sint
  else if W16.of_int W8.max_sint \sle x then W8.of_int W8.max_sint
  else x \bits8 0.

lemma bits8_16 (a : W128.t) (j : int) :
  a \bits8 (2 * j) = (a \bits16 j) \bits8 0.
proof.
apply W8.wordP => b hb.
by rewrite W16u8.bits8iE // W2u8.bits8iE // W8u16.bits16iE 1:/#; congr; smt().
qed.

lemma bits8_128 (w : W256.t) (k : int) : 0 <= k < 32 =>
  w \bits8 k = (w \bits128 (k %/ 16)) \bits8 (k %% 16).
proof.
move=> hk; apply W8.wordP => b hb.
by rewrite W32u8.bits8iE // W16u8.bits8iE // W2u128.bits128iE 1:/#; congr; smt().
qed.

lemma packss_bits8 (a : W128.t) (j : int) : 0 <= j < 8 =>
  packss_8u16 a \bits8 j = sat8 (a \bits16 j).
proof.
move=> hj; rewrite /packss_8u16.
have : j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 by smt().
by move=> [|[|[|[|[|[|[|]]]]]]] -> /=; rewrite /sat8 -bits8_16 /=.
qed.

lemma packss16_bits8 (w1 w2 : W256.t) (k : int) : 0 <= k < 32 =>
  VPACKSS_16u16 w1 w2 \bits8 k =
  sat8 ((if k %% 16 < 8 then w1 else w2) \bits16 (8 * (k %/ 16) + k %% 8)).
proof.
move=> hk; rewrite bits8_128 // /VPACKSS_16u16 W2u128.map2bE 1:/# /VPACKSS_8u16.
rewrite bits8_W2u64 (_ : 0 <= k %% 16 < 16) 1:/# /=.
case: (k %% 16 < 8) => h.
+ rewrite (_ : k %% 16 %/ 8 = 0) 1:/# /= packss_bits8 1:/# (bits16_128 w1) 1:/#.
  by congr; congr; smt().
rewrite (_ : k %% 16 %/ 8 = 1) 1:/# /= packss_bits8 1:/# (bits16_128 w2) 1:/#.
by congr; congr; smt().
qed.

(* -------------------------------------------------------------------- *)
(* Signs through the saturations, and the byte mask (MOVEMASK_32u8)     *)
(* -------------------------------------------------------------------- *)

lemma msb_sat16 (x : W32.t) : msb (sat16 x) = msb x.
proof.
rewrite eq_iff W16_msb_sign W32_msb_sign.
case: (-32768 <= W32.to_sint x <= 32767) => hx; 1: by rewrite sat16E.
rewrite /sat16 /(\slt) /(\sle) !W32.of_sintK /= /smod /=.
case: (W32.to_sint x < -32768) => h /=.
+ by rewrite W16.to_sintE W16.of_uintK /smod /= /#.
case: (32767 <= W32.to_sint x) => h' /=.
+ by rewrite W16.to_sintE W16.of_uintK /smod /= /#.
smt().
qed.

lemma msb_sat8 (x : W16.t) : msb (sat8 x) = msb x.
proof.
rewrite eq_iff W16_msb_sign /sat8 /(\slt) /(\sle) !W16.of_sintK /= /smod /=.
case: (W16.to_sint x < -128) => h1 /=.
+ by rewrite /W8.msb W8.of_uintK /= /#.
case: (127 <= W16.to_sint x) => h2 /=.
+ by rewrite /W8.msb W8.of_uintK /= /#.
rewrite /W8.msb W2u8.bits8_div // /=.
by move: h1 h2; rewrite W16.to_sintE /smod /=; have := W16.to_uint_cmp x; smt().
qed.

lemma movemask_32u8_bit (x : W256.t) (k : int) :
  (zeroextu64 (MOVEMASK_32u8 x)).[k] = (0 <= k < 32 /\ msb (x \bits8 k)).
proof.
rewrite zeroextu64_bit /MOVEMASK_32u8 /=.
case: (0 <= k < 32) => hk //=.
rewrite W32.get_bits2w // -(nth_mkseq false (fun i => msb (x \bits8 i)) 32 k) //.
by rewrite /mkseq -iotaredE.
qed.

(* the mask of lane_signs.jinc is that of MOVEMASK_8u32 *)
lemma lane_signs_movemask (c : W256.t) :
  lane_signs (zeroextu64 (MOVEMASK_32u8 (VPACKSS_16u16
      (VPERMQ (VPACKSS_8u32 c c) (W8.of_int 216))
      (VPERMQ (VPACKSS_8u32 c c) (W8.of_int 216)))))
  = zeroextu64 (MOVEMASK_8u32 c).
proof.
apply W64.wordP => b hb.
rewrite /lane_signs W64.andwE (_ : 255 = 2 ^ 8 - 1) // W64.of_int_powm1 //.
rewrite movemask_8u32_bit movemask_32u8_bit.
case: (0 <= b < 8) => hb8 /=; last by smt().
rewrite (_ : 0 <= b < 32) 1:/# /= packss16_bits8 1:/# (_ : b %% 16 < 8) 1:/# /=.
rewrite msb_sat8 (_ : 8 * (b %/ 16) + b %% 8 = b) 1:/# packss_permq_bits16 1:/#.
by rewrite (_ : b < 8) 1:/# /= msb_sat16 hb.
qed.

(* -------------------------------------------------------------------- *)
(* The population count of the byte mask of a comparison (POPCNT)       *)
(* -------------------------------------------------------------------- *)

(* a lane of a comparison is all ones or all zeros *)
lemma VPCMPGT_8u32_bitE (a b : W256.t) (i j : int) : 0 <= i < 8 => 0 <= j < 32 =>
  (VPCMPGT_8u32 a b \bits32 i).[j] = msb (VPCMPGT_8u32 a b \bits32 i).
proof.
move=> hi hj; rewrite /VPCMPGT_8u32 W8u32.map2bE // /wcmp WE32.msbE.
case: (to_sint (b \bits32 i) < to_sint (a \bits32 i)) => _ //.
have -> : W32.of_int (-1) = W32.onew.
- by apply W32.to_uint_eq; rewrite W32.of_uintK W32.to_uint_onew.
by rewrite !W32.onewE /#.
qed.

(* so its byte mask has 4 bits per bit of its lane mask *)
lemma popcnt_movemask_cmp (a b : W256.t) :
  count idfun (W64.w2bits (zeroextu64 (MOVEMASK_32u8 (VPCMPGT_8u32 a b))))
  = 4 * count idfun (W64.w2bits (zeroextu64 (MOVEMASK_8u32 (VPCMPGT_8u32 a b)))).
proof.
pose c := VPCMPGT_8u32 a b; pose f := fun i => msb (c \bits32 i).
rewrite !W64.w2bitsE.
rewrite (eq_in_mkseq _ (fun k => 0 <= k < 32 /\ f (k %/ 4))).
- move=> k hk /=; rewrite movemask_32u8_bit; case: (0 <= k < 32) => hk32 //=.
  rewrite WE8.msbE /= (_ : k * 8 + 7 = (k %/ 4) * 32 + (8 * (k %% 4) + 7)) 1:/#.
  by rewrite -W8u32.bits32iE 1:/# /f /c VPCMPGT_8u32_bitE /#.
rewrite (eq_in_mkseq (fun i => (zeroextu64 (MOVEMASK_8u32 c)).[i])
          (fun k => 0 <= k < 8 /\ f k)).
- by move=> k hk /=; rewrite movemask_8u32_bit.
by move: f => f; rewrite /mkseq -!iotaredE /= /idfun /= /#.
qed.

lemma count_movemask_8u32_le (x : W256.t) :
  count idfun (W64.w2bits (zeroextu64 (MOVEMASK_8u32 x))) <= 8.
proof.
pose f := fun k => msb (x \bits32 k).
rewrite W64.w2bitsE (eq_in_mkseq _ (fun k => 0 <= k < 8 /\ f k)).
- by move=> k hk /=; rewrite movemask_8u32_bit.
by move: f => f; rewrite /mkseq -!iotaredE /= /idfun /= /#.
qed.

lemma to_uint_popcnt_movemask_cmp (a b : W256.t) :
  exists n, 0 <= n <= 8 /\
    to_uint (POPCNT_64 (zeroextu64 (MOVEMASK_32u8 (VPCMPGT_8u32 a b)))).`6 = 4 * n.
proof.
exists (count idfun (W64.w2bits (zeroextu64 (MOVEMASK_8u32 (VPCMPGT_8u32 a b))))).
rewrite count_ge0 count_movemask_8u32_le /=.
rewrite /POPCNT_64 /flags_w /rflags_of_popcnt /= popcnt_movemask_cmp.
by rewrite W64.to_uint_small /=; smt(count_ge0 count_movemask_8u32_le).
qed.

(* -------------------------------------------------------------------- *)
(* Byte shuffles (VPSHUFB)                                               *)
(* -------------------------------------------------------------------- *)

(* a lane of a 256-bit word whose two lanes hold the same 16 bytes *)
lemma pack32_dup_bits128 (l : W8.t list) (i : int) : size l = 16 => 0 <= i < 2 =>
  W32u8.pack32 (l ++ l) \bits128 i = W16u8.pack16 l.
proof.
move=> szl hi; apply W16u8.wordP => j hj.
have := bits8_128 (W32u8.pack32 (l ++ l)) (16 * i + j) _; 1: smt().
rewrite (_ : (16 * i + j) %/ 16 = i) 1:/# (_ : (16 * i + j) %% 16 = j) 1:/# => <-.
rewrite W32u8.pack32bE 1:/# W16u8.pack16bE 1:/# !get_of_list 1,2:/#.
by rewrite nth_cat szl; smt().
qed.

(* a byte of a 256-bit byte shuffle *)
lemma VPSHUFB_256_bits8 (w m : W256.t) (i : int) : 0 <= i < 32 =>
  VPSHUFB_256 w m \bits8 i = VPSHUFB_128_B (w \bits128 (i %/ 16)) (m \bits8 i).
proof.
move=> hi; rewrite bits8_128 // /VPSHUFB_256 W2u128.map2bE 1:/#.
by rewrite /VPSHUFB_128 W16u8.mapbE 1:/# -bits8_128.
qed.
