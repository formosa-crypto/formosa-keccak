require import AllCore IntDiv CoreMap List Distr.

from Jasmin require import JModel_x86.

import SLH64.

require import
BArray3 BArray32 BArray40 BArray160 BArray192 BArray200 BArray208 BArray224
BArray800 BArray808 BArray999 SBArray208_200 SBArray808_800.

abbrev rOL8 =
(BArray32.of_list256
[(W256.of_int
 13620818001941277694121380808605999856886653716761013959207994299728839901191
 )]
).

abbrev rOL56 =
(BArray32.of_list256
[(W256.of_int
 10910488462195273559651782724632284871561478246514020268633800075540923875841
 )]
).

abbrev kECCAK_RHOTATES_RIGHT =
(BArray192.of_list256
[(W256.of_int 144373339913893657577751063007562604548177214458152943091773);
(W256.of_int 232252764209307188274174373867837442080505530800860351692863);
(W256.of_int 156927543384667019098616994515559168111335794127330162507795);
(W256.of_int 351517697181654122777866749001917765472957616589092975280182);
(W256.of_int 276192476357013953622045746931053922384479139705868246843454);
(W256.of_int 313855086769334038206421612937983674734430261968315659321364)]).

abbrev kECCAK_RHOTATES_LEFT =
(BArray192.of_list256
[(W256.of_int 257361171150853911329517531560668107745210100483895842570243);
(W256.of_int 169481746855440380633094220700393270212881784141188433969153);
(W256.of_int 244806967680080549808651600052671544182051520814718623154221);
(W256.of_int 50216813883093446129401845566312946820429698352955810381834);
(W256.of_int 125542034707733615285222847637176789908908175236180538818562);
(W256.of_int 87879424295413530700846981630247037558957052973733126340652)]).

abbrev kECCAK1600_RC =
(BArray192.of_list64
[(W64.of_int 1); (W64.of_int 32898); (W64.of_int (-9223372036854742902));
(W64.of_int (-9223372034707259392)); (W64.of_int 32907);
(W64.of_int 2147483649); (W64.of_int (-9223372034707259263));
(W64.of_int (-9223372036854743031)); (W64.of_int 138); (W64.of_int 136);
(W64.of_int 2147516425); (W64.of_int 2147483658); (W64.of_int 2147516555);
(W64.of_int (-9223372036854775669)); (W64.of_int (-9223372036854742903));
(W64.of_int (-9223372036854743037)); (W64.of_int (-9223372036854743038));
(W64.of_int (-9223372036854775680)); (W64.of_int 32778);
(W64.of_int (-9223372034707292150)); (W64.of_int (-9223372034707259263));
(W64.of_int (-9223372036854742912)); (W64.of_int 2147483649);
(W64.of_int (-9223372034707259384))]).

module M = {
  proc __HAS_FEATURE (sELECTION:int, fEATURES:int) : bool = {
    var b:bool;
    b <-
    (((W256.of_int fEATURES) `&` (W256.of_int sELECTION)) <> (W256.of_int 0));
    return b;
  }
  proc __SHLQ (x:W64.t, shbytes:int) : W64.t = {
    
    if ((shbytes <> 0)) {
      x <- (x `<<` (W8.of_int (8 * shbytes)));
    } else {
      
    }
    return x;
  }
  proc __SHLDQ (x:W128.t, shbytes:int) : W128.t = {
    
    if ((shbytes <> 0)) {
      x <- (VPSLLDQ_128 x (W8.of_int shbytes));
    } else {
      
    }
    return x;
  }
  proc __SHLQ_256 (x:W256.t, shbytes:int) : W256.t = {
    
    if ((shbytes <> 0)) {
      x <- (VPSLL_4u64 x (W128.of_int (8 * shbytes)));
    } else {
      
    }
    return x;
  }
  proc __KECCAK_F (pERMUTATION:int) : int = {
    var perm:int;
    perm <- (W256.to_uint ((W256.of_int pERMUTATION) `&` (W256.of_int 255)));
    return perm;
  }
  proc __KECCAK_Fx4 (pERMUTATION:int) : int = {
    var perm:int;
    perm <-
    (W256.to_uint ((W256.of_int pERMUTATION) `&` (W256.of_int 65280)));
    return perm;
  }
  proc keccakf1600_index (x:int, y:int) : int = {
    var r:int;
    r <- ((x %% 5) + (5 * (y %% 5)));
    return r;
  }
  proc keccakf1600_rho_offsets (i:int) : int = {
    var r:int;
    var x:int;
    var y:int;
    var t:int;
    var z:int;
    r <- 0;
    x <- 1;
    y <- 0;
    t <- 0;
    while ((t < 24)) {
      if ((i = (x + (5 * y)))) {
        r <- ((((t + 1) * (t + 2)) %/ 2) %% 64);
      } else {
        
      }
      z <- (((2 * x) + (3 * y)) %% 5);
      x <- y;
      y <- z;
      t <- (t + 1);
    }
    return r;
  }
  proc keccakf1600_rhotates (x:int, y:int) : int = {
    var r:int;
    var i:int;
    i <@ keccakf1600_index (x, y);
    r <@ keccakf1600_rho_offsets (i);
    return r;
  }
  proc __andn_u64_ref (a:W64.t, b:W64.t) : W64.t = {
    var t:W64.t;
    var hAS_BMI:bool;
    hAS_BMI <@ __HAS_FEATURE (1, ((1 + 2) + 4));
    if (hAS_BMI) {
      t <- ((invw a) `&` b);
    } else {
      t <- a;
      t <- (invw t);
      t <- (t `&` b);
    }
    return t;
  }
  proc __rol_u64_ref (x:W64.t, i:int) : W64.t = {
    var oF:bool;
    var cF:bool;
    var t:W64.t;
    var hAS_BMI2:bool;
    hAS_BMI2 <@ __HAS_FEATURE (2, ((1 + 2) + 4));
    if (hAS_BMI2) {
      if ((i <> 0)) {
        t <- (RORX_64 x (W8.of_int ((64 - i) %% 64)));
      } else {
        t <- x;
      }
    } else {
      if ((i <> 0)) {
        (oF, cF, t) <- (ROL_64 x (W8.of_int i));
      } else {
        t <- x;
      }
    }
    return t;
  }
  proc __theta_sum_ref (a:BArray200.t) : BArray40.t = {
    var c:BArray40.t;
    var x:int;
    var y:int;
    c <- witness;
    x <- 0;
    while ((x < 5)) {
      c <- (BArray40.set64 c x (BArray200.get64 a (x + 0)));
      x <- (x + 1);
    }
    y <- 1;
    while ((y < 5)) {
      x <- 0;
      while ((x < 5)) {
        c <-
        (BArray40.set64 c x
        ((BArray40.get64 c x) `^` (BArray200.get64 a (x + (y * 5)))));
        x <- (x + 1);
      }
      y <- (y + 1);
    }
    return c;
  }
  proc __theta_rol_ref (c:BArray40.t) : BArray40.t = {
    var aux:W64.t;
    var d:BArray40.t;
    var x:int;
    d <- witness;
    x <- 0;
    while ((x < 5)) {
      d <- (BArray40.set64 d x (BArray40.get64 c ((x + 1) %% 5)));
      aux <@ __rol_u64_ref ((BArray40.get64 d x), 1);
      d <- (BArray40.set64 d x aux);
      d <-
      (BArray40.set64 d x
      ((BArray40.get64 d x) `^` (BArray40.get64 c (((x - 1) + 5) %% 5))));
      x <- (x + 1);
    }
    return d;
  }
  proc __rol_sum_ref (a:BArray200.t, d:BArray40.t, y:int) : BArray40.t = {
    var aux:W64.t;
    var b:BArray40.t;
    var x:int;
    var x_:int;
    var y_:int;
    var r:int;
    b <- witness;
    x <- 0;
    while ((x < 5)) {
      x_ <- ((x + (3 * y)) %% 5);
      y_ <- x;
      r <@ keccakf1600_rhotates (x_, y_);
      b <- (BArray40.set64 b x (BArray200.get64 a (x_ + (y_ * 5))));
      b <-
      (BArray40.set64 b x ((BArray40.get64 b x) `^` (BArray40.get64 d x_)));
      aux <@ __rol_u64_ref ((BArray40.get64 b x), r);
      b <- (BArray40.set64 b x aux);
      x <- (x + 1);
    }
    return b;
  }
  proc __set_row_ref (e:BArray200.t, b:BArray40.t, y:int) : BArray200.t = {
    var x:int;
    var x1:int;
    var x2:int;
    var t:W64.t;
    x <- 0;
    while ((x < 5)) {
      x1 <- ((x + 1) %% 5);
      x2 <- ((x + 2) %% 5);
      t <@ __andn_u64_ref ((BArray40.get64 b x1), (BArray40.get64 b x2));
      t <- (t `^` (BArray40.get64 b x));
      e <- (BArray200.set64 e (x + (y * 5)) t);
      x <- (x + 1);
    }
    return e;
  }
  proc _pround_ref (e:BArray200.t, a:BArray200.t) : BArray200.t = {
    var c:BArray40.t;
    var d:BArray40.t;
    var y:int;
    var b:BArray40.t;
    b <- witness;
    c <- witness;
    d <- witness;
    c <@ __theta_sum_ref (a);
    d <@ __theta_rol_ref (c);
    y <- 0;
    while ((y < 5)) {
      b <@ __rol_sum_ref (a, d, y);
      e <@ __set_row_ref (e, b, y);
      y <- (y + 1);
    }
    return e;
  }
  proc __keccakf1600_ref (a:BArray200.t) : BArray200.t = {
    var s_e:BArray200.t;
    var e:BArray200.t;
    var rC:BArray192.t;
    var rc:W64.t;
    var c:int;
    rC <- witness;
    e <- witness;
    s_e <- witness;
    e <- s_e;
    c <- 0;
    (* Erased call to spill *)
    e <@ _pround_ref (e, a);
    (a, e) <- (swap_ e a);
    rC <- kECCAK1600_RC;
    rc <- (BArray192.get64 rC c);
    e <- (BArray200.set64 e 0 ((BArray200.get64 e 0) `^` rc));
    a <@ _pround_ref (a, e);
    (a, e) <- (swap_ e a);
    rC <- kECCAK1600_RC;
    rc <- (BArray192.get64 rC (c + 1));
    a <- (BArray200.set64 a 0 ((BArray200.get64 a 0) `^` rc));
    (* Erased call to unspill *)
    c <- (c + 2);
    while ((c < (24 - 1))) {
      (* Erased call to spill *)
      e <@ _pround_ref (e, a);
      (a, e) <- (swap_ e a);
      rC <- kECCAK1600_RC;
      rc <- (BArray192.get64 rC c);
      e <- (BArray200.set64 e 0 ((BArray200.get64 e 0) `^` rc));
      a <@ _pround_ref (a, e);
      (a, e) <- (swap_ e a);
      rC <- kECCAK1600_RC;
      rc <- (BArray192.get64 rC (c + 1));
      a <- (BArray200.set64 a 0 ((BArray200.get64 a 0) `^` rc));
      (* Erased call to unspill *)
      c <- (c + 2);
    }
    return a;
  }
  proc _keccakf1600_ref (a:BArray200.t) : BArray200.t = {
    
    a <@ __keccakf1600_ref (a);
    return a;
  }
  proc _keccakf1600_ref_ (a:BArray200.t) : BArray200.t = {
    
    a <- a;
    a <@ _keccakf1600_ref (a);
    a <- a;
    return a;
  }
  proc __pround_basic_inlined (e:BArray200.t, a:BArray200.t) : BArray200.t = {
    var oF:bool;
    var cF:bool;
    var c679:BArray40.t;
    var x682:W64.t;
    var t684:W64.t;
    var t685:W64.t;
    var d762:BArray40.t;
    var x687:W64.t;
    var t689:W64.t;
    var t690:W64.t;
    var x692:W64.t;
    var t694:W64.t;
    var t695:W64.t;
    var x697:W64.t;
    var t699:W64.t;
    var t700:W64.t;
    var x702:W64.t;
    var t704:W64.t;
    var t705:W64.t;
    var t708:W64.t;
    var b0712:W64.t;
    var t715:W64.t;
    var x717:W64.t;
    var b1720:W64.t;
    var t723:W64.t;
    var x725:W64.t;
    var b2728:W64.t;
    var t731:W64.t;
    var x733:W64.t;
    var b3736:W64.t;
    var t739:W64.t;
    var x741:W64.t;
    var b4744:W64.t;
    var t745:W64.t;
    var t746:W64.t;
    var t747:W64.t;
    var t748:W64.t;
    var t749:W64.t;
    var t750:W64.t;
    var t751:W64.t;
    var t752:W64.t;
    var t753:W64.t;
    var t754:W64.t;
    var t755:W64.t;
    var t756:W64.t;
    var t757:W64.t;
    var t758:W64.t;
    var t759:W64.t;
    var t760:W64.t;
    var t763:W64.t;
    var x765:W64.t;
    var t767:W64.t;
    var t771:W64.t;
    var x773:W64.t;
    var b1776:W64.t;
    var t779:W64.t;
    var x781:W64.t;
    var b2784:W64.t;
    var t787:W64.t;
    var x789:W64.t;
    var b3792:W64.t;
    var t795:W64.t;
    var x797:W64.t;
    var b4800:W64.t;
    var t801:W64.t;
    var t802:W64.t;
    var t803:W64.t;
    var t804:W64.t;
    var t805:W64.t;
    var t806:W64.t;
    var t807:W64.t;
    var t808:W64.t;
    var t809:W64.t;
    var t810:W64.t;
    var t811:W64.t;
    var t812:W64.t;
    var t813:W64.t;
    var t814:W64.t;
    var t815:W64.t;
    var t816:W64.t;
    var t819:W64.t;
    var x821:W64.t;
    var b0824:W64.t;
    var t827:W64.t;
    var x829:W64.t;
    var b1832:W64.t;
    var t835:W64.t;
    var x837:W64.t;
    var b2840:W64.t;
    var t843:W64.t;
    var x845:W64.t;
    var b3848:W64.t;
    var t851:W64.t;
    var x853:W64.t;
    var b4856:W64.t;
    var t857:W64.t;
    var t858:W64.t;
    var t859:W64.t;
    var t860:W64.t;
    var t861:W64.t;
    var t862:W64.t;
    var t863:W64.t;
    var t864:W64.t;
    var t865:W64.t;
    var t866:W64.t;
    var u867:W64.t;
    var u868:W64.t;
    var t869:W64.t;
    var t870:W64.t;
    var t871:W64.t;
    var t872:W64.t;
    var t873:W64.t;
    var t874:W64.t;
    var t877:W64.t;
    var x879:W64.t;
    var b0882:W64.t;
    var t885:W64.t;
    var x887:W64.t;
    var b1890:W64.t;
    var t893:W64.t;
    var x895:W64.t;
    var b2898:W64.t;
    var t901:W64.t;
    var x903:W64.t;
    var b3906:W64.t;
    var t909:W64.t;
    var x911:W64.t;
    var b4914:W64.t;
    var t915:W64.t;
    var t916:W64.t;
    var t917:W64.t;
    var t918:W64.t;
    var t919:W64.t;
    var t920:W64.t;
    var t921:W64.t;
    var t922:W64.t;
    var t923:W64.t;
    var t924:W64.t;
    var u925:W64.t;
    var u926:W64.t;
    var t927:W64.t;
    var t928:W64.t;
    var t929:W64.t;
    var t930:W64.t;
    var t931:W64.t;
    var t932:W64.t;
    var t935:W64.t;
    var x937:W64.t;
    var b0940:W64.t;
    var t943:W64.t;
    var x945:W64.t;
    var b1948:W64.t;
    var t951:W64.t;
    var x953:W64.t;
    var b2956:W64.t;
    var t959:W64.t;
    var x961:W64.t;
    var b3964:W64.t;
    var t967:W64.t;
    var x969:W64.t;
    var b4972:W64.t;
    var t973:W64.t;
    var t974:W64.t;
    var t975:W64.t;
    var t976:W64.t;
    var u977:W64.t;
    var u978:W64.t;
    var t979:W64.t;
    var t980:W64.t;
    var t981:W64.t;
    var t982:W64.t;
    var t983:W64.t;
    var t984:W64.t;
    var t985:W64.t;
    var t986:W64.t;
    var t987:W64.t;
    var t988:W64.t;
    var t989:W64.t;
    var t990:W64.t;
    c679 <- witness;
    d762 <- witness;
    c679 <- (BArray40.set64 c679 0 (BArray200.get64 a 0));
    c679 <- (BArray40.set64 c679 1 (BArray200.get64 a 1));
    c679 <- (BArray40.set64 c679 2 (BArray200.get64 a 2));
    c679 <- (BArray40.set64 c679 3 (BArray200.get64 a 3));
    c679 <- (BArray40.set64 c679 4 (BArray200.get64 a 4));
    c679 <-
    (BArray40.set64 c679 0
    ((BArray40.get64 c679 0) `^` (BArray200.get64 a 5)));
    c679 <-
    (BArray40.set64 c679 1
    ((BArray40.get64 c679 1) `^` (BArray200.get64 a 6)));
    c679 <-
    (BArray40.set64 c679 2
    ((BArray40.get64 c679 2) `^` (BArray200.get64 a 7)));
    c679 <-
    (BArray40.set64 c679 3
    ((BArray40.get64 c679 3) `^` (BArray200.get64 a 8)));
    c679 <-
    (BArray40.set64 c679 4
    ((BArray40.get64 c679 4) `^` (BArray200.get64 a 9)));
    c679 <-
    (BArray40.set64 c679 0
    ((BArray40.get64 c679 0) `^` (BArray200.get64 a 10)));
    c679 <-
    (BArray40.set64 c679 1
    ((BArray40.get64 c679 1) `^` (BArray200.get64 a 11)));
    c679 <-
    (BArray40.set64 c679 2
    ((BArray40.get64 c679 2) `^` (BArray200.get64 a 12)));
    c679 <-
    (BArray40.set64 c679 3
    ((BArray40.get64 c679 3) `^` (BArray200.get64 a 13)));
    c679 <-
    (BArray40.set64 c679 4
    ((BArray40.get64 c679 4) `^` (BArray200.get64 a 14)));
    c679 <-
    (BArray40.set64 c679 0
    ((BArray40.get64 c679 0) `^` (BArray200.get64 a 15)));
    c679 <-
    (BArray40.set64 c679 1
    ((BArray40.get64 c679 1) `^` (BArray200.get64 a 16)));
    c679 <-
    (BArray40.set64 c679 2
    ((BArray40.get64 c679 2) `^` (BArray200.get64 a 17)));
    c679 <-
    (BArray40.set64 c679 3
    ((BArray40.get64 c679 3) `^` (BArray200.get64 a 18)));
    c679 <-
    (BArray40.set64 c679 4
    ((BArray40.get64 c679 4) `^` (BArray200.get64 a 19)));
    c679 <-
    (BArray40.set64 c679 0
    ((BArray40.get64 c679 0) `^` (BArray200.get64 a 20)));
    c679 <-
    (BArray40.set64 c679 1
    ((BArray40.get64 c679 1) `^` (BArray200.get64 a 21)));
    c679 <-
    (BArray40.set64 c679 2
    ((BArray40.get64 c679 2) `^` (BArray200.get64 a 22)));
    c679 <-
    (BArray40.set64 c679 3
    ((BArray40.get64 c679 3) `^` (BArray200.get64 a 23)));
    c679 <-
    (BArray40.set64 c679 4
    ((BArray40.get64 c679 4) `^` (BArray200.get64 a 24)));
    x682 <- (BArray40.get64 c679 1);
    (oF, cF, t684) <- (ROL_64 x682 (W8.of_int 1));
    t685 <- (t684 `^` (BArray40.get64 c679 4));
    d762 <- (BArray40.set64 d762 0 t685);
    x687 <- (BArray40.get64 c679 2);
    (oF, cF, t689) <- (ROL_64 x687 (W8.of_int 1));
    t690 <- (t689 `^` (BArray40.get64 c679 0));
    d762 <- (BArray40.set64 d762 1 t690);
    x692 <- (BArray40.get64 c679 3);
    (oF, cF, t694) <- (ROL_64 x692 (W8.of_int 1));
    t695 <- (t694 `^` (BArray40.get64 c679 1));
    d762 <- (BArray40.set64 d762 2 t695);
    x697 <- (BArray40.get64 c679 4);
    (oF, cF, t699) <- (ROL_64 x697 (W8.of_int 1));
    t700 <- (t699 `^` (BArray40.get64 c679 2));
    d762 <- (BArray40.set64 d762 3 t700);
    x702 <- (BArray40.get64 c679 0);
    (oF, cF, t704) <- (ROL_64 x702 (W8.of_int 1));
    t705 <- (t704 `^` (BArray40.get64 c679 3));
    d762 <- (BArray40.set64 d762 4 t705);
    t708 <- (BArray200.get64 a 0);
    b0712 <- (t708 `^` (BArray40.get64 d762 0));
    t715 <- (BArray200.get64 a 6);
    x717 <- (t715 `^` (BArray40.get64 d762 1));
    (oF, cF, b1720) <- (ROL_64 x717 (W8.of_int 44));
    t723 <- (BArray200.get64 a 12);
    x725 <- (t723 `^` (BArray40.get64 d762 2));
    (oF, cF, b2728) <- (ROL_64 x725 (W8.of_int 43));
    t731 <- (BArray200.get64 a 18);
    x733 <- (t731 `^` (BArray40.get64 d762 3));
    (oF, cF, b3736) <- (ROL_64 x733 (W8.of_int 21));
    t739 <- (BArray200.get64 a 24);
    x741 <- (t739 `^` (BArray40.get64 d762 4));
    (oF, cF, b4744) <- (ROL_64 x741 (W8.of_int 14));
    t745 <- b1720;
    t746 <- (t745 `|` b2728);
    t747 <- (t746 `^` b0712);
    e <- (BArray200.set64 e 0 t747);
    t748 <- b2728;
    t749 <- (invw t748);
    t750 <- (t749 `|` b3736);
    t751 <- (t750 `^` b1720);
    e <- (BArray200.set64 e 1 t751);
    t752 <- b3736;
    t753 <- (t752 `&` b4744);
    t754 <- (t753 `^` b2728);
    e <- (BArray200.set64 e 2 t754);
    t755 <- b0712;
    t756 <- (t755 `|` b4744);
    t757 <- (t756 `^` b3736);
    e <- (BArray200.set64 e 3 t757);
    t758 <- b0712;
    t759 <- (t758 `&` b1720);
    t760 <- (t759 `^` b4744);
    e <- (BArray200.set64 e 4 t760);
    t763 <- (BArray200.get64 a 3);
    x765 <- (t763 `^` (BArray40.get64 d762 3));
    (oF, cF, t767) <- (ROL_64 x765 (W8.of_int 28));
    t771 <- (BArray200.get64 a 9);
    x773 <- (t771 `^` (BArray40.get64 d762 4));
    (oF, cF, b1776) <- (ROL_64 x773 (W8.of_int 20));
    t779 <- (BArray200.get64 a 10);
    x781 <- (t779 `^` (BArray40.get64 d762 0));
    (oF, cF, b2784) <- (ROL_64 x781 (W8.of_int 3));
    t787 <- (BArray200.get64 a 16);
    x789 <- (t787 `^` (BArray40.get64 d762 1));
    (oF, cF, b3792) <- (ROL_64 x789 (W8.of_int 45));
    t795 <- (BArray200.get64 a 22);
    x797 <- (t795 `^` (BArray40.get64 d762 2));
    (oF, cF, b4800) <- (ROL_64 x797 (W8.of_int 61));
    t801 <- b1776;
    t802 <- (t801 `|` b2784);
    t803 <- (t802 `^` t767);
    e <- (BArray200.set64 e 5 t803);
    t804 <- b2784;
    t805 <- (t804 `&` b3792);
    t806 <- (t805 `^` b1776);
    e <- (BArray200.set64 e 6 t806);
    t807 <- b4800;
    t808 <- (invw t807);
    t809 <- (t808 `|` b3792);
    t810 <- (t809 `^` b2784);
    e <- (BArray200.set64 e 7 t810);
    t811 <- t767;
    t812 <- (t811 `|` b4800);
    t813 <- (t812 `^` b3792);
    e <- (BArray200.set64 e 8 t813);
    t814 <- t767;
    t815 <- (t814 `&` b1776);
    t816 <- (t815 `^` b4800);
    e <- (BArray200.set64 e 9 t816);
    t819 <- (BArray200.get64 a 1);
    x821 <- (t819 `^` (BArray40.get64 d762 1));
    (oF, cF, b0824) <- (ROL_64 x821 (W8.of_int 1));
    t827 <- (BArray200.get64 a 7);
    x829 <- (t827 `^` (BArray40.get64 d762 2));
    (oF, cF, b1832) <- (ROL_64 x829 (W8.of_int 6));
    t835 <- (BArray200.get64 a 13);
    x837 <- (t835 `^` (BArray40.get64 d762 3));
    (oF, cF, b2840) <- (ROL_64 x837 (W8.of_int 25));
    t843 <- (BArray200.get64 a 19);
    x845 <- (t843 `^` (BArray40.get64 d762 4));
    (oF, cF, b3848) <- (ROL_64 x845 (W8.of_int 8));
    t851 <- (BArray200.get64 a 20);
    x853 <- (t851 `^` (BArray40.get64 d762 0));
    (oF, cF, b4856) <- (ROL_64 x853 (W8.of_int 18));
    t857 <- b1832;
    t858 <- (t857 `|` b2840);
    t859 <- (t858 `^` b0824);
    e <- (BArray200.set64 e 10 t859);
    t860 <- b2840;
    t861 <- (t860 `&` b3848);
    t862 <- (t861 `^` b1832);
    e <- (BArray200.set64 e 11 t862);
    t863 <- b3848;
    t864 <- (invw t863);
    t865 <- (t864 `&` b4856);
    t866 <- (t865 `^` b2840);
    e <- (BArray200.set64 e 12 t866);
    u867 <- b0824;
    u868 <- (u867 `|` b4856);
    t869 <- b3848;
    t870 <- (invw t869);
    t871 <- (t870 `^` u868);
    e <- (BArray200.set64 e 13 t871);
    t872 <- b0824;
    t873 <- (t872 `&` b1832);
    t874 <- (t873 `^` b4856);
    e <- (BArray200.set64 e 14 t874);
    t877 <- (BArray200.get64 a 4);
    x879 <- (t877 `^` (BArray40.get64 d762 4));
    (oF, cF, b0882) <- (ROL_64 x879 (W8.of_int 27));
    t885 <- (BArray200.get64 a 5);
    x887 <- (t885 `^` (BArray40.get64 d762 0));
    (oF, cF, b1890) <- (ROL_64 x887 (W8.of_int 36));
    t893 <- (BArray200.get64 a 11);
    x895 <- (t893 `^` (BArray40.get64 d762 1));
    (oF, cF, b2898) <- (ROL_64 x895 (W8.of_int 10));
    t901 <- (BArray200.get64 a 17);
    x903 <- (t901 `^` (BArray40.get64 d762 2));
    (oF, cF, b3906) <- (ROL_64 x903 (W8.of_int 15));
    t909 <- (BArray200.get64 a 23);
    x911 <- (t909 `^` (BArray40.get64 d762 3));
    (oF, cF, b4914) <- (ROL_64 x911 (W8.of_int 56));
    t915 <- b1890;
    t916 <- (t915 `&` b2898);
    t917 <- (t916 `^` b0882);
    e <- (BArray200.set64 e 15 t917);
    t918 <- b2898;
    t919 <- (t918 `|` b3906);
    t920 <- (t919 `^` b1890);
    e <- (BArray200.set64 e 16 t920);
    t921 <- b3906;
    t922 <- (invw t921);
    t923 <- (t922 `|` b4914);
    t924 <- (t923 `^` b2898);
    e <- (BArray200.set64 e 17 t924);
    u925 <- b0882;
    u926 <- (u925 `&` b4914);
    t927 <- b3906;
    t928 <- (invw t927);
    t929 <- (t928 `^` u926);
    e <- (BArray200.set64 e 18 t929);
    t930 <- b0882;
    t931 <- (t930 `|` b1890);
    t932 <- (t931 `^` b4914);
    e <- (BArray200.set64 e 19 t932);
    t935 <- (BArray200.get64 a 2);
    x937 <- (t935 `^` (BArray40.get64 d762 2));
    (oF, cF, b0940) <- (ROL_64 x937 (W8.of_int 62));
    t943 <- (BArray200.get64 a 8);
    x945 <- (t943 `^` (BArray40.get64 d762 3));
    (oF, cF, b1948) <- (ROL_64 x945 (W8.of_int 55));
    t951 <- (BArray200.get64 a 14);
    x953 <- (t951 `^` (BArray40.get64 d762 4));
    (oF, cF, b2956) <- (ROL_64 x953 (W8.of_int 39));
    t959 <- (BArray200.get64 a 15);
    x961 <- (t959 `^` (BArray40.get64 d762 0));
    (oF, cF, b3964) <- (ROL_64 x961 (W8.of_int 41));
    t967 <- (BArray200.get64 a 21);
    x969 <- (t967 `^` (BArray40.get64 d762 1));
    (oF, cF, b4972) <- (ROL_64 x969 (W8.of_int 2));
    t973 <- b1948;
    t974 <- (invw t973);
    t975 <- (t974 `&` b2956);
    t976 <- (t975 `^` b0940);
    e <- (BArray200.set64 e 20 t976);
    u977 <- b2956;
    u978 <- (u977 `|` b3964);
    t979 <- b1948;
    t980 <- (invw t979);
    t981 <- (t980 `^` u978);
    e <- (BArray200.set64 e 21 t981);
    t982 <- b3964;
    t983 <- (t982 `&` b4972);
    t984 <- (t983 `^` b2956);
    e <- (BArray200.set64 e 22 t984);
    t985 <- b0940;
    t986 <- (t985 `|` b4972);
    t987 <- (t986 `^` b3964);
    e <- (BArray200.set64 e 23 t987);
    t988 <- b0940;
    t989 <- (t988 `&` b1948);
    t990 <- (t989 `^` b4972);
    e <- (BArray200.set64 e 24 t990);
    return e;
  }
  proc __not_lane_basic (st:BArray200.t, idx:int) : BArray200.t = {
    var t:W64.t;
    t <- (BArray200.get64 st idx);
    t <- (invw t);
    st <- (BArray200.set64 st idx t);
    return st;
  }
  proc __complement_lanes_basic (st:BArray200.t) : BArray200.t = {
    
    st <@ __not_lane_basic (st, 1);
    st <@ __not_lane_basic (st, 2);
    st <@ __not_lane_basic (st, 8);
    st <@ __not_lane_basic (st, 12);
    st <@ __not_lane_basic (st, 17);
    st <@ __not_lane_basic (st, 20);
    return st;
  }
  proc __keccakf1600_basic (a:BArray200.t) : BArray200.t = {
    var s_e:BArray200.t;
    var e:BArray200.t;
    var rC:BArray192.t;
    var rc:W64.t;
    var c:int;
    rC <- witness;
    e <- witness;
    s_e <- witness;
    a <@ __complement_lanes_basic (a);
    e <- s_e;
    c <- 0;
    (* Erased call to spill *)
    e <@ __pround_basic_inlined (e, a);
    (a, e) <- (swap_ e a);
    rC <- kECCAK1600_RC;
    rc <- (BArray192.get64 rC c);
    e <- (BArray200.set64 e 0 ((BArray200.get64 e 0) `^` rc));
    a <@ __pround_basic_inlined (a, e);
    (a, e) <- (swap_ e a);
    rC <- kECCAK1600_RC;
    rc <- (BArray192.get64 rC (c + 1));
    a <- (BArray200.set64 a 0 ((BArray200.get64 a 0) `^` rc));
    (* Erased call to unspill *)
    c <- (c + 2);
    while ((c < (24 - 1))) {
      (* Erased call to spill *)
      e <@ __pround_basic_inlined (e, a);
      (a, e) <- (swap_ e a);
      rC <- kECCAK1600_RC;
      rc <- (BArray192.get64 rC c);
      e <- (BArray200.set64 e 0 ((BArray200.get64 e 0) `^` rc));
      a <@ __pround_basic_inlined (a, e);
      (a, e) <- (swap_ e a);
      rC <- kECCAK1600_RC;
      rc <- (BArray192.get64 rC (c + 1));
      a <- (BArray200.set64 a 0 ((BArray200.get64 a 0) `^` rc));
      (* Erased call to unspill *)
      c <- (c + 2);
    }
    a <@ __complement_lanes_basic (a);
    return a;
  }
  proc _keccakf1600_basic (a:BArray200.t) : BArray200.t = {
    
    a <@ __keccakf1600_basic (a);
    return a;
  }
  proc _keccakf1600_basic_ (a:BArray200.t) : BArray200.t = {
    
    a <- a;
    a <@ _keccakf1600_basic (a);
    a <- a;
    return a;
  }
  proc keccakf1600_opt_loop_body (rax:W64.t, rbp:W64.t, rdi:W64.t, r13:W64.t,
                                  r10:W64.t, r11:W64.t, r8:W64.t, rsi:W64.t,
                                  r15:W64.t, rbx:W64.t, a:BArray200.t,
                                  e:BArray200.t) : W64.t * W64.t * W64.t *
                                                   W64.t * W64.t * W64.t *
                                                   W64.t * W64.t * W64.t *
                                                   W64.t * BArray200.t *
                                                   BArray200.t = {
    var cnt:W64.t;
    var rcx:W64.t;
    var rdx:W64.t;
    var r9:W64.t;
    var r12:W64.t;
    var r14:W64.t;
    var rC:BArray192.t;
    rC <- witness;
    e <- (BArray200.set64 e 0 r11);
    e <- (BArray200.set64 e 1 rdi);
    cnt <- rax;
    e <- (BArray200.set64 e 2 rsi);
    rcx <- (BArray200.get64 a 15);
    rcx <- (rcx `^` r8);
    rax <- rdi;
    rax <- (rax `^` (BArray200.get64 a 5));
    rax <- (rax `^` rcx);
    rdx <- (BArray200.get64 a 16);
    rdx <- (rdx `^` rsi);
    rcx <- (BArray200.get64 a 11);
    rsi <- (BArray200.get64 a 6);
    rcx <- (rcx `^` rsi);
    rcx <- (rcx `^` rdx);
    rdx <- (BArray200.get64 a 17);
    rdx <- (rdx `^` r15);
    r9 <- r13;
    r9 <- (r9 `^` (BArray200.get64 a 7));
    r9 <- (r9 `^` rdx);
    rdx <- r10;
    rdx <- (rdx `^` (BArray200.get64 a 23));
    r12 <- (BArray200.get64 a 13);
    r12 <- (r12 `^` (BArray200.get64 a 8));
    r12 <- (r12 `^` rdx);
    rdx <- r11;
    rdx <- (rdx `^` rbx);
    r14 <- (BArray200.get64 a 14);
    r14 <- (r14 `^` (BArray200.get64 a 9));
    r14 <- (r14 `^` rdx);
    rax <- (rax `^` rbp);
    rcx <- (rcx `^` (BArray200.get64 a 1));
    r9 <- (r9 `^` (BArray200.get64 a 2));
    rdi <- (BArray200.get64 a 3);
    r12 <- (r12 `^` rdi);
    r14 <- (r14 `^` (BArray200.get64 a 4));
    rdx <- (RORX_64 r12 (W8.of_int 63));
    rdx <- (rdx `^` rcx);
    e <- (BArray200.set64 e 10 rdx);
    r11 <- (RORX_64 rcx (W8.of_int 63));
    r11 <- (r11 `^` r14);
    e <- (BArray200.set64 e 9 r11);
    rcx <- (RORX_64 r14 (W8.of_int 63));
    rcx <- (rcx `^` r9);
    r9 <- (RORX_64 r9 (W8.of_int 63));
    r9 <- (r9 `^` rax);
    rax <- (RORX_64 rax (W8.of_int 63));
    rax <- (rax `^` r12);
    rbp <- (rbp `^` r11);
    rsi <- (rsi `^` r9);
    r11 <- r9;
    r9 <- (RORX_64 rsi (W8.of_int 20));
    r13 <- (r13 `^` rdx);
    r14 <- (RORX_64 r13 (W8.of_int 21));
    r10 <- (r10 `^` rcx);
    r10 <- (RORX_64 r10 (W8.of_int 43));
    rbx <- (rbx `^` rax);
    rbx <- (RORX_64 rbx (W8.of_int 50));
    rsi <- ((invw rbx) `&` rbp);
    rsi <- (rsi `^` r10);
    a <- (BArray200.set64 a 6 rsi);
    rsi <- ((invw r14) `&` r10);
    r10 <- ((invw r10) `&` rbx);
    r10 <- (r10 `^` r14);
    e <- (BArray200.set64 e 8 r10);
    r12 <- ((invw r9) `&` r14);
    rC <- kECCAK1600_RC;
    r14 <- cnt;
    r12 <- (r12 `^` (BArray192.get64 rC (W64.to_uint r14)));
    r12 <- (r12 `^` rbp);
    rsi <- (rsi `^` r9);
    e <- (BArray200.set64 e 6 rsi);
    r9 <- ((invw rbp) `&` r9);
    r9 <- (r9 `^` rbx);
    e <- (BArray200.set64 e 7 r9);
    rdi <- (rdi `^` rcx);
    rdx <- rcx;
    r9 <- (RORX_64 rdi (W8.of_int 36));
    rsi <- (BArray200.get64 a 9);
    rsi <- (rsi `^` rax);
    r10 <- (RORX_64 rsi (W8.of_int 44));
    rsi <- (BArray200.get64 e 1);
    r13 <- (BArray200.get64 e 9);
    rsi <- (rsi `^` r13);
    rsi <- (RORX_64 rsi (W8.of_int 61));
    rdi <- (BArray200.get64 a 16);
    rcx <- r11;
    rdi <- (rdi `^` r11);
    rdi <- (RORX_64 rdi (W8.of_int 19));
    rbp <- (BArray200.get64 e 10);
    r15 <- (r15 `^` rbp);
    rbx <- (RORX_64 r15 (W8.of_int 3));
    r15 <- ((invw rbx) `&` r9);
    r15 <- (r15 `^` rdi);
    e <- (BArray200.set64 e 1 r15);
    r15 <- ((invw rsi) `&` rdi);
    rdi <- ((invw rdi) `&` rbx);
    rdi <- (rdi `^` rsi);
    e <- (BArray200.set64 e 5 rdi);
    rsi <- ((invw r10) `&` rsi);
    rsi <- (rsi `^` r9);
    a <- (BArray200.set64 a 16 rsi);
    r15 <- (r15 `^` r10);
    a <- (BArray200.set64 a 3 r15);
    rsi <- ((invw r9) `&` r10);
    rsi <- (rsi `^` rbx);
    a <- (BArray200.set64 a 9 rsi);
    rsi <- (BArray200.get64 a 1);
    rsi <- (rsi `^` r11);
    rsi <- (RORX_64 rsi (W8.of_int 63));
    rdi <- (BArray200.get64 a 7);
    rdi <- (rdi `^` rbp);
    rdi <- (RORX_64 rdi (W8.of_int 58));
    r9 <- (BArray200.get64 a 13);
    r9 <- (r9 `^` rdx);
    r9 <- (RORX_64 r9 (W8.of_int 39));
    r10 <- (BArray200.get64 e 0);
    r10 <- (r10 `^` rax);
    r10 <- (RORX_64 r10 (W8.of_int 56));
    r14 <- r13;
    r8 <- (r8 `^` r13);
    r8 <- (RORX_64 r8 (W8.of_int 46));
    r11 <- ((invw r8) `&` rsi);
    r11 <- (r11 `^` r10);
    a <- (BArray200.set64 a 13 r11);
    r11 <- ((invw r9) `&` r10);
    r13 <- ((invw r10) `&` r8);
    r13 <- (r13 `^` r9);
    r9 <- ((invw rdi) `&` r9);
    r9 <- (r9 `^` rsi);
    a <- (BArray200.set64 a 7 r9);
    r11 <- (r11 `^` rdi);
    e <- (BArray200.set64 e 4 r11);
    rsi <- ((invw rsi) `&` rdi);
    rsi <- (rsi `^` r8);
    e <- (BArray200.set64 e 0 rsi);
    rsi <- (BArray200.get64 a 4);
    rsi <- (rsi `^` rax);
    rsi <- (RORX_64 rsi (W8.of_int 37));
    rdi <- (BArray200.get64 a 5);
    rdi <- (rdi `^` r14);
    rdi <- (RORX_64 rdi (W8.of_int 28));
    r8 <- (BArray200.get64 a 11);
    r8 <- (r8 `^` rcx);
    r8 <- (RORX_64 r8 (W8.of_int 54));
    r9 <- (BArray200.get64 a 17);
    r9 <- (r9 `^` rbp);
    r11 <- (RORX_64 r9 (W8.of_int 49));
    r9 <- (BArray200.get64 a 23);
    r9 <- (r9 `^` rdx);
    rbx <- (RORX_64 r9 (W8.of_int 8));
    r10 <- ((invw rbx) `&` rsi);
    r10 <- (r10 `^` r11);
    r15 <- ((invw r8) `&` r11);
    r11 <- ((invw r11) `&` rbx);
    r11 <- (r11 `^` r8);
    a <- (BArray200.set64 a 17 r11);
    r8 <- ((invw rdi) `&` r8);
    r8 <- (r8 `^` rsi);
    a <- (BArray200.set64 a 23 r8);
    r15 <- (r15 `^` rdi);
    a <- (BArray200.set64 a 5 r15);
    rsi <- ((invw rsi) `&` rdi);
    rsi <- (rsi `^` rbx);
    a <- (BArray200.set64 a 11 rsi);
    rsi <- rbp;
    rsi <- (rsi `^` (BArray200.get64 a 2));
    rdx <- (rdx `^` (BArray200.get64 a 8));
    rax <- (rax `^` (BArray200.get64 a 14));
    rdi <- r14;
    rdi <- (rdi `^` (BArray200.get64 a 15));
    rcx <- (rcx `^` (BArray200.get64 e 2));
    rsi <- (RORX_64 rsi (W8.of_int 2));
    rdx <- (RORX_64 rdx (W8.of_int 9));
    rax <- (RORX_64 rax (W8.of_int 25));
    rdi <- (RORX_64 rdi (W8.of_int 23));
    rcx <- (RORX_64 rcx (W8.of_int 62));
    r9 <- ((invw rcx) `&` rsi);
    r9 <- (r9 `^` rdi);
    a <- (BArray200.set64 a 15 r9);
    r14 <- ((invw rax) `&` rdi);
    r11 <- ((invw rdi) `&` rcx);
    r11 <- (r11 `^` rax);
    rax <- ((invw rdx) `&` rax);
    rax <- (rax `^` rsi);
    rbp <- rax;
    a <- (BArray200.set64 a 14 rax);
    r14 <- (r14 `^` rdx);
    e <- (BArray200.set64 e 2 r14);
    rdi <- ((invw rsi) `&` rdx);
    rdi <- (rdi `^` rcx);
    rax <- r8;
    rax <- (rax `^` (BArray200.get64 a 7));
    rsi <- (BArray200.get64 a 16);
    rsi <- (rsi `^` rbp);
    rsi <- (rsi `^` rax);
    rbp <- (BArray200.get64 a 3);
    rax <- rbp;
    rax <- (rax `^` (BArray200.get64 e 6));
    rdx <- r15;
    rdx <- (rdx `^` (BArray200.get64 e 4));
    rdx <- (rdx `^` rax);
    rax <- (BArray200.get64 e 5);
    rax <- (rax `^` (BArray200.get64 a 17));
    r8 <- r11;
    r8 <- (r8 `^` (BArray200.get64 e 8));
    r8 <- (r8 `^` rax);
    rbx <- (BArray200.get64 a 13);
    rbx <- (rbx `^` (BArray200.get64 e 1));
    rcx <- r9;
    rcx <- (rcx `^` (BArray200.get64 a 6));
    rcx <- (rcx `^` rbx);
    rbx <- (BArray200.get64 e 7);
    rbx <- (rbx `^` rdi);
    rax <- (BArray200.get64 e 0);
    rax <- (rax `^` (BArray200.get64 a 9));
    rax <- (rax `^` rbx);
    rsi <- (rsi `^` r12);
    rdx <- (rdx `^` r14);
    r8 <- (r8 `^` r13);
    rcx <- (rcx `^` r10);
    r14 <- (BArray200.get64 a 11);
    rax <- (rax `^` r14);
    r15 <- (RORX_64 rcx (W8.of_int 63));
    r15 <- (r15 `^` rdx);
    rbx <- (RORX_64 rdx (W8.of_int 63));
    rbx <- (rbx `^` rax);
    r9 <- (RORX_64 rax (W8.of_int 63));
    r9 <- (r9 `^` r8);
    r8 <- (RORX_64 r8 (W8.of_int 63));
    r8 <- (r8 `^` rsi);
    rdx <- (RORX_64 rsi (W8.of_int 63));
    rdx <- (rdx `^` rcx);
    r12 <- (r12 `^` rbx);
    rbp <- (rbp `^` r8);
    rax <- (RORX_64 rbp (W8.of_int 20));
    r13 <- (r13 `^` r15);
    rcx <- (RORX_64 r13 (W8.of_int 21));
    r10 <- (r10 `^` r9);
    rsi <- (RORX_64 r10 (W8.of_int 43));
    rdi <- (rdi `^` rdx);
    rdi <- (RORX_64 rdi (W8.of_int 50));
    r10 <- ((invw rdi) `&` r12);
    r10 <- (r10 `^` rsi);
    a <- (BArray200.set64 a 3 r10);
    r10 <- ((invw rcx) `&` rsi);
    rsi <- ((invw rsi) `&` rdi);
    rsi <- (rsi `^` rcx);
    a <- (BArray200.set64 a 2 rsi);
    rbp <- ((invw rax) `&` rcx);
    rcx <- cnt;
    rC <- kECCAK1600_RC;
    rbp <-
    (rbp `^` (BArray192.get64 rC (W64.to_uint (rcx + (W64.of_int 1)))));
    rbp <- (rbp `^` r12);
    e <- (BArray200.set64 e 9 rbp);
    r10 <- (r10 `^` rax);
    a <- (BArray200.set64 a 1 r10);
    rax <- ((invw r12) `&` rax);
    rax <- (rax `^` rdi);
    a <- (BArray200.set64 a 4 rax);
    rax <- (BArray200.get64 a 6);
    rax <- (rax `^` r9);
    rax <- (RORX_64 rax (W8.of_int 36));
    rcx <- (BArray200.get64 a 9);
    rcx <- (rcx `^` rdx);
    rcx <- (RORX_64 rcx (W8.of_int 44));
    rsi <- (BArray200.get64 a 7);
    rsi <- (rsi `^` rbx);
    rsi <- (RORX_64 rsi (W8.of_int 61));
    rdi <- (BArray200.get64 a 5);
    rdi <- (rdi `^` r8);
    rdi <- (RORX_64 rdi (W8.of_int 19));
    r11 <- (r11 `^` r15);
    r10 <- (RORX_64 r11 (W8.of_int 3));
    r11 <- ((invw r10) `&` rax);
    r11 <- (r11 `^` rdi);
    a <- (BArray200.set64 a 8 r11);
    r11 <- ((invw rsi) `&` rdi);
    rdi <- ((invw rdi) `&` r10);
    rdi <- (rdi `^` rsi);
    a <- (BArray200.set64 a 7 rdi);
    rsi <- ((invw rcx) `&` rsi);
    rsi <- (rsi `^` rax);
    a <- (BArray200.set64 a 5 rsi);
    r11 <- (r11 `^` rcx);
    a <- (BArray200.set64 a 6 r11);
    rax <- ((invw rax) `&` rcx);
    rax <- (rax `^` r10);
    a <- (BArray200.set64 a 9 rax);
    rax <- (BArray200.get64 e 6);
    rax <- (rax `^` r8);
    rax <- (RORX_64 rax (W8.of_int 63));
    rcx <- (BArray200.get64 e 5);
    rcx <- (rcx `^` r15);
    rcx <- (RORX_64 rcx (W8.of_int 58));
    rsi <- (BArray200.get64 a 13);
    rsi <- (rsi `^` r9);
    rsi <- (RORX_64 rsi (W8.of_int 39));
    rdi <- r14;
    rdi <- (rdi `^` rdx);
    rdi <- (RORX_64 rdi (W8.of_int 56));
    r10 <- (BArray200.get64 a 14);
    r10 <- (r10 `^` rbx);
    r10 <- (RORX_64 r10 (W8.of_int 46));
    r11 <- ((invw r10) `&` rax);
    r11 <- (r11 `^` rdi);
    a <- (BArray200.set64 a 13 r11);
    r11 <- ((invw rsi) `&` rdi);
    r13 <- ((invw rdi) `&` r10);
    r13 <- (r13 `^` rsi);
    rdi <- ((invw rcx) `&` rsi);
    rdi <- (rdi `^` rax);
    r11 <- (r11 `^` rcx);
    a <- (BArray200.set64 a 11 r11);
    rax <- ((invw rax) `&` rcx);
    rax <- (rax `^` r10);
    a <- (BArray200.set64 a 14 rax);
    rax <- (BArray200.get64 e 7);
    rax <- (rax `^` rdx);
    rax <- (RORX_64 rax (W8.of_int 37));
    rcx <- (BArray200.get64 a 16);
    rcx <- (rcx `^` rbx);
    rcx <- (RORX_64 rcx (W8.of_int 28));
    rsi <- (BArray200.get64 e 4);
    rsi <- (rsi `^` r8);
    r11 <- (RORX_64 rsi (W8.of_int 54));
    rsi <- (BArray200.get64 a 17);
    rsi <- (rsi `^` r15);
    r14 <- (RORX_64 rsi (W8.of_int 49));
    rsi <- (BArray200.get64 a 15);
    rsi <- (rsi `^` r9);
    r12 <- (RORX_64 rsi (W8.of_int 8));
    r10 <- ((invw r12) `&` rax);
    r10 <- (r10 `^` r14);
    rsi <- ((invw r11) `&` r14);
    r14 <- ((invw r14) `&` r12);
    r14 <- (r14 `^` r11);
    a <- (BArray200.set64 a 17 r14);
    r11 <- ((invw rcx) `&` r11);
    r11 <- (r11 `^` rax);
    a <- (BArray200.set64 a 15 r11);
    rsi <- (rsi `^` rcx);
    a <- (BArray200.set64 a 16 rsi);
    r11 <- ((invw rax) `&` rcx);
    r11 <- (r11 `^` r12);
    r15 <- (r15 `^` (BArray200.get64 e 8));
    r9 <- (r9 `^` (BArray200.get64 e 1));
    rdx <- (rdx `^` (BArray200.get64 e 0));
    rbx <- (rbx `^` (BArray200.get64 a 23));
    r8 <- (r8 `^` (BArray200.get64 e 2));
    rax <- (RORX_64 r15 (W8.of_int 2));
    rcx <- (RORX_64 r9 (W8.of_int 9));
    rdx <- (RORX_64 rdx (W8.of_int 25));
    r9 <- (RORX_64 rbx (W8.of_int 23));
    r14 <- (RORX_64 r8 (W8.of_int 62));
    r8 <- ((invw r14) `&` rax);
    r8 <- (r8 `^` r9);
    a <- (BArray200.set64 a 23 r8);
    rsi <- ((invw rdx) `&` r9);
    r15 <- ((invw r9) `&` r14);
    r15 <- (r15 `^` rdx);
    r8 <- ((invw rcx) `&` rdx);
    r8 <- (r8 `^` rax);
    rsi <- (rsi `^` rcx);
    rbx <- ((invw rax) `&` rcx);
    rbx <- (rbx `^` r14);
    rcx <- cnt;
    rcx <- (rcx + (W64.of_int 2));
    rax <- rcx;
    rbp <- (BArray200.get64 e 9);
    return (rax, rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx, a, e);
  }
  proc read_regs_opt (a:BArray200.t) : W64.t * W64.t * W64.t * W64.t *
                                       W64.t * W64.t * W64.t * W64.t * W64.t = {
    var rbp:W64.t;
    var rdi:W64.t;
    var r13:W64.t;
    var r10:W64.t;
    var r11:W64.t;
    var r8:W64.t;
    var rsi:W64.t;
    var r15:W64.t;
    var rbx:W64.t;
    rbp <- (BArray200.get64 a 0);
    rdi <- (BArray200.get64 a 10);
    r13 <- (BArray200.get64 a 12);
    r10 <- (BArray200.get64 a 18);
    r11 <- (BArray200.get64 a 19);
    r8 <- (BArray200.get64 a 20);
    rsi <- (BArray200.get64 a 21);
    r15 <- (BArray200.get64 a 22);
    rbx <- (BArray200.get64 a 24);
    return (rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx);
  }
  proc store_regs_opt (a:BArray200.t, rbp:W64.t, rdi:W64.t, r13:W64.t,
                       r10:W64.t, r11:W64.t, r8:W64.t, rsi:W64.t, r15:W64.t,
                       rbx:W64.t) : BArray200.t = {
    
    a <- (BArray200.set64 a 0 rbp);
    a <- (BArray200.set64 a 10 rdi);
    a <- (BArray200.set64 a 12 r13);
    a <- (BArray200.set64 a 18 r10);
    a <- (BArray200.set64 a 19 r11);
    a <- (BArray200.set64 a 20 r8);
    a <- (BArray200.set64 a 21 rsi);
    a <- (BArray200.set64 a 22 r15);
    a <- (BArray200.set64 a 24 rbx);
    return a;
  }
  proc __keccakf1600_opt (a:BArray200.t) : BArray200.t = {
    var rbp:W64.t;
    var rdi:W64.t;
    var r13:W64.t;
    var r10:W64.t;
    var r11:W64.t;
    var r8:W64.t;
    var rsi:W64.t;
    var r15:W64.t;
    var rbx:W64.t;
    var rax:W64.t;
    var e:BArray200.t;
    e <- witness;
    (rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx) <@ read_regs_opt (a);
    rax <- (W64.of_int 0);
    (rax, rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx, a, e) <@ keccakf1600_opt_loop_body (
    rax, rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx, a, e);
    while ((rax \ult (W64.of_int 24))) {
      (rax, rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx, a, e) <@ keccakf1600_opt_loop_body (
      rax, rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx, a, e);
    }
    a <@ store_regs_opt (a, rbp, rdi, r13, r10, r11, r8, rsi, r15, rbx);
    return a;
  }
  proc _keccakf1600_opt (a:BArray200.t) : BArray200.t = {
    
    a <@ __keccakf1600_opt (a);
    return a;
  }
  proc __keccakf1600_pround_avx2 (state:BArray224.t) : BArray224.t = {
    var c00:W256.t;
    var c14:W256.t;
    var t2:W256.t;
    var t4:W256.t;
    var t0:W256.t;
    var t1:W256.t;
    var d14:W256.t;
    var d00:W256.t;
    var t3:W256.t;
    var t5:W256.t;
    var t6:W256.t;
    var t7:W256.t;
    var t8:W256.t;
    c00 <-
    (VPSHUFD_256 (BArray224.get256 state 2)
    (W8.of_int
    ((2 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((3 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 1))))))));
    c14 <- ((BArray224.get256 state 5) `^` (BArray224.get256 state 3));
    t2 <- ((BArray224.get256 state 4) `^` (BArray224.get256 state 6));
    c14 <- (c14 `^` (BArray224.get256 state 1));
    c14 <- (c14 `^` t2);
    t4 <-
    (VPERMQ c14
    (W8.of_int
    ((3 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((0 %% (2 ^ 2)) + ((2 ^ 2) * ((1 %% (2 ^ 2)) + ((2 ^ 2) * 2))))))));
    c00 <- (c00 `^` (BArray224.get256 state 2));
    t0 <-
    (VPERMQ c00
    (W8.of_int
    ((2 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((3 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 1))))))));
    t1 <- (c14 \vshr64u256 (W128.of_int 63));
    t2 <- (c14 \vadd64u256 c14);
    t1 <- (t1 `|` t2);
    d14 <-
    (VPERMQ t1
    (W8.of_int
    ((1 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((2 %% (2 ^ 2)) + ((2 ^ 2) * ((3 %% (2 ^ 2)) + ((2 ^ 2) * 0))))))));
    d00 <- (t1 `^` t4);
    d00 <-
    (VPERMQ d00
    (W8.of_int
    ((0 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((0 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 0))))))));
    c00 <- (c00 `^` (BArray224.get256 state 0));
    c00 <- (c00 `^` t0);
    t0 <- (c00 \vshr64u256 (W128.of_int 63));
    t1 <- (c00 \vadd64u256 c00);
    t1 <- (t1 `|` t0);
    state <- (BArray224.set256 state 2 ((BArray224.get256 state 2) `^` d00));
    state <- (BArray224.set256 state 0 ((BArray224.get256 state 0) `^` d00));
    d14 <-
    (VPBLEND_8u32 d14 t1
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t4 <-
    (VPBLEND_8u32 t4 c00
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    d14 <- (d14 `^` t4);
    t3 <-
    (VPSLLV_4u64 (BArray224.get256 state 2)
    (BArray192.get256 kECCAK_RHOTATES_LEFT 0));
    state <-
    (BArray224.set256 state 2
    (VPSRLV_4u64 (BArray224.get256 state 2)
    (BArray192.get256 kECCAK_RHOTATES_RIGHT 0)));
    state <- (BArray224.set256 state 2 ((BArray224.get256 state 2) `|` t3));
    state <- (BArray224.set256 state 3 ((BArray224.get256 state 3) `^` d14));
    t4 <-
    (VPSLLV_4u64 (BArray224.get256 state 3)
    (BArray192.get256 kECCAK_RHOTATES_LEFT 2));
    state <-
    (BArray224.set256 state 3
    (VPSRLV_4u64 (BArray224.get256 state 3)
    (BArray192.get256 kECCAK_RHOTATES_RIGHT 2)));
    state <- (BArray224.set256 state 3 ((BArray224.get256 state 3) `|` t4));
    state <- (BArray224.set256 state 4 ((BArray224.get256 state 4) `^` d14));
    t5 <-
    (VPSLLV_4u64 (BArray224.get256 state 4)
    (BArray192.get256 kECCAK_RHOTATES_LEFT 3));
    state <-
    (BArray224.set256 state 4
    (VPSRLV_4u64 (BArray224.get256 state 4)
    (BArray192.get256 kECCAK_RHOTATES_RIGHT 3)));
    state <- (BArray224.set256 state 4 ((BArray224.get256 state 4) `|` t5));
    state <- (BArray224.set256 state 5 ((BArray224.get256 state 5) `^` d14));
    t6 <-
    (VPSLLV_4u64 (BArray224.get256 state 5)
    (BArray192.get256 kECCAK_RHOTATES_LEFT 4));
    state <-
    (BArray224.set256 state 5
    (VPSRLV_4u64 (BArray224.get256 state 5)
    (BArray192.get256 kECCAK_RHOTATES_RIGHT 4)));
    state <- (BArray224.set256 state 5 ((BArray224.get256 state 5) `|` t6));
    state <- (BArray224.set256 state 6 ((BArray224.get256 state 6) `^` d14));
    t3 <-
    (VPERMQ (BArray224.get256 state 2)
    (W8.of_int
    ((1 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((3 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 2))))))));
    t4 <-
    (VPERMQ (BArray224.get256 state 3)
    (W8.of_int
    ((1 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((3 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 2))))))));
    t7 <-
    (VPSLLV_4u64 (BArray224.get256 state 6)
    (BArray192.get256 kECCAK_RHOTATES_LEFT 5));
    t1 <-
    (VPSRLV_4u64 (BArray224.get256 state 6)
    (BArray192.get256 kECCAK_RHOTATES_RIGHT 5));
    t1 <- (t1 `|` t7);
    state <- (BArray224.set256 state 1 ((BArray224.get256 state 1) `^` d14));
    t5 <-
    (VPERMQ (BArray224.get256 state 4)
    (W8.of_int
    ((3 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((2 %% (2 ^ 2)) + ((2 ^ 2) * ((1 %% (2 ^ 2)) + ((2 ^ 2) * 0))))))));
    t6 <-
    (VPERMQ (BArray224.get256 state 5)
    (W8.of_int
    ((2 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((0 %% (2 ^ 2)) + ((2 ^ 2) * ((3 %% (2 ^ 2)) + ((2 ^ 2) * 1))))))));
    t8 <-
    (VPSLLV_4u64 (BArray224.get256 state 1)
    (BArray192.get256 kECCAK_RHOTATES_LEFT 1));
    t2 <-
    (VPSRLV_4u64 (BArray224.get256 state 1)
    (BArray192.get256 kECCAK_RHOTATES_RIGHT 1));
    t2 <- (t2 `|` t8);
    t7 <- (VPSRLDQ_256 t1 (W8.of_int 8));
    t0 <- ((invw t1) `&` t7);
    state <-
    (BArray224.set256 state 3
    (VPBLEND_8u32 t2 t6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t8 <-
    (VPBLEND_8u32 t4 t2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 5
    (VPBLEND_8u32 t3 t4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t2 t3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 3
    (VPBLEND_8u32 (BArray224.get256 state 3) t4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t8 <-
    (VPBLEND_8u32 t8 t5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 5
    (VPBLEND_8u32 (BArray224.get256 state 5) t2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t7 t6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 3
    (VPBLEND_8u32 (BArray224.get256 state 3) t5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    t8 <-
    (VPBLEND_8u32 t8 t6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 5
    (VPBLEND_8u32 (BArray224.get256 state 5) t6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t7 t4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 3 ((invw (BArray224.get256 state 3)) `&` t8));
    state <-
    (BArray224.set256 state 5 ((invw (BArray224.get256 state 5)) `&` t7));
    state <-
    (BArray224.set256 state 6
    (VPBLEND_8u32 t5 t2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t8 <-
    (VPBLEND_8u32 t3 t5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <- (BArray224.set256 state 3 ((BArray224.get256 state 3) `^` t3));
    state <-
    (BArray224.set256 state 6
    (VPBLEND_8u32 (BArray224.get256 state 6) t3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t8 <-
    (VPBLEND_8u32 t8 t4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <- (BArray224.set256 state 5 ((BArray224.get256 state 5) `^` t5));
    state <-
    (BArray224.set256 state 6
    (VPBLEND_8u32 (BArray224.get256 state 6) t4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    t8 <-
    (VPBLEND_8u32 t8 t2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 6 ((invw (BArray224.get256 state 6)) `&` t8));
    state <- (BArray224.set256 state 6 ((BArray224.get256 state 6) `^` t6));
    state <-
    (BArray224.set256 state 4
    (VPERMQ t1
    (W8.of_int
    ((2 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((3 %% (2 ^ 2)) + ((2 ^ 2) * ((1 %% (2 ^ 2)) + ((2 ^ 2) * 0)))))))));
    t8 <-
    (VPBLEND_8u32 (BArray224.get256 state 4) (BArray224.get256 state 0)
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 1
    (VPERMQ t1
    (W8.of_int
    ((1 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((2 %% (2 ^ 2)) + ((2 ^ 2) * ((3 %% (2 ^ 2)) + ((2 ^ 2) * 0)))))))));
    state <-
    (BArray224.set256 state 1
    (VPBLEND_8u32 (BArray224.get256 state 1) (BArray224.get256 state 0)
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    state <-
    (BArray224.set256 state 1 ((invw (BArray224.get256 state 1)) `&` t8));
    state <-
    (BArray224.set256 state 2
    (VPBLEND_8u32 t4 t5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t6 t4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 2
    (VPBLEND_8u32 (BArray224.get256 state 2) t6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t7 t3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 2
    (VPBLEND_8u32 (BArray224.get256 state 2) t3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t7 t5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 2 ((invw (BArray224.get256 state 2)) `&` t7));
    state <- (BArray224.set256 state 2 ((BArray224.get256 state 2) `^` t2));
    t0 <-
    (VPERMQ t0
    (W8.of_int
    ((0 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((0 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 0))))))));
    state <-
    (BArray224.set256 state 3
    (VPERMQ (BArray224.get256 state 3)
    (W8.of_int
    ((3 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((2 %% (2 ^ 2)) + ((2 ^ 2) * ((1 %% (2 ^ 2)) + ((2 ^ 2) * 0)))))))));
    state <-
    (BArray224.set256 state 5
    (VPERMQ (BArray224.get256 state 5)
    (W8.of_int
    ((1 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((3 %% (2 ^ 2)) + ((2 ^ 2) * ((0 %% (2 ^ 2)) + ((2 ^ 2) * 2)))))))));
    state <-
    (BArray224.set256 state 6
    (VPERMQ (BArray224.get256 state 6)
    (W8.of_int
    ((2 %% (2 ^ 2)) +
    ((2 ^ 2) *
    ((0 %% (2 ^ 2)) + ((2 ^ 2) * ((3 %% (2 ^ 2)) + ((2 ^ 2) * 1)))))))));
    state <-
    (BArray224.set256 state 4
    (VPBLEND_8u32 t6 t3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t5 t6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 4
    (VPBLEND_8u32 (BArray224.get256 state 4) t5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t7 t2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((0 %% (2 ^ 1)) + ((2 ^ 1) * 0))))))))))))))
    ));
    state <-
    (BArray224.set256 state 4
    (VPBLEND_8u32 (BArray224.get256 state 4) t2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    t7 <-
    (VPBLEND_8u32 t7 t3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 4 ((invw (BArray224.get256 state 4)) `&` t7));
    state <- (BArray224.set256 state 0 ((BArray224.get256 state 0) `^` t0));
    state <- (BArray224.set256 state 1 ((BArray224.get256 state 1) `^` t1));
    state <- (BArray224.set256 state 4 ((BArray224.get256 state 4) `^` t4));
    return state;
  }
  proc __keccakf1600_avx2 (state:BArray224.t) : BArray224.t = {
    var round_constants:BArray192.t;
    var rc:W256.t;
    var r:int;
    round_constants <- witness;
    round_constants <- kECCAK1600_RC;
    r <- 0;
    state <@ __keccakf1600_pround_avx2 (state);
    rc <- (VPBROADCAST_4u64 (BArray192.get64 round_constants r));
    state <- (BArray224.set256 state 0 ((BArray224.get256 state 0) `^` rc));
    r <- (r + 1);
    while ((r < 24)) {
      state <@ __keccakf1600_pround_avx2 (state);
      rc <- (VPBROADCAST_4u64 (BArray192.get64 round_constants r));
      state <-
      (BArray224.set256 state 0 ((BArray224.get256 state 0) `^` rc));
      r <- (r + 1);
    }
    return state;
  }
  proc _keccakf1600_avx2 (state:BArray224.t) : BArray224.t = {
    
    state <@ __keccakf1600_avx2 (state);
    return state;
  }
  proc __stavx2_pack (st:BArray200.t) : BArray224.t = {
    var state:BArray224.t;
    var t128_1:W128.t;
    var t128_0:W128.t;
    var r:W64.t;
    var t256_0:W256.t;
    var t256_1:W256.t;
    var t256_2:W256.t;
    state <- witness;
    state <-
    (BArray224.set256 state 0
    (VPBROADCAST_4u64 (BArray200.get64d st (8 * 0))));
    state <- (BArray224.set256 state 1 (BArray200.get256d st (1 * 8)));
    t128_1 <- (VMOV_64 (BArray200.get64 st 5));
    state <- (BArray224.set256 state 3 (BArray200.get256d st (6 * 8)));
    t128_0 <- (VMOV_64 (BArray200.get64 st 10));
    state <- (BArray224.set256 state 4 (BArray200.get256d st (11 * 8)));
    r <- (BArray200.get64 st 15);
    t128_1 <- (VPINSR_2u64 t128_1 r (W8.of_int 1));
    state <- (BArray224.set256 state 5 (BArray200.get256d st (16 * 8)));
    r <- (BArray200.get64 st 20);
    t128_0 <- (VPINSR_2u64 t128_0 r (W8.of_int 1));
    t256_0 <- (zeroextu256 t128_0);
    t256_0 <- (VINSERTI128 t256_0 t128_1 (W8.of_int 1));
    state <- (BArray224.set256 state 2 t256_0);
    state <- (BArray224.set256 state 6 (BArray200.get256d st (21 * 8)));
    t256_0 <-
    (VPBLEND_8u32 (BArray224.get256 state 3) (BArray224.get256 state 5)
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_1 <-
    (VPBLEND_8u32 (BArray224.get256 state 6) (BArray224.get256 state 4)
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_2 <-
    (VPBLEND_8u32 (BArray224.get256 state 4) (BArray224.get256 state 3)
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 3
    (VPBLEND_8u32 t256_0 t256_1
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    state <-
    (BArray224.set256 state 4
    (VPBLEND_8u32 t256_1 t256_0
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    t256_0 <-
    (VPBLEND_8u32 (BArray224.get256 state 5) (BArray224.get256 state 6)
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    state <-
    (BArray224.set256 state 5
    (VPBLEND_8u32 t256_0 t256_2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    state <-
    (BArray224.set256 state 6
    (VPBLEND_8u32 t256_2 t256_0
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    )));
    return state;
  }
  proc __stavx2_unpack (st:BArray200.t, state:BArray224.t) : BArray200.t = {
    var t256_0:W256.t;
    var t256_1:W256.t;
    var t256_2:W256.t;
    var t256_3:W256.t;
    var t256_4:W256.t;
    st <-
    (BArray200.set128d st (0 * 8) (truncateu128 (BArray224.get256 state 0)));
    st <- (BArray200.set256d st (3 * 8) (BArray224.get256 state 2));
    st <- (BArray200.set256d st (1 * 8) (BArray224.get256 state 1));
    t256_0 <-
    (VPBLEND_8u32 (BArray224.get256 state 3) (BArray224.get256 state 4)
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_1 <-
    (VPBLEND_8u32 (BArray224.get256 state 4) (BArray224.get256 state 3)
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_2 <-
    (VPBLEND_8u32 (BArray224.get256 state 5) (BArray224.get256 state 6)
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_3 <-
    (VPBLEND_8u32 (BArray224.get256 state 6) (BArray224.get256 state 5)
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_4 <-
    (VPBLEND_8u32 t256_0 t256_3
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st <- (BArray200.set256d st (6 * 8) t256_4);
    st <-
    (BArray200.set128d st (10 * 8) (truncateu128 (BArray224.get256 state 2)));
    st <- (BArray200.set256d st (12 * 8) (BArray224.get256 state 2));
    t256_4 <-
    (VPBLEND_8u32 t256_3 t256_1
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st <- (BArray200.set256d st (11 * 8) t256_4);
    st <-
    (BArray200.set128d st (19 * 8) (truncateu128 (BArray224.get256 state 2)));
    t256_4 <-
    (VPBLEND_8u32 t256_2 t256_0
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st <- (BArray200.set256d st (16 * 8) t256_4);
    t256_4 <-
    (VPBLEND_8u32 t256_1 t256_2
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st <- (BArray200.set256d st (21 * 8) t256_4);
    return st;
  }
  proc _keccakf1600_st25_avx2 (st25:BArray200.t) : BArray200.t = {
    var state:BArray224.t;
    state <- witness;
    state <@ __stavx2_pack (st25);
    state <@ __keccakf1600_avx2 (state);
    st25 <@ __stavx2_unpack (st25, state);
    return st25;
  }
  proc _keccakf1600 (a:BArray200.t) : BArray200.t = {
    var kECCAK_F:int;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    if ((kECCAK_F = 2)) {
      a <@ _keccakf1600_opt (a);
    } else {
      if ((kECCAK_F = 1)) {
        a <@ _keccakf1600_basic (a);
      } else {
        if ((kECCAK_F = 3)) {
          a <@ _keccakf1600_st25_avx2 (a);
        } else {
          a <@ _keccakf1600_ref (a);
        }
      }
    }
    return a;
  }
  proc _keccakf1600_ (a:BArray200.t) : BArray200.t = {
    
    a <- a;
    a <@ _keccakf1600 (a);
    a <- a;
    return a;
  }
  proc __state_init (st:BArray200.t) : BArray200.t = {
    var hAS_AVX2:bool;
    var z64:W64.t;
    var z256:W256.t;
    var i:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    if (hAS_AVX2) {
      z256 <- (set0_256);
      st <- (BArray200.set256 st 0 z256);
      st <- (BArray200.set256 st 1 z256);
      st <- (BArray200.set256 st 2 z256);
      st <- (BArray200.set256 st 3 z256);
      st <- (BArray200.set256 st 4 z256);
      st <- (BArray200.set256 st 5 z256);
      st <- (BArray200.set64 st 24 (W64.of_int 0));
    } else {
      z64 <- (W64.of_int 0);
      i <- 0;
      while ((i < 25)) {
        st <- (BArray200.set64 st i z64);
        i <- (i + 1);
      }
    }
    return st;
  }
  proc __addratebit (st:BArray200.t, _RATE8:int) : BArray200.t = {
    
    st <-
    (BArray200.set8d st (_RATE8 - 1)
    ((BArray200.get8d st (_RATE8 - 1)) `^` (W8.of_int 128)));
    return st;
  }
  proc __m_ilen_read_upto8_at (buf:int, lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W64.t = {
    var w:W64.t;
    var t16:W64.t;
    var t8:W64.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 8) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w <- (W64.of_int 0);
    } else {
      if ((8 <= lEN)) {
        w <- (loadW64 Glob.mem buf);
        w <@ __SHLQ (w, (aT - cUR));
        buf <- (buf + ((cUR + 8) - aT));
        lEN <- (lEN - ((cUR + 8) - aT));
        aT <- (cUR + 8);
      } else {
        if ((4 <= lEN)) {
          w <- (zeroextu64 (loadW32 Glob.mem buf));
          w <@ __SHLQ (w, (aT - cUR));
          buf <- (buf + (((cUR + 8) <= (aT + 4)) ? ((cUR + 8) - aT) : 4));
          lEN <- (lEN - (((cUR + 8) <= (aT + 4)) ? ((cUR + 8) - aT) : 4));
          aT <- (((cUR + 8) <= (aT + 4)) ? (cUR + 8) : (aT + 4));
        } else {
          w <- (W64.of_int 0);
        }
        if (((aT < (cUR + 8)) /\ (2 <= lEN))) {
          t16 <- (zeroextu64 (loadW16 Glob.mem buf));
          buf <- (buf + (((cUR + 8) <= (aT + 2)) ? ((cUR + 8) - aT) : 2));
          lEN <- (lEN - (((cUR + 8) <= (aT + 2)) ? ((cUR + 8) - aT) : 2));
          t16 <@ __SHLQ (t16, (aT - cUR));
          w <- (w `|` t16);
          aT <- (((cUR + 8) <= (aT + 2)) ? (cUR + 8) : (aT + 2));
        } else {
          
        }
        if (((aT < (cUR + 8)) /\ (1 <= lEN))) {
          t8 <- (zeroextu64 (loadW8 Glob.mem buf));
          buf <- (buf + 1);
          lEN <- (lEN - 1);
          t8 <@ __SHLQ (t8, (aT - cUR));
          w <- (w `|` t8);
          aT <- (aT + 1);
        } else {
          
        }
        if (((aT < (cUR + 8)) /\ (tRAIL <> 0))) {
          t8 <- (W64.of_int (tRAIL %% 256));
          t8 <- (t8 `<<` (W8.of_int (8 * (aT - cUR))));
          w <- (w `|` t8);
          aT <- (aT + 1);
          tRAIL <- 0;
        } else {
          
        }
      }
    }
    return (buf, lEN, tRAIL, aT, w);
  }
  proc __m_ilen_read_upto16_at (buf:int, lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W128.t = {
    var w:W128.t;
    var t64_0:W64.t;
    var t64_1:W64.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 16) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w <- (set0_128);
    } else {
      if ((16 <= lEN)) {
        w <- (loadW128 Glob.mem buf);
        w <@ __SHLDQ (w, (aT - cUR));
        buf <- (buf + (16 - (aT - cUR)));
        lEN <- (lEN - (16 - (aT - cUR)));
        aT <- (cUR + 16);
      } else {
        if (((cUR + 8) <= aT)) {
          w <- (set0_128);
          (buf, lEN, tRAIL, aT, t64_1) <@ __m_ilen_read_upto8_at (buf, 
          lEN, tRAIL, (cUR + 8), aT);
          w <- (VPINSR_2u64 w t64_1 (W8.of_int 1));
        } else {
          (buf, lEN, tRAIL, aT, t64_0) <@ __m_ilen_read_upto8_at (buf, 
          lEN, tRAIL, cUR, aT);
          w <- (VMOV_64 t64_0);
          (buf, lEN, tRAIL, aT, t64_1) <@ __m_ilen_read_upto8_at (buf, 
          lEN, tRAIL, (cUR + 8), aT);
          w <- (VPINSR_2u64 w t64_1 (W8.of_int 1));
        }
      }
    }
    return (buf, lEN, tRAIL, aT, w);
  }
  proc __m_ilen_read_upto32_at (buf:int, lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W256.t = {
    var w:W256.t;
    var t128_0:W128.t;
    var t128_1:W128.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 32) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w <- (set0_256);
    } else {
      if (((aT = cUR) /\ (32 <= lEN))) {
        w <- (loadW256 Glob.mem buf);
        buf <- (buf + 32);
        lEN <- (lEN - 32);
        aT <- (aT + 32);
      } else {
        if (((cUR + 16) <= aT)) {
          w <- (set0_256);
          (buf, lEN, tRAIL, aT, t128_1) <@ __m_ilen_read_upto16_at (buf, 
          lEN, tRAIL, (cUR + 16), aT);
          w <- (VINSERTI128 w t128_1 (W8.of_int 1));
        } else {
          (buf, lEN, tRAIL, aT, t128_0) <@ __m_ilen_read_upto16_at (buf, 
          lEN, tRAIL, cUR, aT);
          w <- (zeroextu256 t128_0);
          (buf, lEN, tRAIL, aT, t128_1) <@ __m_ilen_read_upto16_at (buf, 
          lEN, tRAIL, (cUR + 16), aT);
          w <- (VINSERTI128 w t128_1 (W8.of_int 1));
        }
      }
    }
    return (buf, lEN, tRAIL, aT, w);
  }
  proc __m_ilen_read_bcast_upto8_at (buf:int, lEN:int, tRAIL:int, cUR:int,
                                     aT:int) : int * int * int * int * W256.t = {
    var w256:W256.t;
    var w:W64.t;
    var t128:W128.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 8) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w256 <- (set0_256);
    } else {
      if ((8 <= lEN)) {
        w256 <- (VPBROADCAST_4u64 (loadW64 Glob.mem buf));
        w256 <@ __SHLQ_256 (w256, (aT - cUR));
        buf <- (buf + ((cUR + 8) - aT));
        lEN <- (lEN - ((cUR + 8) - aT));
        aT <- (cUR + 8);
      } else {
        (buf, lEN, tRAIL, aT, w) <@ __m_ilen_read_upto8_at (buf, lEN, 
        tRAIL, cUR, aT);
        t128 <- (VMOV_64 w);
        w256 <- (VPBROADCAST_4u64 (truncateu64 t128));
      }
    }
    return (buf, lEN, tRAIL, aT, w256);
  }
  proc __m_ilen_write_upto8 (buf:int, lEN:int, w:W64.t) : int * int = {
    
    if ((0 < lEN)) {
      if ((8 <= lEN)) {
        Glob.mem <- (storeW64 Glob.mem buf w);
        buf <- (buf + 8);
        lEN <- (lEN - 8);
      } else {
        if ((4 <= lEN)) {
          Glob.mem <- (storeW32 Glob.mem buf (truncateu32 w));
          w <- (w `>>` (W8.of_int 32));
          buf <- (buf + 4);
          lEN <- (lEN - 4);
        } else {
          
        }
        if ((2 <= lEN)) {
          Glob.mem <- (storeW16 Glob.mem buf (truncateu16 w));
          w <- (w `>>` (W8.of_int 16));
          buf <- (buf + 2);
          lEN <- (lEN - 2);
        } else {
          
        }
        if ((1 <= lEN)) {
          Glob.mem <- (storeW8 Glob.mem buf (truncateu8 w));
          buf <- (buf + 1);
          lEN <- (lEN - 1);
        } else {
          
        }
      }
    } else {
      
    }
    return (buf, lEN);
  }
  proc __m_ilen_write_upto16 (buf:int, lEN:int, w:W128.t) : int * int = {
    var t64:W64.t;
    if ((0 < lEN)) {
      if ((16 <= lEN)) {
        Glob.mem <- (storeW128 Glob.mem buf w);
        buf <- (buf + 16);
        lEN <- (lEN - 16);
      } else {
        if ((8 <= lEN)) {
          Glob.mem <- (storeW64 Glob.mem buf (VPEXTR_64 w (W8.of_int 0)));
          buf <- (buf + 8);
          lEN <- (lEN - 8);
          t64 <- (VPEXTR_64 w (W8.of_int 1));
        } else {
          t64 <- (VPEXTR_64 w (W8.of_int 0));
        }
        (buf, lEN) <@ __m_ilen_write_upto8 (buf, lEN, t64);
      }
    } else {
      
    }
    return (buf, lEN);
  }
  proc __m_ilen_write_upto32 (buf:int, lEN:int, w:W256.t) : int * int = {
    var t128:W128.t;
    if ((0 < lEN)) {
      if ((32 <= lEN)) {
        Glob.mem <- (storeW256 Glob.mem buf w);
        buf <- (buf + 32);
        lEN <- (lEN - 32);
      } else {
        t128 <- (truncateu128 w);
        if ((16 <= lEN)) {
          Glob.mem <- (storeW128 Glob.mem buf t128);
          buf <- (buf + 16);
          lEN <- (lEN - 16);
          t128 <- (VEXTRACTI128 w (W8.of_int 1));
        } else {
          
        }
        (buf, lEN) <@ __m_ilen_write_upto16 (buf, lEN, t128);
      }
    } else {
      
    }
    return (buf, lEN);
  }
  proc __m_rlen_read_upto8 (buf:int, len:int) : int * W64.t = {
    var oF:bool;
    var sF:bool;
    var pF:bool;
    var cF:bool;
    var w:W64.t;
    var zf:bool;
    var sh:W8.t;
    var x:W64.t;
    if ((8 <= len)) {
      w <- (loadW64 Glob.mem buf);
      buf <- (buf + 8);
    } else {
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 4));
      if ((! zf)) {
        w <- (zeroextu64 (loadW32 Glob.mem buf));
        buf <- (buf + 4);
        sh <- (W8.of_int 32);
      } else {
        w <- (W64.of_int 0);
        sh <- (W8.of_int 0);
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 2));
      if ((! zf)) {
        x <- (zeroextu64 (loadW16 Glob.mem buf));
        x <- (x `<<` (sh `&` (W8.of_int 63)));
        w <- (w + x);
        buf <- (buf + 2);
        sh <- (sh + (W8.of_int 16));
      } else {
        
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 1));
      if ((! zf)) {
        x <- (zeroextu64 (loadW8 Glob.mem buf));
        x <- (x `<<` (sh `&` (W8.of_int 63)));
        w <- (w + x);
        buf <- (buf + 1);
      } else {
        
      }
    }
    return (buf, w);
  }
  proc __m_rlen_write_upto8 (buf:int, data:W64.t, len:int) : int = {
    var oF:bool;
    var sF:bool;
    var pF:bool;
    var cF:bool;
    var zf:bool;
    if ((8 <= len)) {
      Glob.mem <- (storeW64 Glob.mem buf data);
      buf <- (buf + 8);
    } else {
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 4));
      if ((! zf)) {
        Glob.mem <- (storeW32 Glob.mem buf (truncateu32 data));
        buf <- (buf + 4);
        data <- (data `>>` (W8.of_int 32));
      } else {
        
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 2));
      if ((! zf)) {
        Glob.mem <- (storeW16 Glob.mem buf (truncateu16 data));
        buf <- (buf + 2);
        data <- (data `>>` (W8.of_int 16));
      } else {
        
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 1));
      if ((! zf)) {
        Glob.mem <- (storeW8 Glob.mem buf (truncateu8 data));
        buf <- (buf + 1);
      } else {
        
      }
    }
    return buf;
  }
  proc __addstate_m (st:BArray200.t, aT:int, buf:int, _LEN:int, _TRAILB:int) : 
  BArray200.t * int * int = {
    var inc:int;
    var hAS_AVX2:bool;
    var aT8:int;
    var w:W64.t;
    var t256:W256.t;
    var i:int;
    var t128:W128.t;
    var at:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    if (((aT %% 8) <> 0)) {
      aT8 <- (8 * (aT %/ 8));
      (buf, _LEN, _TRAILB, aT, w) <@ __m_ilen_read_upto8_at (buf, _LEN,
      _TRAILB, aT8, aT);
      st <- (BArray200.set64d st aT8 ((BArray200.get64d st aT8) `^` w));
    } else {
      
    }
    if (hAS_AVX2) {
      inc <- (_LEN %/ 32);
      i <- 0;
      while ((i < inc)) {
        t256 <- (loadW256 Glob.mem buf);
        buf <- (buf + 32);
        t256 <- (t256 `^` (BArray200.get256d st (aT + (32 * i))));
        st <- (BArray200.set256d st (aT + (32 * i)) t256);
        i <- (i + 1);
      }
      if ((16 <= (_LEN %% 32))) {
        t128 <- (loadW128 Glob.mem buf);
        buf <- (buf + 16);
        t128 <- (t128 `^` (BArray200.get128d st (aT + ((_LEN %/ 32) * 32))));
        st <- (BArray200.set128d st (aT + ((_LEN %/ 32) * 32)) t128);
      } else {
        
      }
      if ((8 <= (_LEN %% 16))) {
        w <- (loadW64 Glob.mem buf);
        buf <- (buf + 8);
        st <-
        (BArray200.set64d st (aT + ((_LEN %/ 16) * 16))
        ((BArray200.get64d st (aT + ((_LEN %/ 16) * 16))) `^` w));
      } else {
        
      }
    } else {
      at <- aT;
      while ((at < (aT + ((_LEN %/ 8) * 8)))) {
        w <- (loadW64 Glob.mem buf);
        buf <- (buf + 8);
        st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` w));
        at <- (at + 8);
      }
    }
    aT <- (aT + (8 * (_LEN %/ 8)));
    _LEN <- (_LEN %% 8);
    if (((0 < _LEN) \/ ((_TRAILB %% 256) <> 0))) {
      aT8 <- aT;
      (buf, _LEN, _TRAILB, aT, w) <@ __m_ilen_read_upto8_at (buf, _LEN,
      _TRAILB, aT, aT);
      st <- (BArray200.set64d st aT8 ((BArray200.get64d st aT8) `^` w));
    } else {
      
    }
    return (st, aT, buf);
  }
  proc __absorb_m (st:BArray200.t, aT:int, buf:int, _LEN:int, _TRAILB:int,
                   _RATE8:int) : BArray200.t * int * int = {
    var iTERS:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, buf) <@ __addstate_m (st, aT, buf, (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      (* Erased call to spill *)
      st <@ _keccakf1600 (st);
      (* Erased call to unspill *)
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, buf) <@ __addstate_m (st, 0, buf, _RATE8, 0);
        (* Erased call to spill *)
        st <@ _keccakf1600 (st);
        (* Erased call to unspill *)
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT, buf) <@ __addstate_m (st, aT, buf, _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit (st, _RATE8);
    } else {
      
    }
    return (st, aT, buf);
  }
  proc __dumpstate_m (buf:int, _LEN:int, st:BArray200.t) : int = {
    var inc:int;
    var hAS_AVX2:bool;
    var t:W64.t;
    var j:int;
    var t256:W256.t;
    var t128:W128.t;
    var i:int;
    var  __:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    if (hAS_AVX2) {
      inc <- (_LEN %/ 32);
      j <- 0;
      while ((j < inc)) {
        t256 <- (BArray200.get256d st (32 * j));
        Glob.mem <- (storeW256 Glob.mem buf t256);
        buf <- (buf + 32);
        j <- (j + 1);
      }
      if ((16 <= (_LEN %% 32))) {
        t128 <- (BArray200.get128d st ((_LEN %/ 32) * 32));
        Glob.mem <- (storeW128 Glob.mem buf t128);
        buf <- (buf + 16);
      } else {
        
      }
      if ((8 <= (_LEN %% 16))) {
        t <- (BArray200.get64d st ((_LEN %/ 16) * 16));
        Glob.mem <- (storeW64 Glob.mem buf t);
        buf <- (buf + 8);
      } else {
        
      }
    } else {
      i <- 0;
      while ((i < (_LEN %/ 8))) {
        t <- (BArray200.get64 st i);
        Glob.mem <- (storeW64 Glob.mem buf t);
        buf <- (buf + 8);
        i <- (i + 1);
      }
    }
    if ((0 < (_LEN %% 8))) {
      t <- (BArray200.get64 st (_LEN %/ 8));
      (buf,  __) <@ __m_ilen_write_upto8 (buf, (_LEN %% 8), t);
    } else {
      
    }
    return buf;
  }
  proc __squeeze_m (st:BArray200.t, buf:int, _LEN:int, _RATE8:int) : 
  BArray200.t * int = {
    var i:int;
    i <- 0;
    while ((i < (_LEN %/ _RATE8))) {
      (* Erased call to spill *)
      st <@ _keccakf1600 (st);
      (* Erased call to unspill *)
      buf <@ __dumpstate_m (buf, _RATE8, st);
      i <- (i + 1);
    }
    if ((0 < (_LEN %% _RATE8))) {
      (* Erased call to spill *)
      st <@ _keccakf1600 (st);
      (* Erased call to unspill *)
      buf <@ __dumpstate_m (buf, (_LEN %% _RATE8), st);
    } else {
      
    }
    return (st, buf);
  }
  proc _ststatus_data (ststatus:W64.t) : W8.t * int * int = {
    var trailb:W8.t;
    var at:W64.t;
    var r8:W64.t;
    var c_200:W64.t;
    var c_0:W64.t;
    var r8_ui:int;
    var at_ui:int;
    at <- ststatus;
    at <- (at `&` (W64.of_int 255));
    ststatus <- (ststatus `>>` (W8.of_int 8));
    r8 <- ststatus;
    r8 <- (r8 `&` (W64.of_int 255));
    r8 <- (r8 + (W64.of_int 1));
    r8 <- (r8 `<<` (W8.of_int 3));
    c_200 <- (W64.of_int 200);
    r8 <- (((W64.of_int 200) \ult r8) ? c_200 : r8);
    c_0 <- (W64.of_int 0);
    at <- ((r8 \ule at) ? c_0 : at);
    ststatus <- (ststatus `>>` (W8.of_int 8));
    trailb <- (truncateu8 ststatus);
    r8_ui <- (W64.to_uint r8);
    at_ui <- (W64.to_uint at);
    return (trailb, r8_ui, at_ui);
  }
  proc _init_updstate (st:BArray208.t, r64:int, trailb:W8.t) : BArray208.t = {
    var kst:BArray200.t;
    var status:W64.t;
    var t:W64.t;
    kst <- witness;
    kst <- (SBArray208_200.get_sub64 st 0);
    kst <@ __state_init (kst);
    st <- (SBArray208_200.set_sub64 st 0 kst);
    status <- (zeroextu64 trailb);
    status <- (status `<<` (W8.of_int 8));
    r64 <- (W8.to_uint ((W8.of_int r64) - (W8.of_int 1)));
    t <- (zeroextu64 (W8.of_int r64));
    status <- (status + t);
    status <- (status `<<` (W8.of_int 8));
    st <- (BArray208.set64 st 25 status);
    return st;
  }
  proc _finish_updstate (st:BArray208.t) : BArray208.t = {
    var ststatus:W64.t;
    var trailb:W8.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    ststatus <- (BArray208.get64 st 25);
    (* Erased call to declassify *)
     __ <- (init_msf);
    (trailb, r8, at) <@ _ststatus_data (ststatus);
    st <- (BArray208.set8d st at ((BArray208.get8d st at) `^` trailb));
    st <-
    (BArray208.set8d st (r8 - 1)
    ((BArray208.get8d st (r8 - 1)) `^` (W8.of_int 128)));
    st <-
    (BArray208.set32d st (8 * 25)
    ((BArray208.get32d st (8 * 25)) `&` (W32.of_int 4278255360)));
    return st;
  }
  proc _add_m_updstate (st:BArray200.t, at:int, buf:int, upto:int) : 
  BArray200.t * int * int = {
    var hAS_AVX2:bool;
    var at8:W64.t;
    var t64:W64.t;
    var sh:W8.t;
    var t256:W256.t;
    var t128:W128.t;
    var upto8:W64.t;
    var len:int;
    var buf2:int;
    var newat:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      (buf2, t64) <@ __m_rlen_read_upto8 (buf, len);
      len <- (len + (W64.to_uint at8));
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        buf <- (buf + len);
        at <- (at + 8);
      } else {
        buf <- buf2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    if (hAS_AVX2) {
      newat <- (newat + 32);
      while ((newat <= upto)) {
        t256 <- (loadW256 Glob.mem buf);
        buf <- (buf + 32);
        t256 <- (t256 `^` (BArray200.get256d st at));
        st <- (BArray200.set256d st at t256);
        at <- newat;
        newat <- (newat + 32);
      }
      newat <- (newat - 16);
      if ((newat <= upto)) {
        t128 <- (loadW128 Glob.mem buf);
        buf <- (buf + 16);
        t128 <- (t128 `^` (BArray200.get128d st at));
        st <- (BArray200.set128d st at t128);
        at <- newat;
      } else {
        
      }
      newat <- at;
      newat <- (newat + 8);
      if ((newat <= upto)) {
        t64 <- (loadW64 Glob.mem buf);
        buf <- (buf + 8);
        st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
        at <- newat;
      } else {
        
      }
    } else {
      newat <- (newat + 8);
      while ((newat <= upto)) {
        t64 <- (loadW64 Glob.mem buf);
        st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
        at <- newat;
        buf <- (buf + 8);
        newat <- (newat + 8);
      }
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      (buf, t64) <@ __m_rlen_read_upto8 (buf, (W64.to_uint upto8));
      st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
    } else {
      
    }
    at <- upto;
    return (st, at, buf);
  }
  proc _absorb_m_updstate (st:BArray208.t, buf:int, len:int) : BArray208.t = {
    var kECCAK_F:int;
    var sPILL:bool;
    var ststatus:W64.t;
    var stk:BArray200.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    var  ___0:W8.t;
    var  ___1:int;
    stk <- witness;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    sPILL <- (kECCAK_F <> 3);
    ststatus <- (BArray208.get64 st 25);
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data (ststatus);
    stk <- (SBArray208_200.get_sub64 st 0);
    (* Erased call to spill *)
    len <- (len + at);
    while ((r8 <= len)) {
      (stk, at, buf) <@ _add_m_updstate (stk, at, buf, r8);
      if (sPILL) {
        (* Erased call to spill *)
        stk <@ _keccakf1600 (stk);
        (* Erased call to unspill *)
      } else {
        stk <@ _keccakf1600 (stk);
      }
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (* Erased call to unspill *)
    (stk, at,  ___1) <@ _add_m_updstate (stk, at, buf, len);
    st <- (SBArray208_200.set_sub64 st 0 stk);
    st <- (BArray208.set8d st (8 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _dump_m_updstate (buf:int, st:BArray200.t, at:int, upto:int) : 
  int * int = {
    var hAS_AVX2:bool;
    var at8:W64.t;
    var t64:W64.t;
    var sh:W8.t;
    var t256:W256.t;
    var t128:W128.t;
    var upto8:W64.t;
    var len:int;
    var buf2:int;
    var newat:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      t64 <- (BArray200.get64d st at);
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
      buf2 <@ __m_rlen_write_upto8 (buf, t64, len);
      len <- (len + (W64.to_uint at8));
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        buf <- (buf + len);
        at <- (at + 8);
      } else {
        buf <- buf2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    if (hAS_AVX2) {
      newat <- (newat + 32);
      while ((newat <= upto)) {
        t256 <- (BArray200.get256d st at);
        Glob.mem <- (storeW256 Glob.mem buf t256);
        buf <- (buf + 32);
        at <- newat;
        newat <- (newat + 32);
      }
      newat <- (newat - 16);
      if ((newat <= upto)) {
        t128 <- (BArray200.get128d st at);
        Glob.mem <- (storeW128 Glob.mem buf t128);
        at <- newat;
        buf <- (buf + 16);
      } else {
        
      }
      newat <- at;
      newat <- (newat + 8);
      if ((newat <= upto)) {
        t64 <- (BArray200.get64d st at);
        Glob.mem <- (storeW64 Glob.mem buf t64);
        buf <- (buf + 8);
        at <- newat;
      } else {
        
      }
    } else {
      newat <- (newat + 8);
      while ((newat <= upto)) {
        t64 <- (BArray200.get64d st at);
        Glob.mem <- (storeW64 Glob.mem buf t64);
        at <- newat;
        buf <- (buf + 8);
        newat <- (newat + 8);
      }
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      t64 <- (BArray200.get64d st at);
      buf <@ __m_rlen_write_upto8 (buf, t64, (W64.to_uint upto8));
    } else {
      
    }
    at <- upto;
    return (buf, at);
  }
  proc _squeeze_m_updstate (st:BArray208.t, buf:int, len:int) : BArray208.t = {
    var kECCAK_F:int;
    var sPILL:bool;
    var ststatus:W64.t;
    var stk:BArray200.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    var  ___0:W8.t;
    stk <- witness;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    sPILL <- (kECCAK_F <> 3);
    ststatus <- (BArray208.get64 st 25);
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data (ststatus);
    stk <- (SBArray208_200.get_sub64 st 0);
    (* Erased call to spill *)
    if ((at = 0)) {
      if (sPILL) {
        (* Erased call to spill *)
        stk <@ _keccakf1600 (stk);
        (* Erased call to unspill *)
      } else {
        stk <@ _keccakf1600 (stk);
      }
      at <- 0;
    } else {
      
    }
    len <- (len + at);
    while ((r8 < len)) {
      (buf, at) <@ _dump_m_updstate (buf, stk, at, r8);
      if (sPILL) {
        (* Erased call to spill *)
        stk <@ _keccakf1600 (stk);
        (* Erased call to unspill *)
      } else {
        stk <@ _keccakf1600 (stk);
      }
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (buf, at) <@ _dump_m_updstate (buf, stk, at, len);
    (* Erased call to unspill *)
    st <- (SBArray208_200.set_sub64 st 0 stk);
    st <- (BArray208.set8d st (8 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _absorb_m_state (st:BArray200.t, r8:int, at:int, buf:int, len:int) : 
  BArray200.t * int = {
    var kECCAK_F:int;
    var sPILL:bool;
    var  __:int;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    sPILL <- (kECCAK_F <> 3);
    len <- (len + at);
    while ((r8 <= len)) {
      (st, at, buf) <@ _add_m_updstate (st, at, buf, r8);
      if (sPILL) {
        (* Erased call to spill *)
        st <@ _keccakf1600 (st);
        (* Erased call to unspill *)
      } else {
        st <@ _keccakf1600 (st);
      }
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (st, at,  __) <@ _add_m_updstate (st, at, buf, len);
    return (st, at);
  }
  proc _finish_state (st:BArray200.t, r8:int, at:int, trailb:W8.t) : 
  BArray200.t = {
    
    st <- (BArray200.set8d st at ((BArray200.get8d st at) `^` trailb));
    st <-
    (BArray200.set8d st (r8 - 1)
    ((BArray200.get8d st (r8 - 1)) `^` (W8.of_int 128)));
    return st;
  }
  proc ststatus_updstate (status:BArray3.t, st:BArray208.t) : BArray3.t = {
    var ststatus:W64.t;
    var r8:int;
    var at:int;
    var  __:W8.t;
    ststatus <- (BArray208.get64 st 25);
    ( __, r8, at) <@ _ststatus_data (ststatus);
    status <- (BArray3.set8 status 0 (truncateu8 (W64.of_int r8)));
    status <- (BArray3.set8 status 1 (truncateu8 (W64.of_int at)));
    status <- (BArray3.set8 status 2 (BArray208.get8d st ((8 * 25) + 2)));
    return status;
  }
  proc init_updstate (st:BArray208.t, r64:int, trailb:W8.t) : BArray208.t = {
    
    st <- st;
    r64 <- r64;
    trailb <- trailb;
    st <@ _init_updstate (st, r64, trailb);
    return st;
  }
  proc finish_updstate (st:BArray208.t) : BArray208.t = {
    
    st <- st;
    st <@ _finish_updstate (st);
    return st;
  }
  proc absorb_m_updstate (st:BArray208.t, buf:int, len:int) : BArray208.t = {
    
    st <- st;
    buf <- buf;
    st <@ _absorb_m_updstate (st, buf, len);
    return st;
  }
  proc squeeze_m_updstate (st:BArray208.t, buf:int, len:int) : BArray208.t = {
    
    st <- st;
    buf <- buf;
    st <@ _squeeze_m_updstate (st, buf, len);
    return st;
  }
  proc __u64_to_u256 (x:W64.t, l:int) : W256.t = {
    var t256:W256.t;
    var t128:W128.t;
    if (((l %% 2) = 0)) {
      t128 <- (VMOV_64 x);
    } else {
      t128 <- (set0_128);
      t128 <- (VPINSR_2u64 t128 x (W8.of_int 1));
    }
    t256 <- (set0_256);
    if (((l %/ 2) = 0)) {
      t256 <- (VINSERTI128 t256 t128 (W8.of_int 0));
    } else {
      t256 <- (VINSERTI128 t256 t128 (W8.of_int 1));
    }
    return t256;
  }
  proc __state_init_avx2 () : BArray224.t = {
    var st:BArray224.t;
    var i:int;
    st <- witness;
    i <- 0;
    while ((i < 7)) {
      st <- (BArray224.set256 st i (set0_256));
      i <- (i + 1);
    }
    return st;
  }
  proc __perm_reg3456_avx2 (r3:W256.t, r4:W256.t, r5:W256.t, r6:W256.t) : 
  W256.t * W256.t * W256.t * W256.t = {
    var st3:W256.t;
    var st4:W256.t;
    var st5:W256.t;
    var st6:W256.t;
    var t256_0:W256.t;
    var t256_1:W256.t;
    var t256_2:W256.t;
    t256_0 <-
    (VPBLEND_8u32 r3 r5
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_1 <-
    (VPBLEND_8u32 r6 r4
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_2 <-
    (VPBLEND_8u32 r4 r3
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st3 <-
    (VPBLEND_8u32 t256_0 t256_1
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st4 <-
    (VPBLEND_8u32 t256_1 t256_0
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_0 <-
    (VPBLEND_8u32 r5 r6
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st5 <-
    (VPBLEND_8u32 t256_0 t256_2
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    st6 <-
    (VPBLEND_8u32 t256_2 t256_0
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    return (st3, st4, st5, st6);
  }
  proc __unperm_reg3456_avx2 (st3:W256.t, st4:W256.t, st5:W256.t, st6:W256.t) : 
  W256.t * W256.t * W256.t * W256.t = {
    var r3:W256.t;
    var r4:W256.t;
    var r5:W256.t;
    var r6:W256.t;
    var t256_0:W256.t;
    var t256_1:W256.t;
    var t256_2:W256.t;
    var t256_3:W256.t;
    t256_0 <-
    (VPBLEND_8u32 st3 st4
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_1 <-
    (VPBLEND_8u32 st4 st3
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_2 <-
    (VPBLEND_8u32 st5 st6
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    t256_3 <-
    (VPBLEND_8u32 st6 st5
    (W8.of_int
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    r3 <-
    (VPBLEND_8u32 t256_0 t256_3
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    r4 <-
    (VPBLEND_8u32 t256_3 t256_1
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    r5 <-
    (VPBLEND_8u32 t256_2 t256_0
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    r6 <-
    (VPBLEND_8u32 t256_1 t256_2
    (W8.of_int
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((1 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) +
    ((2 ^ 1) *
    ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
    ));
    return (r3, r4, r5, r6);
  }
  proc __addstate_r3456_avx2 (st:BArray224.t, r3:W256.t, r4:W256.t,
                              r5:W256.t, r6:W256.t) : BArray224.t = {
    
    (r3, r4, r5, r6) <@ __perm_reg3456_avx2 (r3, r4, r5, r6);
    st <- (BArray224.set256 st 3 ((BArray224.get256 st 3) `^` r3));
    st <- (BArray224.set256 st 4 ((BArray224.get256 st 4) `^` r4));
    st <- (BArray224.set256 st 5 ((BArray224.get256 st 5) `^` r5));
    st <- (BArray224.set256 st 6 ((BArray224.get256 st 6) `^` r6));
    return st;
  }
  proc __stavx2_pos_avx2 (pOS:int) : int * int = {
    var r:int;
    var l:int;
    r <- 0;
    l <- 0;
    if ((0 < pOS)) {
      if ((pOS <= 4)) {
        r <- 1;
        l <- (pOS - 1);
      } else {
        if ((pOS = 10)) {
          r <- 2;
          l <- 0;
        } else {
          if ((pOS = 20)) {
            r <- 2;
            l <- 1;
          } else {
            if ((pOS = 5)) {
              r <- 2;
              l <- 2;
            } else {
              if ((pOS = 15)) {
                r <- 2;
                l <- 3;
              } else {
                if ((pOS = 16)) {
                  r <- 3;
                  l <- 0;
                } else {
                  if ((pOS = 7)) {
                    r <- 3;
                    l <- 1;
                  } else {
                    if ((pOS = 23)) {
                      r <- 3;
                      l <- 2;
                    } else {
                      if ((pOS = 14)) {
                        r <- 3;
                        l <- 3;
                      } else {
                        if ((pOS = 11)) {
                          r <- 4;
                          l <- 0;
                        } else {
                          if ((pOS = 22)) {
                            r <- 4;
                            l <- 1;
                          } else {
                            if ((pOS = 8)) {
                              r <- 4;
                              l <- 2;
                            } else {
                              if ((pOS = 19)) {
                                r <- 4;
                                l <- 3;
                              } else {
                                if ((pOS = 21)) {
                                  r <- 5;
                                  l <- 0;
                                } else {
                                  if ((pOS = 17)) {
                                    r <- 5;
                                    l <- 1;
                                  } else {
                                    if ((pOS = 13)) {
                                      r <- 5;
                                      l <- 2;
                                    } else {
                                      if ((pOS = 9)) {
                                        r <- 5;
                                        l <- 3;
                                      } else {
                                        if ((pOS = 6)) {
                                          r <- 6;
                                          l <- 0;
                                        } else {
                                          if ((pOS = 12)) {
                                            r <- 6;
                                            l <- 1;
                                          } else {
                                            if ((pOS = 18)) {
                                              r <- 6;
                                              l <- 2;
                                            } else {
                                              if ((pOS = 24)) {
                                                r <- 6;
                                                l <- 3;
                                              } else {
                                                
                                              }
                                            }
                                          }
                                        }
                                      }
                                    }
                                  }
                                }
                              }
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    } else {
      
    }
    return (r, l);
  }
  proc __addratebit_avx2 (st:BArray224.t, rATE_8:int) : BArray224.t = {
    var t64:W64.t;
    var r:int;
    var l:int;
    var t256:W256.t;
    t64 <- (W64.of_int 1);
    t64 <- (t64 `<<` (W8.of_int (((8 * rATE_8) - 1) %% 64)));
    (r, l) <@ __stavx2_pos_avx2 (((rATE_8 - 1) %/ 8));
    if ((r = 0)) {
      t256 <- (VPBROADCAST_4u64 t64);
    } else {
      t256 <@ __u64_to_u256 (t64, l);
    }
    st <- (BArray224.set256 st r ((BArray224.get256 st r) `^` t256));
    return st;
  }
  proc __addstate_m_avx2 (st:BArray224.t, aT:int, buf:int, _LEN:int,
                          _TRAILB:int) : BArray224.t * int * int = {
    var r0:W256.t;
    var r1:W256.t;
    var t64_2:W64.t;
    var t128_1:W128.t;
    var t128_2:W128.t;
    var r3:W256.t;
    var t64_3:W64.t;
    var r4:W256.t;
    var t64_4:W64.t;
    var r5:W256.t;
    var t64_5:W64.t;
    var r6:W256.t;
    var r2:W256.t;
    if ((aT < 8)) {
      (buf, _LEN, _TRAILB, aT, r0) <@ __m_ilen_read_bcast_upto8_at (buf,
      _LEN, _TRAILB, 0, aT);
      st <- (BArray224.set256 st 0 ((BArray224.get256 st 0) `^` r0));
    } else {
      
    }
    if (((aT < 40) /\ ((0 < _LEN) \/ (_TRAILB <> 0)))) {
      (buf, _LEN, _TRAILB, aT, r1) <@ __m_ilen_read_upto32_at (buf, _LEN,
      _TRAILB, 8, aT);
      st <- (BArray224.set256 st 1 ((BArray224.get256 st 1) `^` r1));
    } else {
      
    }
    if (((0 < _LEN) \/ (_TRAILB <> 0))) {
      (buf, _LEN, _TRAILB, aT, t64_2) <@ __m_ilen_read_upto8_at (buf, 
      _LEN, _TRAILB, 40, aT);
      t128_1 <- (VMOV_64 t64_2);
      t128_2 <- (set0_128);
      if (((0 < _LEN) \/ (_TRAILB <> 0))) {
        (buf, _LEN, _TRAILB, aT, r3) <@ __m_ilen_read_upto32_at (buf, 
        _LEN, _TRAILB, 48, aT);
        (buf, _LEN, _TRAILB, aT, t64_3) <@ __m_ilen_read_upto8_at (buf, 
        _LEN, _TRAILB, 80, aT);
        t128_2 <- (VMOV_64 t64_3);
        (buf, _LEN, _TRAILB, aT, r4) <@ __m_ilen_read_upto32_at (buf, 
        _LEN, _TRAILB, 88, aT);
        (buf, _LEN, _TRAILB, aT, t64_4) <@ __m_ilen_read_upto8_at (buf, 
        _LEN, _TRAILB, 120, aT);
        t128_1 <- (VPINSR_2u64 t128_1 t64_4 (W8.of_int 1));
        (buf, _LEN, _TRAILB, aT, r5) <@ __m_ilen_read_upto32_at (buf, 
        _LEN, _TRAILB, 128, aT);
        (buf, _LEN, _TRAILB, aT, t64_5) <@ __m_ilen_read_upto8_at (buf, 
        _LEN, _TRAILB, 160, aT);
        t128_2 <- (VPINSR_2u64 t128_2 t64_5 (W8.of_int 1));
        (buf, _LEN, _TRAILB, aT, r6) <@ __m_ilen_read_upto32_at (buf, 
        _LEN, _TRAILB, 168, aT);
        st <@ __addstate_r3456_avx2 (st, r3, r4, r5, r6);
      } else {
        
      }
      r2 <- (zeroextu256 t128_2);
      r2 <- (VINSERTI128 r2 t128_1 (W8.of_int 1));
      st <- (BArray224.set256 st 2 ((BArray224.get256 st 2) `^` r2));
    } else {
      
    }
    return (st, aT, buf);
  }
  proc __absorb_m_avx2 (st:BArray224.t, aT:int, buf:int, _LEN:int,
                        _TRAILB:int, _RATE8:int) : BArray224.t * int = {
    var iTERS:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, buf) <@ __addstate_m_avx2 (st, aT, buf, (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      st <@ _keccakf1600_avx2 (st);
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, buf) <@ __addstate_m_avx2 (st, 0, buf, _RATE8, 0);
        st <@ _keccakf1600_avx2 (st);
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1) <@ __addstate_m_avx2 (st, aT, buf, _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit_avx2 (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __dumpstate_m_avx2 (buf:int, _LEN:int, st:BArray224.t) : int = {
    var t128_1:W128.t;
    var t128_0:W128.t;
    var t:W64.t;
    var t256_0:W256.t;
    var t256_1:W256.t;
    var t256_2:W256.t;
    var t256_3:W256.t;
    var t256_4:W256.t;
    var  __:int;
    if ((8 <= _LEN)) {
      (buf,  __) <@ __m_ilen_write_upto32 (buf, 8, (BArray224.get256 st 0));
      _LEN <- (_LEN - 8);
    } else {
      (buf, _LEN) <@ __m_ilen_write_upto32 (buf, _LEN,
      (BArray224.get256 st 0));
    }
    (buf, _LEN) <@ __m_ilen_write_upto32 (buf, _LEN,
    (BArray224.get256 st 1));
    if ((0 < _LEN)) {
      t128_1 <- (VEXTRACTI128 (BArray224.get256 st 2) (W8.of_int 1));
      t128_0 <- (truncateu128 (BArray224.get256 st 2));
      t <- (VPEXTR_64 t128_1 (W8.of_int 0));
      (buf, _LEN) <@ __m_ilen_write_upto8 (buf, _LEN, t);
      if ((0 < _LEN)) {
        t256_0 <-
        (VPBLEND_8u32 (BArray224.get256 st 3) (BArray224.get256 st 4)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_1 <-
        (VPBLEND_8u32 (BArray224.get256 st 4) (BArray224.get256 st 3)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_2 <-
        (VPBLEND_8u32 (BArray224.get256 st 5) (BArray224.get256 st 6)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_3 <-
        (VPBLEND_8u32 (BArray224.get256 st 6) (BArray224.get256 st 5)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_4 <-
        (VPBLEND_8u32 t256_0 t256_3
        (W8.of_int
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        (buf, _LEN) <@ __m_ilen_write_upto32 (buf, _LEN, t256_4);
        if ((0 < _LEN)) {
          t <- (VPEXTR_64 t128_0 (W8.of_int 0));
          (buf, _LEN) <@ __m_ilen_write_upto8 (buf, _LEN, t);
        } else {
          
        }
        if ((0 < _LEN)) {
          t256_4 <-
          (VPBLEND_8u32 t256_3 t256_1
          (W8.of_int
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
          ));
          (buf, _LEN) <@ __m_ilen_write_upto32 (buf, _LEN, t256_4);
        } else {
          
        }
        if ((0 < _LEN)) {
          t <- (VPEXTR_64 t128_1 (W8.of_int 1));
          (buf, _LEN) <@ __m_ilen_write_upto8 (buf, _LEN, t);
        } else {
          
        }
        if ((0 < _LEN)) {
          t256_4 <-
          (VPBLEND_8u32 t256_2 t256_0
          (W8.of_int
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
          ));
          (buf, _LEN) <@ __m_ilen_write_upto32 (buf, _LEN, t256_4);
        } else {
          
        }
        if ((0 < _LEN)) {
          t <- (VPEXTR_64 t128_0 (W8.of_int 1));
          (buf, _LEN) <@ __m_ilen_write_upto8 (buf, _LEN, t);
        } else {
          
        }
        if ((0 < _LEN)) {
          t256_4 <-
          (VPBLEND_8u32 t256_1 t256_2
          (W8.of_int
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
          ));
          (buf, _LEN) <@ __m_ilen_write_upto32 (buf, _LEN, t256_4);
        } else {
          
        }
      } else {
        
      }
    } else {
      
    }
    return buf;
  }
  proc __squeeze_m_avx2 (st:BArray224.t, buf:int, _LEN:int, _RATE8:int) : 
  BArray224.t = {
    var iTERS:int;
    var lO:int;
    var i:int;
    iTERS <- (_LEN %/ _RATE8);
    lO <- (_LEN %% _RATE8);
    i <- 0;
    while ((i < iTERS)) {
      st <@ _keccakf1600_avx2 (st);
      buf <@ __dumpstate_m_avx2 (buf, _RATE8, st);
      i <- (i + 1);
    }
    if ((0 < lO)) {
      st <@ _keccakf1600_avx2 (st);
      buf <@ __dumpstate_m_avx2 (buf, lO, st);
    } else {
      
    }
    return st;
  }
  proc __u256x4_4u64x4 (x0:W256.t, x1:W256.t, x2:W256.t, x3:W256.t) : 
  W256.t * W256.t * W256.t * W256.t = {
    var y0:W256.t;
    var y1:W256.t;
    var y2:W256.t;
    var y3:W256.t;
    y0 <- (VPUNPCKL_4u64 x0 x1);
    y1 <- (VPUNPCKH_4u64 x0 x1);
    y2 <- (VPUNPCKL_4u64 x2 x3);
    y3 <- (VPUNPCKH_4u64 x2 x3);
    x0 <- (VPERM2I128 y0 y2 (W8.of_int 32));
    x1 <- (VPERM2I128 y1 y3 (W8.of_int 32));
    x2 <- (VPERM2I128 y0 y2 (W8.of_int 49));
    x3 <- (VPERM2I128 y1 y3 (W8.of_int 49));
    return (x0, x1, x2, x3);
  }
  proc __st4x_pack (st4x:BArray800.t, st0:BArray200.t, st1:BArray200.t,
                    st2:BArray200.t, st3:BArray200.t) : BArray800.t = {
    var i:int;
    var x0:W256.t;
    var x1:W256.t;
    var x2:W256.t;
    var x3:W256.t;
    var t0:W64.t;
    var t1:W64.t;
    var t2:W64.t;
    var t3:W64.t;
    i <- 0;
    while ((i < 6)) {
      x0 <- (BArray200.get256 st0 i);
      x1 <- (BArray200.get256 st1 i);
      x2 <- (BArray200.get256 st2 i);
      x3 <- (BArray200.get256 st3 i);
      (x0, x1, x2, x3) <@ __u256x4_4u64x4 (x0, x1, x2, x3);
      st4x <- (BArray800.set256 st4x ((4 * i) + 0) x0);
      st4x <- (BArray800.set256 st4x ((4 * i) + 1) x1);
      st4x <- (BArray800.set256 st4x ((4 * i) + 2) x2);
      st4x <- (BArray800.set256 st4x ((4 * i) + 3) x3);
      i <- (i + 1);
    }
    t0 <- (BArray200.get64 st0 24);
    t1 <- (BArray200.get64 st1 24);
    t2 <- (BArray200.get64 st2 24);
    t3 <- (BArray200.get64 st3 24);
    st4x <- (BArray800.set64 st4x ((4 * 24) + 0) t0);
    st4x <- (BArray800.set64 st4x ((4 * 24) + 1) t1);
    st4x <- (BArray800.set64 st4x ((4 * 24) + 2) t2);
    st4x <- (BArray800.set64 st4x ((4 * 24) + 3) t3);
    return st4x;
  }
  proc __4u64x4_u256x4 (y0:W256.t, y1:W256.t, y2:W256.t, y3:W256.t) : 
  W256.t * W256.t * W256.t * W256.t = {
    var x0:W256.t;
    var x1:W256.t;
    var x2:W256.t;
    var x3:W256.t;
    x0 <- (VPERM2I128 y0 y2 (W8.of_int 32));
    x1 <- (VPERM2I128 y1 y3 (W8.of_int 32));
    x2 <- (VPERM2I128 y0 y2 (W8.of_int 49));
    x3 <- (VPERM2I128 y1 y3 (W8.of_int 49));
    y0 <- (VPUNPCKL_4u64 x0 x1);
    y1 <- (VPUNPCKH_4u64 x0 x1);
    y2 <- (VPUNPCKL_4u64 x2 x3);
    y3 <- (VPUNPCKH_4u64 x2 x3);
    return (y0, y1, y2, y3);
  }
  proc __st4x_unpack (st0:BArray200.t, st1:BArray200.t, st2:BArray200.t,
                      st3:BArray200.t, st4x:BArray800.t) : BArray200.t *
                                                           BArray200.t *
                                                           BArray200.t *
                                                           BArray200.t = {
    var i:int;
    var x0:W256.t;
    var x1:W256.t;
    var x2:W256.t;
    var x3:W256.t;
    var t0:W64.t;
    var t1:W64.t;
    var t2:W64.t;
    var t3:W64.t;
    i <- 0;
    while ((i < 6)) {
      x0 <- (BArray800.get256 st4x ((4 * i) + 0));
      x1 <- (BArray800.get256 st4x ((4 * i) + 1));
      x2 <- (BArray800.get256 st4x ((4 * i) + 2));
      x3 <- (BArray800.get256 st4x ((4 * i) + 3));
      (x0, x1, x2, x3) <@ __4u64x4_u256x4 (x0, x1, x2, x3);
      st0 <- (BArray200.set256d st0 ((4 * 8) * i) x0);
      st1 <- (BArray200.set256d st1 ((4 * 8) * i) x1);
      st2 <- (BArray200.set256d st2 ((4 * 8) * i) x2);
      st3 <- (BArray200.set256d st3 ((4 * 8) * i) x3);
      i <- (i + 1);
    }
    t0 <- (BArray800.get64 st4x ((4 * 24) + 0));
    t1 <- (BArray800.get64 st4x ((4 * 24) + 1));
    t2 <- (BArray800.get64 st4x ((4 * 24) + 2));
    t3 <- (BArray800.get64 st4x ((4 * 24) + 3));
    st0 <- (BArray200.set64 st0 24 t0);
    st1 <- (BArray200.set64 st1 24 t1);
    st2 <- (BArray200.set64 st2 24 t2);
    st3 <- (BArray200.set64 st3 24 t3);
    return (st0, st1, st2, st3);
  }
  proc _keccakf1600_4x_pround_ref (e:BArray800.t, a:BArray800.t, r8:W256.t,
                                   r56:W256.t) : BArray800.t = {
    var c_571:BArray160.t;
    var d_619:BArray160.t;
    var t_574:W256.t;
    var t_577:W256.t;
    var t_580:W256.t;
    var t_583:W256.t;
    var t_586:W256.t;
    var b_606:BArray160.t;
    var t_593:W256.t;
    var t_596:W256.t;
    var t_599:W256.t;
    var t_602:W256.t;
    var t_607:W256.t;
    var t_608:W256.t;
    var t_609:W256.t;
    var t_610:W256.t;
    var t_611:W256.t;
    var t_612:W256.t;
    var t_613:W256.t;
    var t_614:W256.t;
    var t_615:W256.t;
    var t_616:W256.t;
    var b_638:BArray160.t;
    var t_622:W256.t;
    var t_625:W256.t;
    var t_628:W256.t;
    var t_631:W256.t;
    var t_634:W256.t;
    var t_639:W256.t;
    var t_640:W256.t;
    var t_641:W256.t;
    var t_642:W256.t;
    var t_643:W256.t;
    var t_644:W256.t;
    var t_645:W256.t;
    var t_646:W256.t;
    var t_647:W256.t;
    var t_648:W256.t;
    var b_671:BArray160.t;
    var t_655:W256.t;
    var t_658:W256.t;
    var t_661:W256.t;
    var t_667:W256.t;
    var t_672:W256.t;
    var t_673:W256.t;
    var t_674:W256.t;
    var t_675:W256.t;
    var t_676:W256.t;
    var t_677:W256.t;
    var t_678:W256.t;
    var t_679:W256.t;
    var t_680:W256.t;
    var t_681:W256.t;
    var b_704:BArray160.t;
    var t_688:W256.t;
    var t_691:W256.t;
    var t_694:W256.t;
    var t_697:W256.t;
    var t_705:W256.t;
    var t_706:W256.t;
    var t_707:W256.t;
    var t_708:W256.t;
    var t_709:W256.t;
    var t_710:W256.t;
    var t_711:W256.t;
    var t_712:W256.t;
    var t_713:W256.t;
    var t_714:W256.t;
    var b_736:BArray160.t;
    var t_720:W256.t;
    var t_723:W256.t;
    var t_726:W256.t;
    var t_729:W256.t;
    var t_732:W256.t;
    var t_737:W256.t;
    var t_738:W256.t;
    var t_739:W256.t;
    var t_740:W256.t;
    var t_741:W256.t;
    var t_742:W256.t;
    var t_743:W256.t;
    var t_744:W256.t;
    var t_745:W256.t;
    var t_746:W256.t;
    b_606 <- witness;
    b_638 <- witness;
    b_671 <- witness;
    b_704 <- witness;
    b_736 <- witness;
    c_571 <- witness;
    d_619 <- witness;
    c_571 <- (BArray160.set256 c_571 0 (BArray800.get256 a 0));
    c_571 <- (BArray160.set256 c_571 1 (BArray800.get256 a 1));
    c_571 <- (BArray160.set256 c_571 2 (BArray800.get256 a 2));
    c_571 <- (BArray160.set256 c_571 3 (BArray800.get256 a 3));
    c_571 <- (BArray160.set256 c_571 4 (BArray800.get256 a 4));
    c_571 <-
    (BArray160.set256 c_571 0
    ((BArray160.get256 c_571 0) `^` (BArray800.get256 a 5)));
    c_571 <-
    (BArray160.set256 c_571 1
    ((BArray160.get256 c_571 1) `^` (BArray800.get256 a 6)));
    c_571 <-
    (BArray160.set256 c_571 2
    ((BArray160.get256 c_571 2) `^` (BArray800.get256 a 7)));
    c_571 <-
    (BArray160.set256 c_571 3
    ((BArray160.get256 c_571 3) `^` (BArray800.get256 a 8)));
    c_571 <-
    (BArray160.set256 c_571 4
    ((BArray160.get256 c_571 4) `^` (BArray800.get256 a 9)));
    c_571 <-
    (BArray160.set256 c_571 0
    ((BArray160.get256 c_571 0) `^` (BArray800.get256 a 10)));
    c_571 <-
    (BArray160.set256 c_571 1
    ((BArray160.get256 c_571 1) `^` (BArray800.get256 a 11)));
    c_571 <-
    (BArray160.set256 c_571 2
    ((BArray160.get256 c_571 2) `^` (BArray800.get256 a 12)));
    c_571 <-
    (BArray160.set256 c_571 3
    ((BArray160.get256 c_571 3) `^` (BArray800.get256 a 13)));
    c_571 <-
    (BArray160.set256 c_571 4
    ((BArray160.get256 c_571 4) `^` (BArray800.get256 a 14)));
    c_571 <-
    (BArray160.set256 c_571 0
    ((BArray160.get256 c_571 0) `^` (BArray800.get256 a 15)));
    c_571 <-
    (BArray160.set256 c_571 1
    ((BArray160.get256 c_571 1) `^` (BArray800.get256 a 16)));
    c_571 <-
    (BArray160.set256 c_571 2
    ((BArray160.get256 c_571 2) `^` (BArray800.get256 a 17)));
    c_571 <-
    (BArray160.set256 c_571 3
    ((BArray160.get256 c_571 3) `^` (BArray800.get256 a 18)));
    c_571 <-
    (BArray160.set256 c_571 4
    ((BArray160.get256 c_571 4) `^` (BArray800.get256 a 19)));
    c_571 <-
    (BArray160.set256 c_571 0
    ((BArray160.get256 c_571 0) `^` (BArray800.get256 a 20)));
    c_571 <-
    (BArray160.set256 c_571 1
    ((BArray160.get256 c_571 1) `^` (BArray800.get256 a 21)));
    c_571 <-
    (BArray160.set256 c_571 2
    ((BArray160.get256 c_571 2) `^` (BArray800.get256 a 22)));
    c_571 <-
    (BArray160.set256 c_571 3
    ((BArray160.get256 c_571 3) `^` (BArray800.get256 a 23)));
    c_571 <-
    (BArray160.set256 c_571 4
    ((BArray160.get256 c_571 4) `^` (BArray800.get256 a 24)));
    d_619 <- (BArray160.set256 d_619 0 (BArray160.get256 c_571 1));
    t_574 <- (VPSLL_4u64 (BArray160.get256 d_619 0) (W128.of_int 1));
    d_619 <-
    (BArray160.set256 d_619 0
    (VPSRL_4u64 (BArray160.get256 d_619 0) (W128.of_int 63)));
    d_619 <-
    (BArray160.set256 d_619 0 ((BArray160.get256 d_619 0) `|` t_574));
    d_619 <-
    (BArray160.set256 d_619 0
    ((BArray160.get256 d_619 0) `^` (BArray160.get256 c_571 4)));
    d_619 <- (BArray160.set256 d_619 1 (BArray160.get256 c_571 2));
    t_577 <- (VPSLL_4u64 (BArray160.get256 d_619 1) (W128.of_int 1));
    d_619 <-
    (BArray160.set256 d_619 1
    (VPSRL_4u64 (BArray160.get256 d_619 1) (W128.of_int 63)));
    d_619 <-
    (BArray160.set256 d_619 1 ((BArray160.get256 d_619 1) `|` t_577));
    d_619 <-
    (BArray160.set256 d_619 1
    ((BArray160.get256 d_619 1) `^` (BArray160.get256 c_571 0)));
    d_619 <- (BArray160.set256 d_619 2 (BArray160.get256 c_571 3));
    t_580 <- (VPSLL_4u64 (BArray160.get256 d_619 2) (W128.of_int 1));
    d_619 <-
    (BArray160.set256 d_619 2
    (VPSRL_4u64 (BArray160.get256 d_619 2) (W128.of_int 63)));
    d_619 <-
    (BArray160.set256 d_619 2 ((BArray160.get256 d_619 2) `|` t_580));
    d_619 <-
    (BArray160.set256 d_619 2
    ((BArray160.get256 d_619 2) `^` (BArray160.get256 c_571 1)));
    d_619 <- (BArray160.set256 d_619 3 (BArray160.get256 c_571 4));
    t_583 <- (VPSLL_4u64 (BArray160.get256 d_619 3) (W128.of_int 1));
    d_619 <-
    (BArray160.set256 d_619 3
    (VPSRL_4u64 (BArray160.get256 d_619 3) (W128.of_int 63)));
    d_619 <-
    (BArray160.set256 d_619 3 ((BArray160.get256 d_619 3) `|` t_583));
    d_619 <-
    (BArray160.set256 d_619 3
    ((BArray160.get256 d_619 3) `^` (BArray160.get256 c_571 2)));
    d_619 <- (BArray160.set256 d_619 4 (BArray160.get256 c_571 0));
    t_586 <- (VPSLL_4u64 (BArray160.get256 d_619 4) (W128.of_int 1));
    d_619 <-
    (BArray160.set256 d_619 4
    (VPSRL_4u64 (BArray160.get256 d_619 4) (W128.of_int 63)));
    d_619 <-
    (BArray160.set256 d_619 4 ((BArray160.get256 d_619 4) `|` t_586));
    d_619 <-
    (BArray160.set256 d_619 4
    ((BArray160.get256 d_619 4) `^` (BArray160.get256 c_571 3)));
    b_606 <- (BArray160.set256 b_606 0 (BArray800.get256 a 0));
    b_606 <-
    (BArray160.set256 b_606 0
    ((BArray160.get256 b_606 0) `^` (BArray160.get256 d_619 0)));
    b_606 <- (BArray160.set256 b_606 1 (BArray800.get256 a 6));
    b_606 <-
    (BArray160.set256 b_606 1
    ((BArray160.get256 b_606 1) `^` (BArray160.get256 d_619 1)));
    t_593 <- (VPSLL_4u64 (BArray160.get256 b_606 1) (W128.of_int 44));
    b_606 <-
    (BArray160.set256 b_606 1
    (VPSRL_4u64 (BArray160.get256 b_606 1) (W128.of_int 20)));
    b_606 <-
    (BArray160.set256 b_606 1 ((BArray160.get256 b_606 1) `|` t_593));
    b_606 <- (BArray160.set256 b_606 2 (BArray800.get256 a 12));
    b_606 <-
    (BArray160.set256 b_606 2
    ((BArray160.get256 b_606 2) `^` (BArray160.get256 d_619 2)));
    t_596 <- (VPSLL_4u64 (BArray160.get256 b_606 2) (W128.of_int 43));
    b_606 <-
    (BArray160.set256 b_606 2
    (VPSRL_4u64 (BArray160.get256 b_606 2) (W128.of_int 21)));
    b_606 <-
    (BArray160.set256 b_606 2 ((BArray160.get256 b_606 2) `|` t_596));
    b_606 <- (BArray160.set256 b_606 3 (BArray800.get256 a 18));
    b_606 <-
    (BArray160.set256 b_606 3
    ((BArray160.get256 b_606 3) `^` (BArray160.get256 d_619 3)));
    t_599 <- (VPSLL_4u64 (BArray160.get256 b_606 3) (W128.of_int 21));
    b_606 <-
    (BArray160.set256 b_606 3
    (VPSRL_4u64 (BArray160.get256 b_606 3) (W128.of_int 43)));
    b_606 <-
    (BArray160.set256 b_606 3 ((BArray160.get256 b_606 3) `|` t_599));
    b_606 <- (BArray160.set256 b_606 4 (BArray800.get256 a 24));
    b_606 <-
    (BArray160.set256 b_606 4
    ((BArray160.get256 b_606 4) `^` (BArray160.get256 d_619 4)));
    t_602 <- (VPSLL_4u64 (BArray160.get256 b_606 4) (W128.of_int 14));
    b_606 <-
    (BArray160.set256 b_606 4
    (VPSRL_4u64 (BArray160.get256 b_606 4) (W128.of_int 50)));
    b_606 <-
    (BArray160.set256 b_606 4 ((BArray160.get256 b_606 4) `|` t_602));
    t_607 <-
    (VPANDN_256 (BArray160.get256 b_606 1) (BArray160.get256 b_606 2));
    t_608 <- (t_607 `^` (BArray160.get256 b_606 0));
    e <- (BArray800.set256 e 0 t_608);
    t_609 <-
    (VPANDN_256 (BArray160.get256 b_606 2) (BArray160.get256 b_606 3));
    t_610 <- (t_609 `^` (BArray160.get256 b_606 1));
    e <- (BArray800.set256 e 1 t_610);
    t_611 <-
    (VPANDN_256 (BArray160.get256 b_606 3) (BArray160.get256 b_606 4));
    t_612 <- (t_611 `^` (BArray160.get256 b_606 2));
    e <- (BArray800.set256 e 2 t_612);
    t_613 <-
    (VPANDN_256 (BArray160.get256 b_606 4) (BArray160.get256 b_606 0));
    t_614 <- (t_613 `^` (BArray160.get256 b_606 3));
    e <- (BArray800.set256 e 3 t_614);
    t_615 <-
    (VPANDN_256 (BArray160.get256 b_606 0) (BArray160.get256 b_606 1));
    t_616 <- (t_615 `^` (BArray160.get256 b_606 4));
    e <- (BArray800.set256 e 4 t_616);
    b_638 <- (BArray160.set256 b_638 0 (BArray800.get256 a 3));
    b_638 <-
    (BArray160.set256 b_638 0
    ((BArray160.get256 b_638 0) `^` (BArray160.get256 d_619 3)));
    t_622 <- (VPSLL_4u64 (BArray160.get256 b_638 0) (W128.of_int 28));
    b_638 <-
    (BArray160.set256 b_638 0
    (VPSRL_4u64 (BArray160.get256 b_638 0) (W128.of_int 36)));
    b_638 <-
    (BArray160.set256 b_638 0 ((BArray160.get256 b_638 0) `|` t_622));
    b_638 <- (BArray160.set256 b_638 1 (BArray800.get256 a 9));
    b_638 <-
    (BArray160.set256 b_638 1
    ((BArray160.get256 b_638 1) `^` (BArray160.get256 d_619 4)));
    t_625 <- (VPSLL_4u64 (BArray160.get256 b_638 1) (W128.of_int 20));
    b_638 <-
    (BArray160.set256 b_638 1
    (VPSRL_4u64 (BArray160.get256 b_638 1) (W128.of_int 44)));
    b_638 <-
    (BArray160.set256 b_638 1 ((BArray160.get256 b_638 1) `|` t_625));
    b_638 <- (BArray160.set256 b_638 2 (BArray800.get256 a 10));
    b_638 <-
    (BArray160.set256 b_638 2
    ((BArray160.get256 b_638 2) `^` (BArray160.get256 d_619 0)));
    t_628 <- (VPSLL_4u64 (BArray160.get256 b_638 2) (W128.of_int 3));
    b_638 <-
    (BArray160.set256 b_638 2
    (VPSRL_4u64 (BArray160.get256 b_638 2) (W128.of_int 61)));
    b_638 <-
    (BArray160.set256 b_638 2 ((BArray160.get256 b_638 2) `|` t_628));
    b_638 <- (BArray160.set256 b_638 3 (BArray800.get256 a 16));
    b_638 <-
    (BArray160.set256 b_638 3
    ((BArray160.get256 b_638 3) `^` (BArray160.get256 d_619 1)));
    t_631 <- (VPSLL_4u64 (BArray160.get256 b_638 3) (W128.of_int 45));
    b_638 <-
    (BArray160.set256 b_638 3
    (VPSRL_4u64 (BArray160.get256 b_638 3) (W128.of_int 19)));
    b_638 <-
    (BArray160.set256 b_638 3 ((BArray160.get256 b_638 3) `|` t_631));
    b_638 <- (BArray160.set256 b_638 4 (BArray800.get256 a 22));
    b_638 <-
    (BArray160.set256 b_638 4
    ((BArray160.get256 b_638 4) `^` (BArray160.get256 d_619 2)));
    t_634 <- (VPSLL_4u64 (BArray160.get256 b_638 4) (W128.of_int 61));
    b_638 <-
    (BArray160.set256 b_638 4
    (VPSRL_4u64 (BArray160.get256 b_638 4) (W128.of_int 3)));
    b_638 <-
    (BArray160.set256 b_638 4 ((BArray160.get256 b_638 4) `|` t_634));
    t_639 <-
    (VPANDN_256 (BArray160.get256 b_638 1) (BArray160.get256 b_638 2));
    t_640 <- (t_639 `^` (BArray160.get256 b_638 0));
    e <- (BArray800.set256 e 5 t_640);
    t_641 <-
    (VPANDN_256 (BArray160.get256 b_638 2) (BArray160.get256 b_638 3));
    t_642 <- (t_641 `^` (BArray160.get256 b_638 1));
    e <- (BArray800.set256 e 6 t_642);
    t_643 <-
    (VPANDN_256 (BArray160.get256 b_638 3) (BArray160.get256 b_638 4));
    t_644 <- (t_643 `^` (BArray160.get256 b_638 2));
    e <- (BArray800.set256 e 7 t_644);
    t_645 <-
    (VPANDN_256 (BArray160.get256 b_638 4) (BArray160.get256 b_638 0));
    t_646 <- (t_645 `^` (BArray160.get256 b_638 3));
    e <- (BArray800.set256 e 8 t_646);
    t_647 <-
    (VPANDN_256 (BArray160.get256 b_638 0) (BArray160.get256 b_638 1));
    t_648 <- (t_647 `^` (BArray160.get256 b_638 4));
    e <- (BArray800.set256 e 9 t_648);
    b_671 <- (BArray160.set256 b_671 0 (BArray800.get256 a 1));
    b_671 <-
    (BArray160.set256 b_671 0
    ((BArray160.get256 b_671 0) `^` (BArray160.get256 d_619 1)));
    t_655 <- (VPSLL_4u64 (BArray160.get256 b_671 0) (W128.of_int 1));
    b_671 <-
    (BArray160.set256 b_671 0
    (VPSRL_4u64 (BArray160.get256 b_671 0) (W128.of_int 63)));
    b_671 <-
    (BArray160.set256 b_671 0 ((BArray160.get256 b_671 0) `|` t_655));
    b_671 <- (BArray160.set256 b_671 1 (BArray800.get256 a 7));
    b_671 <-
    (BArray160.set256 b_671 1
    ((BArray160.get256 b_671 1) `^` (BArray160.get256 d_619 2)));
    t_658 <- (VPSLL_4u64 (BArray160.get256 b_671 1) (W128.of_int 6));
    b_671 <-
    (BArray160.set256 b_671 1
    (VPSRL_4u64 (BArray160.get256 b_671 1) (W128.of_int 58)));
    b_671 <-
    (BArray160.set256 b_671 1 ((BArray160.get256 b_671 1) `|` t_658));
    b_671 <- (BArray160.set256 b_671 2 (BArray800.get256 a 13));
    b_671 <-
    (BArray160.set256 b_671 2
    ((BArray160.get256 b_671 2) `^` (BArray160.get256 d_619 3)));
    t_661 <- (VPSLL_4u64 (BArray160.get256 b_671 2) (W128.of_int 25));
    b_671 <-
    (BArray160.set256 b_671 2
    (VPSRL_4u64 (BArray160.get256 b_671 2) (W128.of_int 39)));
    b_671 <-
    (BArray160.set256 b_671 2 ((BArray160.get256 b_671 2) `|` t_661));
    b_671 <- (BArray160.set256 b_671 3 (BArray800.get256 a 19));
    b_671 <-
    (BArray160.set256 b_671 3
    ((BArray160.get256 b_671 3) `^` (BArray160.get256 d_619 4)));
    b_671 <-
    (BArray160.set256 b_671 3 (VPSHUFB_256 (BArray160.get256 b_671 3) r8));
    b_671 <- (BArray160.set256 b_671 4 (BArray800.get256 a 20));
    b_671 <-
    (BArray160.set256 b_671 4
    ((BArray160.get256 b_671 4) `^` (BArray160.get256 d_619 0)));
    t_667 <- (VPSLL_4u64 (BArray160.get256 b_671 4) (W128.of_int 18));
    b_671 <-
    (BArray160.set256 b_671 4
    (VPSRL_4u64 (BArray160.get256 b_671 4) (W128.of_int 46)));
    b_671 <-
    (BArray160.set256 b_671 4 ((BArray160.get256 b_671 4) `|` t_667));
    t_672 <-
    (VPANDN_256 (BArray160.get256 b_671 1) (BArray160.get256 b_671 2));
    t_673 <- (t_672 `^` (BArray160.get256 b_671 0));
    e <- (BArray800.set256 e 10 t_673);
    t_674 <-
    (VPANDN_256 (BArray160.get256 b_671 2) (BArray160.get256 b_671 3));
    t_675 <- (t_674 `^` (BArray160.get256 b_671 1));
    e <- (BArray800.set256 e 11 t_675);
    t_676 <-
    (VPANDN_256 (BArray160.get256 b_671 3) (BArray160.get256 b_671 4));
    t_677 <- (t_676 `^` (BArray160.get256 b_671 2));
    e <- (BArray800.set256 e 12 t_677);
    t_678 <-
    (VPANDN_256 (BArray160.get256 b_671 4) (BArray160.get256 b_671 0));
    t_679 <- (t_678 `^` (BArray160.get256 b_671 3));
    e <- (BArray800.set256 e 13 t_679);
    t_680 <-
    (VPANDN_256 (BArray160.get256 b_671 0) (BArray160.get256 b_671 1));
    t_681 <- (t_680 `^` (BArray160.get256 b_671 4));
    e <- (BArray800.set256 e 14 t_681);
    b_704 <- (BArray160.set256 b_704 0 (BArray800.get256 a 4));
    b_704 <-
    (BArray160.set256 b_704 0
    ((BArray160.get256 b_704 0) `^` (BArray160.get256 d_619 4)));
    t_688 <- (VPSLL_4u64 (BArray160.get256 b_704 0) (W128.of_int 27));
    b_704 <-
    (BArray160.set256 b_704 0
    (VPSRL_4u64 (BArray160.get256 b_704 0) (W128.of_int 37)));
    b_704 <-
    (BArray160.set256 b_704 0 ((BArray160.get256 b_704 0) `|` t_688));
    b_704 <- (BArray160.set256 b_704 1 (BArray800.get256 a 5));
    b_704 <-
    (BArray160.set256 b_704 1
    ((BArray160.get256 b_704 1) `^` (BArray160.get256 d_619 0)));
    t_691 <- (VPSLL_4u64 (BArray160.get256 b_704 1) (W128.of_int 36));
    b_704 <-
    (BArray160.set256 b_704 1
    (VPSRL_4u64 (BArray160.get256 b_704 1) (W128.of_int 28)));
    b_704 <-
    (BArray160.set256 b_704 1 ((BArray160.get256 b_704 1) `|` t_691));
    b_704 <- (BArray160.set256 b_704 2 (BArray800.get256 a 11));
    b_704 <-
    (BArray160.set256 b_704 2
    ((BArray160.get256 b_704 2) `^` (BArray160.get256 d_619 1)));
    t_694 <- (VPSLL_4u64 (BArray160.get256 b_704 2) (W128.of_int 10));
    b_704 <-
    (BArray160.set256 b_704 2
    (VPSRL_4u64 (BArray160.get256 b_704 2) (W128.of_int 54)));
    b_704 <-
    (BArray160.set256 b_704 2 ((BArray160.get256 b_704 2) `|` t_694));
    b_704 <- (BArray160.set256 b_704 3 (BArray800.get256 a 17));
    b_704 <-
    (BArray160.set256 b_704 3
    ((BArray160.get256 b_704 3) `^` (BArray160.get256 d_619 2)));
    t_697 <- (VPSLL_4u64 (BArray160.get256 b_704 3) (W128.of_int 15));
    b_704 <-
    (BArray160.set256 b_704 3
    (VPSRL_4u64 (BArray160.get256 b_704 3) (W128.of_int 49)));
    b_704 <-
    (BArray160.set256 b_704 3 ((BArray160.get256 b_704 3) `|` t_697));
    b_704 <- (BArray160.set256 b_704 4 (BArray800.get256 a 23));
    b_704 <-
    (BArray160.set256 b_704 4
    ((BArray160.get256 b_704 4) `^` (BArray160.get256 d_619 3)));
    b_704 <-
    (BArray160.set256 b_704 4 (VPSHUFB_256 (BArray160.get256 b_704 4) r56));
    t_705 <-
    (VPANDN_256 (BArray160.get256 b_704 1) (BArray160.get256 b_704 2));
    t_706 <- (t_705 `^` (BArray160.get256 b_704 0));
    e <- (BArray800.set256 e 15 t_706);
    t_707 <-
    (VPANDN_256 (BArray160.get256 b_704 2) (BArray160.get256 b_704 3));
    t_708 <- (t_707 `^` (BArray160.get256 b_704 1));
    e <- (BArray800.set256 e 16 t_708);
    t_709 <-
    (VPANDN_256 (BArray160.get256 b_704 3) (BArray160.get256 b_704 4));
    t_710 <- (t_709 `^` (BArray160.get256 b_704 2));
    e <- (BArray800.set256 e 17 t_710);
    t_711 <-
    (VPANDN_256 (BArray160.get256 b_704 4) (BArray160.get256 b_704 0));
    t_712 <- (t_711 `^` (BArray160.get256 b_704 3));
    e <- (BArray800.set256 e 18 t_712);
    t_713 <-
    (VPANDN_256 (BArray160.get256 b_704 0) (BArray160.get256 b_704 1));
    t_714 <- (t_713 `^` (BArray160.get256 b_704 4));
    e <- (BArray800.set256 e 19 t_714);
    b_736 <- (BArray160.set256 b_736 0 (BArray800.get256 a 2));
    b_736 <-
    (BArray160.set256 b_736 0
    ((BArray160.get256 b_736 0) `^` (BArray160.get256 d_619 2)));
    t_720 <- (VPSLL_4u64 (BArray160.get256 b_736 0) (W128.of_int 62));
    b_736 <-
    (BArray160.set256 b_736 0
    (VPSRL_4u64 (BArray160.get256 b_736 0) (W128.of_int 2)));
    b_736 <-
    (BArray160.set256 b_736 0 ((BArray160.get256 b_736 0) `|` t_720));
    b_736 <- (BArray160.set256 b_736 1 (BArray800.get256 a 8));
    b_736 <-
    (BArray160.set256 b_736 1
    ((BArray160.get256 b_736 1) `^` (BArray160.get256 d_619 3)));
    t_723 <- (VPSLL_4u64 (BArray160.get256 b_736 1) (W128.of_int 55));
    b_736 <-
    (BArray160.set256 b_736 1
    (VPSRL_4u64 (BArray160.get256 b_736 1) (W128.of_int 9)));
    b_736 <-
    (BArray160.set256 b_736 1 ((BArray160.get256 b_736 1) `|` t_723));
    b_736 <- (BArray160.set256 b_736 2 (BArray800.get256 a 14));
    b_736 <-
    (BArray160.set256 b_736 2
    ((BArray160.get256 b_736 2) `^` (BArray160.get256 d_619 4)));
    t_726 <- (VPSLL_4u64 (BArray160.get256 b_736 2) (W128.of_int 39));
    b_736 <-
    (BArray160.set256 b_736 2
    (VPSRL_4u64 (BArray160.get256 b_736 2) (W128.of_int 25)));
    b_736 <-
    (BArray160.set256 b_736 2 ((BArray160.get256 b_736 2) `|` t_726));
    b_736 <- (BArray160.set256 b_736 3 (BArray800.get256 a 15));
    b_736 <-
    (BArray160.set256 b_736 3
    ((BArray160.get256 b_736 3) `^` (BArray160.get256 d_619 0)));
    t_729 <- (VPSLL_4u64 (BArray160.get256 b_736 3) (W128.of_int 41));
    b_736 <-
    (BArray160.set256 b_736 3
    (VPSRL_4u64 (BArray160.get256 b_736 3) (W128.of_int 23)));
    b_736 <-
    (BArray160.set256 b_736 3 ((BArray160.get256 b_736 3) `|` t_729));
    b_736 <- (BArray160.set256 b_736 4 (BArray800.get256 a 21));
    b_736 <-
    (BArray160.set256 b_736 4
    ((BArray160.get256 b_736 4) `^` (BArray160.get256 d_619 1)));
    t_732 <- (VPSLL_4u64 (BArray160.get256 b_736 4) (W128.of_int 2));
    b_736 <-
    (BArray160.set256 b_736 4
    (VPSRL_4u64 (BArray160.get256 b_736 4) (W128.of_int 62)));
    b_736 <-
    (BArray160.set256 b_736 4 ((BArray160.get256 b_736 4) `|` t_732));
    t_737 <-
    (VPANDN_256 (BArray160.get256 b_736 1) (BArray160.get256 b_736 2));
    t_738 <- (t_737 `^` (BArray160.get256 b_736 0));
    e <- (BArray800.set256 e 20 t_738);
    t_739 <-
    (VPANDN_256 (BArray160.get256 b_736 2) (BArray160.get256 b_736 3));
    t_740 <- (t_739 `^` (BArray160.get256 b_736 1));
    e <- (BArray800.set256 e 21 t_740);
    t_741 <-
    (VPANDN_256 (BArray160.get256 b_736 3) (BArray160.get256 b_736 4));
    t_742 <- (t_741 `^` (BArray160.get256 b_736 2));
    e <- (BArray800.set256 e 22 t_742);
    t_743 <-
    (VPANDN_256 (BArray160.get256 b_736 4) (BArray160.get256 b_736 0));
    t_744 <- (t_743 `^` (BArray160.get256 b_736 3));
    e <- (BArray800.set256 e 23 t_744);
    t_745 <-
    (VPANDN_256 (BArray160.get256 b_736 0) (BArray160.get256 b_736 1));
    t_746 <- (t_745 `^` (BArray160.get256 b_736 4));
    e <- (BArray800.set256 e 24 t_746);
    return e;
  }
  proc __keccakf1600_avx2x4_ref (a:BArray800.t) : BArray800.t = {
    var rC:BArray192.t;
    var s_e:BArray800.t;
    var e:BArray800.t;
    var r8:W256.t;
    var r56:W256.t;
    var rc:W256.t;
    var t:W256.t;
    var c:int;
    rC <- witness;
    e <- witness;
    s_e <- witness;
    rC <- kECCAK1600_RC;
    e <- s_e;
    r8 <- (BArray32.get256 rOL8 0);
    r56 <- (BArray32.get256 rOL56 0);
    c <- 0;
    while ((c < 24)) {
      rc <- (VPBROADCAST_4u64 (BArray192.get64 rC c));
      e <@ _keccakf1600_4x_pround_ref (e, a, r8, r56);
      t <- (rc `^` (BArray800.get256 e 0));
      e <- (BArray800.set256 e 0 t);
      (a, e) <- (swap_ e a);
      rc <- (VPBROADCAST_4u64 (BArray192.get64 rC (c + 1)));
      a <@ _keccakf1600_4x_pround_ref (a, e, r8, r56);
      t <- (rc `^` (BArray800.get256 a 0));
      a <- (BArray800.set256 a 0 t);
      (a, e) <- (swap_ e a);
      c <- (c + 2);
    }
    return a;
  }
  proc _keccakf1600_avx2x4_ref (a:BArray800.t) : BArray800.t = {
    
    a <@ __keccakf1600_avx2x4_ref (a);
    return a;
  }
  proc __rol_4u64_rho56 (a:W256.t) : W256.t = {
    var r:W256.t;
    r <- (VPSHUFB_256 a (BArray32.get256 rOL56 0));
    return r;
  }
  proc __rol_4u64_rho8 (a:W256.t) : W256.t = {
    var r:W256.t;
    r <- (VPSHUFB_256 a (BArray32.get256 rOL8 0));
    return r;
  }
  proc __rol_4u64 (a:W256.t, o:int) : W256.t = {
    var r:W256.t;
    var t256:W256.t;
    r <- (VPSLL_4u64 a (W128.of_int o));
    t256 <- (VPSRL_4u64 a (W128.of_int (64 - o)));
    r <- (r `|` t256);
    return r;
  }
  proc __prepare_theta (a_4x:BArray800.t) : W256.t * W256.t * W256.t *
                                            W256.t * W256.t = {
    var ca:W256.t;
    var ce:W256.t;
    var ci:W256.t;
    var co:W256.t;
    var cu:W256.t;
    ca <- (BArray800.get256 a_4x 20);
    ca <- (ca `^` (BArray800.get256 a_4x 15));
    ca <- (ca `^` (BArray800.get256 a_4x 10));
    ca <- (ca `^` (BArray800.get256 a_4x 5));
    ca <- (ca `^` (BArray800.get256 a_4x 0));
    ce <- (BArray800.get256 a_4x 21);
    ce <- (ce `^` (BArray800.get256 a_4x 16));
    ce <- (ce `^` (BArray800.get256 a_4x 11));
    ce <- (ce `^` (BArray800.get256 a_4x 6));
    ce <- (ce `^` (BArray800.get256 a_4x 1));
    ci <- (BArray800.get256 a_4x 22);
    ci <- (ci `^` (BArray800.get256 a_4x 17));
    ci <- (ci `^` (BArray800.get256 a_4x 12));
    ci <- (ci `^` (BArray800.get256 a_4x 7));
    ci <- (ci `^` (BArray800.get256 a_4x 2));
    co <- (BArray800.get256 a_4x 23);
    co <- (co `^` (BArray800.get256 a_4x 18));
    co <- (co `^` (BArray800.get256 a_4x 13));
    co <- (co `^` (BArray800.get256 a_4x 8));
    co <- (co `^` (BArray800.get256 a_4x 3));
    cu <- (BArray800.get256 a_4x 24);
    cu <- (cu `^` (BArray800.get256 a_4x 19));
    cu <- (cu `^` (BArray800.get256 a_4x 14));
    cu <- (cu `^` (BArray800.get256 a_4x 9));
    cu <- (cu `^` (BArray800.get256 a_4x 4));
    return (ca, ce, ci, co, cu);
  }
  proc __first (ca:W256.t, ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t) : 
  W256.t * W256.t * W256.t * W256.t * W256.t = {
    var da:W256.t;
    var de:W256.t;
    var di:W256.t;
    var do_0:W256.t;
    var du:W256.t;
    var ce1:W256.t;
    var ci1:W256.t;
    var co1:W256.t;
    var cu1:W256.t;
    var ca1:W256.t;
    ce1 <@ __rol_4u64 (ce, 1);
    da <- (cu `^` ce1);
    ci1 <@ __rol_4u64 (ci, 1);
    de <- (ca `^` ci1);
    co1 <@ __rol_4u64 (co, 1);
    di <- (ce `^` co1);
    cu1 <@ __rol_4u64 (cu, 1);
    do_0 <- (ci `^` cu1);
    ca1 <@ __rol_4u64 (ca, 1);
    du <- (co `^` ca1);
    return (da, de, di, do_0, du);
  }
  proc __second_even (a_4x:BArray800.t, e_4x:BArray800.t, rc_index:W256.t,
                      ca:W256.t, ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t,
                      da:W256.t, de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bba:W256.t;
    var bbe:W256.t;
    var bbi:W256.t;
    var bbo:W256.t;
    var bbu:W256.t;
    t256 <- (BArray800.get256 a_4x 0);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 0 t256);
    bba <- t256;
    t256 <- (BArray800.get256 a_4x 6);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 6 t256);
    bbe <@ __rol_4u64 (t256, 44);
    t256 <- (BArray800.get256 a_4x 12);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 12 t256);
    bbi <@ __rol_4u64 (t256, 43);
    t256 <- (VPANDN_256 bbe bbi);
    t256 <- (t256 `^` bba);
    t256 <- (t256 `^` rc_index);
    e_4x <- (BArray800.set256 e_4x 0 t256);
    ca <- t256;
    t256 <- (BArray800.get256 a_4x 18);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 18 t256);
    bbo <@ __rol_4u64 (t256, 21);
    t256 <- (VPANDN_256 bbi bbo);
    t256 <- (t256 `^` bbe);
    e_4x <- (BArray800.set256 e_4x 1 t256);
    ce <- t256;
    t256 <- (BArray800.get256 a_4x 24);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 24 t256);
    bbu <@ __rol_4u64 (t256, 14);
    t256 <- (VPANDN_256 bbo bbu);
    t256 <- (t256 `^` bbi);
    e_4x <- (BArray800.set256 e_4x 2 t256);
    ci <- t256;
    t256 <- (VPANDN_256 bbu bba);
    t256 <- (t256 `^` bbo);
    e_4x <- (BArray800.set256 e_4x 3 t256);
    co <- t256;
    t256 <- (VPANDN_256 bba bbe);
    t256 <- (t256 `^` bbu);
    e_4x <- (BArray800.set256 e_4x 4 t256);
    cu <- t256;
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __third_even (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t,
                     ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bga:W256.t;
    var bge:W256.t;
    var bgi:W256.t;
    var bgo:W256.t;
    var bgu:W256.t;
    t256 <- (BArray800.get256 a_4x 3);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 3 t256);
    bga <@ __rol_4u64 (t256, 28);
    t256 <- (BArray800.get256 a_4x 9);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 9 t256);
    bge <@ __rol_4u64 (t256, 20);
    t256 <- (BArray800.get256 a_4x 10);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 10 t256);
    bgi <@ __rol_4u64 (t256, 3);
    t256 <- (VPANDN_256 bge bgi);
    t256 <- (t256 `^` bga);
    e_4x <- (BArray800.set256 e_4x 5 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 16);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 16 t256);
    bgo <@ __rol_4u64 (t256, 45);
    t256 <- (VPANDN_256 bgi bgo);
    t256 <- (t256 `^` bge);
    e_4x <- (BArray800.set256 e_4x 6 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 22);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 22 t256);
    bgu <@ __rol_4u64 (t256, 61);
    t256 <- (VPANDN_256 bgo bgu);
    t256 <- (t256 `^` bgi);
    e_4x <- (BArray800.set256 e_4x 7 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bgu bga);
    t256 <- (t256 `^` bgo);
    e_4x <- (BArray800.set256 e_4x 8 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bga bge);
    t256 <- (t256 `^` bgu);
    e_4x <- (BArray800.set256 e_4x 9 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __fourth_even (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t,
                      ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t, da:W256.t,
                      de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bka:W256.t;
    var bke:W256.t;
    var bki:W256.t;
    var bko:W256.t;
    var bku:W256.t;
    t256 <- (BArray800.get256 a_4x 1);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 1 t256);
    bka <@ __rol_4u64 (t256, 1);
    t256 <- (BArray800.get256 a_4x 7);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 7 t256);
    bke <@ __rol_4u64 (t256, 6);
    t256 <- (BArray800.get256 a_4x 13);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 13 t256);
    bki <@ __rol_4u64 (t256, 25);
    t256 <- (VPANDN_256 bke bki);
    t256 <- (t256 `^` bka);
    e_4x <- (BArray800.set256 e_4x 10 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 19);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 19 t256);
    bko <@ __rol_4u64_rho8 (t256);
    t256 <- (VPANDN_256 bki bko);
    t256 <- (t256 `^` bke);
    e_4x <- (BArray800.set256 e_4x 11 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 20);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 20 t256);
    bku <@ __rol_4u64 (t256, 18);
    t256 <- (VPANDN_256 bko bku);
    t256 <- (t256 `^` bki);
    e_4x <- (BArray800.set256 e_4x 12 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bku bka);
    t256 <- (t256 `^` bko);
    e_4x <- (BArray800.set256 e_4x 13 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bka bke);
    t256 <- (t256 `^` bku);
    e_4x <- (BArray800.set256 e_4x 14 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __fifth_even (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t,
                     ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bma:W256.t;
    var bme:W256.t;
    var bmi:W256.t;
    var bmo:W256.t;
    var bmu:W256.t;
    t256 <- (BArray800.get256 a_4x 4);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 4 t256);
    bma <@ __rol_4u64 (t256, 27);
    t256 <- (BArray800.get256 a_4x 5);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 5 t256);
    bme <@ __rol_4u64 (t256, 36);
    t256 <- (BArray800.get256 a_4x 11);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 11 t256);
    bmi <@ __rol_4u64 (t256, 10);
    t256 <- (VPANDN_256 bme bmi);
    t256 <- (t256 `^` bma);
    e_4x <- (BArray800.set256 e_4x 15 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 17);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 17 t256);
    bmo <@ __rol_4u64 (t256, 15);
    t256 <- (VPANDN_256 bmi bmo);
    t256 <- (t256 `^` bme);
    e_4x <- (BArray800.set256 e_4x 16 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 23);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 23 t256);
    bmu <@ __rol_4u64_rho56 (t256);
    t256 <- (VPANDN_256 bmo bmu);
    t256 <- (t256 `^` bmi);
    e_4x <- (BArray800.set256 e_4x 17 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bmu bma);
    t256 <- (t256 `^` bmo);
    e_4x <- (BArray800.set256 e_4x 18 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bma bme);
    t256 <- (t256 `^` bmu);
    e_4x <- (BArray800.set256 e_4x 19 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __sixth_even (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t,
                     ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bsa:W256.t;
    var bse:W256.t;
    var bsi:W256.t;
    var bso:W256.t;
    var bsu:W256.t;
    t256 <- (BArray800.get256 a_4x 2);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 2 t256);
    bsa <@ __rol_4u64 (t256, 62);
    t256 <- (BArray800.get256 a_4x 8);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 8 t256);
    bse <@ __rol_4u64 (t256, 55);
    t256 <- (BArray800.get256 a_4x 14);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 14 t256);
    bsi <@ __rol_4u64 (t256, 39);
    t256 <- (VPANDN_256 bse bsi);
    t256 <- (t256 `^` bsa);
    e_4x <- (BArray800.set256 e_4x 20 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 15);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 15 t256);
    bso <@ __rol_4u64 (t256, 41);
    t256 <- (VPANDN_256 bsi bso);
    t256 <- (t256 `^` bse);
    e_4x <- (BArray800.set256 e_4x 21 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 21);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 21 t256);
    bsu <@ __rol_4u64 (t256, 2);
    t256 <- (VPANDN_256 bso bsu);
    t256 <- (t256 `^` bsi);
    e_4x <- (BArray800.set256 e_4x 22 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bsu bsa);
    t256 <- (t256 `^` bso);
    e_4x <- (BArray800.set256 e_4x 23 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bsa bse);
    t256 <- (t256 `^` bsu);
    e_4x <- (BArray800.set256 e_4x 24 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __second_odd (a_4x:BArray800.t, e_4x:BArray800.t, rc_index:W256.t,
                     ca:W256.t, ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t,
                     da:W256.t, de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bba:W256.t;
    var bbe:W256.t;
    var bbi:W256.t;
    var bbo:W256.t;
    var bbu:W256.t;
    t256 <- (BArray800.get256 a_4x 0);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 0 t256);
    bba <- t256;
    t256 <- (BArray800.get256 a_4x 6);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 6 t256);
    bbe <@ __rol_4u64 (t256, 44);
    t256 <- (BArray800.get256 a_4x 12);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 12 t256);
    bbi <@ __rol_4u64 (t256, 43);
    t256 <- (VPANDN_256 bbe bbi);
    t256 <- (t256 `^` bba);
    t256 <- (t256 `^` rc_index);
    e_4x <- (BArray800.set256 e_4x 0 t256);
    ca <- t256;
    t256 <- (BArray800.get256 a_4x 18);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 18 t256);
    bbo <@ __rol_4u64 (t256, 21);
    t256 <- (VPANDN_256 bbi bbo);
    t256 <- (t256 `^` bbe);
    e_4x <- (BArray800.set256 e_4x 1 t256);
    ce <- t256;
    t256 <- (BArray800.get256 a_4x 24);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 24 t256);
    bbu <@ __rol_4u64 (t256, 14);
    t256 <- (VPANDN_256 bbo bbu);
    t256 <- (t256 `^` bbi);
    e_4x <- (BArray800.set256 e_4x 2 t256);
    ci <- t256;
    t256 <- (VPANDN_256 bbu bba);
    t256 <- (t256 `^` bbo);
    e_4x <- (BArray800.set256 e_4x 3 t256);
    co <- t256;
    t256 <- (VPANDN_256 bba bbe);
    t256 <- (t256 `^` bbu);
    e_4x <- (BArray800.set256 e_4x 4 t256);
    cu <- t256;
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __third_odd (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t, ce:W256.t,
                    ci:W256.t, co:W256.t, cu:W256.t, da:W256.t, de:W256.t,
                    di:W256.t, do_0:W256.t, du:W256.t) : BArray800.t *
                                                         BArray800.t *
                                                         W256.t * W256.t *
                                                         W256.t * W256.t *
                                                         W256.t = {
    var t256:W256.t;
    var bga:W256.t;
    var bge:W256.t;
    var bgi:W256.t;
    var bgo:W256.t;
    var bgu:W256.t;
    t256 <- (BArray800.get256 a_4x 3);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 3 t256);
    bga <@ __rol_4u64 (t256, 28);
    t256 <- (BArray800.get256 a_4x 9);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 9 t256);
    bge <@ __rol_4u64 (t256, 20);
    t256 <- (BArray800.get256 a_4x 10);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 10 t256);
    bgi <@ __rol_4u64 (t256, 3);
    t256 <- (VPANDN_256 bge bgi);
    t256 <- (t256 `^` bga);
    e_4x <- (BArray800.set256 e_4x 5 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 16);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 16 t256);
    bgo <@ __rol_4u64 (t256, 45);
    t256 <- (VPANDN_256 bgi bgo);
    t256 <- (t256 `^` bge);
    e_4x <- (BArray800.set256 e_4x 6 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 22);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 22 t256);
    bgu <@ __rol_4u64 (t256, 61);
    t256 <- (VPANDN_256 bgo bgu);
    t256 <- (t256 `^` bgi);
    e_4x <- (BArray800.set256 e_4x 7 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bgu bga);
    t256 <- (t256 `^` bgo);
    e_4x <- (BArray800.set256 e_4x 8 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bga bge);
    t256 <- (t256 `^` bgu);
    e_4x <- (BArray800.set256 e_4x 9 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __fourth_odd (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t,
                     ce:W256.t, ci:W256.t, co:W256.t, cu:W256.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var t256:W256.t;
    var bka:W256.t;
    var bke:W256.t;
    var bki:W256.t;
    var bko:W256.t;
    var bku:W256.t;
    t256 <- (BArray800.get256 a_4x 1);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 1 t256);
    bka <@ __rol_4u64 (t256, 1);
    t256 <- (BArray800.get256 a_4x 7);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 7 t256);
    bke <@ __rol_4u64 (t256, 6);
    t256 <- (BArray800.get256 a_4x 13);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 13 t256);
    bki <@ __rol_4u64 (t256, 25);
    t256 <- (VPANDN_256 bke bki);
    t256 <- (t256 `^` bka);
    e_4x <- (BArray800.set256 e_4x 10 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 19);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 19 t256);
    bko <@ __rol_4u64_rho8 (t256);
    t256 <- (VPANDN_256 bki bko);
    t256 <- (t256 `^` bke);
    e_4x <- (BArray800.set256 e_4x 11 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 20);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 20 t256);
    bku <@ __rol_4u64 (t256, 18);
    t256 <- (VPANDN_256 bko bku);
    t256 <- (t256 `^` bki);
    e_4x <- (BArray800.set256 e_4x 12 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bku bka);
    t256 <- (t256 `^` bko);
    e_4x <- (BArray800.set256 e_4x 13 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bka bke);
    t256 <- (t256 `^` bku);
    e_4x <- (BArray800.set256 e_4x 14 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __fifth_odd (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t, ce:W256.t,
                    ci:W256.t, co:W256.t, cu:W256.t, da:W256.t, de:W256.t,
                    di:W256.t, do_0:W256.t, du:W256.t) : BArray800.t *
                                                         BArray800.t *
                                                         W256.t * W256.t *
                                                         W256.t * W256.t *
                                                         W256.t = {
    var t256:W256.t;
    var bma:W256.t;
    var bme:W256.t;
    var bmi:W256.t;
    var bmo:W256.t;
    var bmu:W256.t;
    t256 <- (BArray800.get256 a_4x 4);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 4 t256);
    bma <@ __rol_4u64 (t256, 27);
    t256 <- (BArray800.get256 a_4x 5);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 5 t256);
    bme <@ __rol_4u64 (t256, 36);
    t256 <- (BArray800.get256 a_4x 11);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 11 t256);
    bmi <@ __rol_4u64 (t256, 10);
    t256 <- (VPANDN_256 bme bmi);
    t256 <- (t256 `^` bma);
    e_4x <- (BArray800.set256 e_4x 15 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 17);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 17 t256);
    bmo <@ __rol_4u64 (t256, 15);
    t256 <- (VPANDN_256 bmi bmo);
    t256 <- (t256 `^` bme);
    e_4x <- (BArray800.set256 e_4x 16 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 23);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 23 t256);
    bmu <@ __rol_4u64_rho56 (t256);
    t256 <- (VPANDN_256 bmo bmu);
    t256 <- (t256 `^` bmi);
    e_4x <- (BArray800.set256 e_4x 17 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bmu bma);
    t256 <- (t256 `^` bmo);
    e_4x <- (BArray800.set256 e_4x 18 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bma bme);
    t256 <- (t256 `^` bmu);
    e_4x <- (BArray800.set256 e_4x 19 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __sixth_odd (a_4x:BArray800.t, e_4x:BArray800.t, ca:W256.t, ce:W256.t,
                    ci:W256.t, co:W256.t, cu:W256.t, da:W256.t, de:W256.t,
                    di:W256.t, do_0:W256.t, du:W256.t) : BArray800.t *
                                                         BArray800.t *
                                                         W256.t * W256.t *
                                                         W256.t * W256.t *
                                                         W256.t = {
    var t256:W256.t;
    var bsa:W256.t;
    var bse:W256.t;
    var bsi:W256.t;
    var bso:W256.t;
    var bsu:W256.t;
    t256 <- (BArray800.get256 a_4x 2);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 2 t256);
    bsa <@ __rol_4u64 (t256, 62);
    t256 <- (BArray800.get256 a_4x 8);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 8 t256);
    bse <@ __rol_4u64 (t256, 55);
    t256 <- (BArray800.get256 a_4x 14);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 14 t256);
    bsi <@ __rol_4u64 (t256, 39);
    t256 <- (VPANDN_256 bse bsi);
    t256 <- (t256 `^` bsa);
    e_4x <- (BArray800.set256 e_4x 20 t256);
    ca <- (ca `^` t256);
    t256 <- (BArray800.get256 a_4x 15);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 15 t256);
    bso <@ __rol_4u64 (t256, 41);
    t256 <- (VPANDN_256 bsi bso);
    t256 <- (t256 `^` bse);
    e_4x <- (BArray800.set256 e_4x 21 t256);
    ce <- (ce `^` t256);
    t256 <- (BArray800.get256 a_4x 21);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 21 t256);
    bsu <@ __rol_4u64 (t256, 2);
    t256 <- (VPANDN_256 bso bsu);
    t256 <- (t256 `^` bsi);
    e_4x <- (BArray800.set256 e_4x 22 t256);
    ci <- (ci `^` t256);
    t256 <- (VPANDN_256 bsu bsa);
    t256 <- (t256 `^` bso);
    e_4x <- (BArray800.set256 e_4x 23 t256);
    co <- (co `^` t256);
    t256 <- (VPANDN_256 bsa bse);
    t256 <- (t256 `^` bsu);
    e_4x <- (BArray800.set256 e_4x 24 t256);
    cu <- (cu `^` t256);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __second_last (a_4x:BArray800.t, e_4x:BArray800.t, rc_index:W256.t,
                      da:W256.t, de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t = {
    var t256:W256.t;
    var bba:W256.t;
    var bbe:W256.t;
    var bbi:W256.t;
    var bbo:W256.t;
    var bbu:W256.t;
    t256 <- (BArray800.get256 a_4x 0);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 0 t256);
    bba <- t256;
    t256 <- (BArray800.get256 a_4x 6);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 6 t256);
    bbe <@ __rol_4u64 (t256, 44);
    t256 <- (BArray800.get256 a_4x 12);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 12 t256);
    bbi <@ __rol_4u64 (t256, 43);
    t256 <- (VPANDN_256 bbe bbi);
    t256 <- (t256 `^` bba);
    t256 <- (t256 `^` rc_index);
    e_4x <- (BArray800.set256 e_4x 0 t256);
    t256 <- (BArray800.get256 a_4x 18);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 18 t256);
    bbo <@ __rol_4u64 (t256, 21);
    t256 <- (VPANDN_256 bbi bbo);
    t256 <- (t256 `^` bbe);
    e_4x <- (BArray800.set256 e_4x 1 t256);
    t256 <- (BArray800.get256 a_4x 24);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 24 t256);
    bbu <@ __rol_4u64 (t256, 14);
    t256 <- (VPANDN_256 bbo bbu);
    t256 <- (t256 `^` bbi);
    e_4x <- (BArray800.set256 e_4x 2 t256);
    t256 <- (VPANDN_256 bbu bba);
    t256 <- (t256 `^` bbo);
    e_4x <- (BArray800.set256 e_4x 3 t256);
    t256 <- (VPANDN_256 bba bbe);
    t256 <- (t256 `^` bbu);
    e_4x <- (BArray800.set256 e_4x 4 t256);
    return (a_4x, e_4x);
  }
  proc __third_last (a_4x:BArray800.t, e_4x:BArray800.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t = {
    var t256:W256.t;
    var bga:W256.t;
    var bge:W256.t;
    var bgi:W256.t;
    var bgo:W256.t;
    var bgu:W256.t;
    t256 <- (BArray800.get256 a_4x 3);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 3 t256);
    bga <@ __rol_4u64 (t256, 28);
    t256 <- (BArray800.get256 a_4x 9);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 9 t256);
    bge <@ __rol_4u64 (t256, 20);
    t256 <- (BArray800.get256 a_4x 10);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 10 t256);
    bgi <@ __rol_4u64 (t256, 3);
    t256 <- (VPANDN_256 bge bgi);
    t256 <- (t256 `^` bga);
    e_4x <- (BArray800.set256 e_4x 5 t256);
    t256 <- (BArray800.get256 a_4x 16);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 16 t256);
    bgo <@ __rol_4u64 (t256, 45);
    t256 <- (VPANDN_256 bgi bgo);
    t256 <- (t256 `^` bge);
    e_4x <- (BArray800.set256 e_4x 6 t256);
    t256 <- (BArray800.get256 a_4x 22);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 22 t256);
    bgu <@ __rol_4u64 (t256, 61);
    t256 <- (VPANDN_256 bgo bgu);
    t256 <- (t256 `^` bgi);
    e_4x <- (BArray800.set256 e_4x 7 t256);
    t256 <- (VPANDN_256 bgu bga);
    t256 <- (t256 `^` bgo);
    e_4x <- (BArray800.set256 e_4x 8 t256);
    t256 <- (VPANDN_256 bga bge);
    t256 <- (t256 `^` bgu);
    e_4x <- (BArray800.set256 e_4x 9 t256);
    return (a_4x, e_4x);
  }
  proc __fourth_last (a_4x:BArray800.t, e_4x:BArray800.t, da:W256.t,
                      de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t = {
    var t256:W256.t;
    var bka:W256.t;
    var bke:W256.t;
    var bki:W256.t;
    var bko:W256.t;
    var bku:W256.t;
    t256 <- (BArray800.get256 a_4x 1);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 1 t256);
    bka <@ __rol_4u64 (t256, 1);
    t256 <- (BArray800.get256 a_4x 7);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 7 t256);
    bke <@ __rol_4u64 (t256, 6);
    t256 <- (BArray800.get256 a_4x 13);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 13 t256);
    bki <@ __rol_4u64 (t256, 25);
    t256 <- (VPANDN_256 bke bki);
    t256 <- (t256 `^` bka);
    e_4x <- (BArray800.set256 e_4x 10 t256);
    t256 <- (BArray800.get256 a_4x 19);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 19 t256);
    bko <@ __rol_4u64_rho8 (t256);
    t256 <- (VPANDN_256 bki bko);
    t256 <- (t256 `^` bke);
    e_4x <- (BArray800.set256 e_4x 11 t256);
    t256 <- (BArray800.get256 a_4x 20);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 20 t256);
    bku <@ __rol_4u64 (t256, 18);
    t256 <- (VPANDN_256 bko bku);
    t256 <- (t256 `^` bki);
    e_4x <- (BArray800.set256 e_4x 12 t256);
    t256 <- (VPANDN_256 bku bka);
    t256 <- (t256 `^` bko);
    e_4x <- (BArray800.set256 e_4x 13 t256);
    t256 <- (VPANDN_256 bka bke);
    t256 <- (t256 `^` bku);
    e_4x <- (BArray800.set256 e_4x 14 t256);
    return (a_4x, e_4x);
  }
  proc __fifth_last (a_4x:BArray800.t, e_4x:BArray800.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t = {
    var t256:W256.t;
    var bma:W256.t;
    var bme:W256.t;
    var bmi:W256.t;
    var bmo:W256.t;
    var bmu:W256.t;
    t256 <- (BArray800.get256 a_4x 4);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 4 t256);
    bma <@ __rol_4u64 (t256, 27);
    t256 <- (BArray800.get256 a_4x 5);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 5 t256);
    bme <@ __rol_4u64 (t256, 36);
    t256 <- (BArray800.get256 a_4x 11);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 11 t256);
    bmi <@ __rol_4u64 (t256, 10);
    t256 <- (VPANDN_256 bme bmi);
    t256 <- (t256 `^` bma);
    e_4x <- (BArray800.set256 e_4x 15 t256);
    t256 <- (BArray800.get256 a_4x 17);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 17 t256);
    bmo <@ __rol_4u64 (t256, 15);
    t256 <- (VPANDN_256 bmi bmo);
    t256 <- (t256 `^` bme);
    e_4x <- (BArray800.set256 e_4x 16 t256);
    t256 <- (BArray800.get256 a_4x 23);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 23 t256);
    bmu <@ __rol_4u64_rho56 (t256);
    t256 <- (VPANDN_256 bmo bmu);
    t256 <- (t256 `^` bmi);
    e_4x <- (BArray800.set256 e_4x 17 t256);
    t256 <- (VPANDN_256 bmu bma);
    t256 <- (t256 `^` bmo);
    e_4x <- (BArray800.set256 e_4x 18 t256);
    t256 <- (VPANDN_256 bma bme);
    t256 <- (t256 `^` bmu);
    e_4x <- (BArray800.set256 e_4x 19 t256);
    return (a_4x, e_4x);
  }
  proc __sixth_last (a_4x:BArray800.t, e_4x:BArray800.t, da:W256.t,
                     de:W256.t, di:W256.t, do_0:W256.t, du:W256.t) : 
  BArray800.t * BArray800.t = {
    var t256:W256.t;
    var bsa:W256.t;
    var bse:W256.t;
    var bsi:W256.t;
    var bso:W256.t;
    var bsu:W256.t;
    t256 <- (BArray800.get256 a_4x 2);
    t256 <- (t256 `^` di);
    a_4x <- (BArray800.set256 a_4x 2 t256);
    bsa <@ __rol_4u64 (t256, 62);
    t256 <- (BArray800.get256 a_4x 8);
    t256 <- (t256 `^` do_0);
    a_4x <- (BArray800.set256 a_4x 8 t256);
    bse <@ __rol_4u64 (t256, 55);
    t256 <- (BArray800.get256 a_4x 14);
    t256 <- (t256 `^` du);
    a_4x <- (BArray800.set256 a_4x 14 t256);
    bsi <@ __rol_4u64 (t256, 39);
    t256 <- (VPANDN_256 bse bsi);
    t256 <- (t256 `^` bsa);
    e_4x <- (BArray800.set256 e_4x 20 t256);
    t256 <- (BArray800.get256 a_4x 15);
    t256 <- (t256 `^` da);
    a_4x <- (BArray800.set256 a_4x 15 t256);
    bso <@ __rol_4u64 (t256, 41);
    t256 <- (VPANDN_256 bsi bso);
    t256 <- (t256 `^` bse);
    e_4x <- (BArray800.set256 e_4x 21 t256);
    t256 <- (BArray800.get256 a_4x 21);
    t256 <- (t256 `^` de);
    a_4x <- (BArray800.set256 a_4x 21 t256);
    bsu <@ __rol_4u64 (t256, 2);
    t256 <- (VPANDN_256 bso bsu);
    t256 <- (t256 `^` bsi);
    e_4x <- (BArray800.set256 e_4x 22 t256);
    t256 <- (VPANDN_256 bsu bsa);
    t256 <- (t256 `^` bso);
    e_4x <- (BArray800.set256 e_4x 23 t256);
    t256 <- (VPANDN_256 bsa bse);
    t256 <- (t256 `^` bsu);
    e_4x <- (BArray800.set256 e_4x 24 t256);
    return (a_4x, e_4x);
  }
  proc _theta_rho_pi_chi_iota_prepare_theta_even (a_4x:BArray800.t,
                                                  e_4x:BArray800.t,
                                                  rc_index:W256.t, ca:W256.t,
                                                  ce:W256.t, ci:W256.t,
                                                  co:W256.t, cu:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var da:W256.t;
    var de:W256.t;
    var di:W256.t;
    var do_0:W256.t;
    var du:W256.t;
    (da, de, di, do_0, du) <@ __first (ca, ce, ci, co, cu);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __second_even (a_4x, e_4x, rc_index,
    ca, ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __third_even (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __fourth_even (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __fifth_even (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __sixth_even (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc _theta_rho_pi_chi_iota_prepare_theta_odd (a_4x:BArray800.t,
                                                 e_4x:BArray800.t,
                                                 rc_index:W256.t, ca:W256.t,
                                                 ce:W256.t, ci:W256.t,
                                                 co:W256.t, cu:W256.t) : 
  BArray800.t * BArray800.t * W256.t * W256.t * W256.t * W256.t * W256.t = {
    var da:W256.t;
    var de:W256.t;
    var di:W256.t;
    var do_0:W256.t;
    var du:W256.t;
    (da, de, di, do_0, du) <@ __first (ca, ce, ci, co, cu);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __second_odd (a_4x, e_4x, rc_index,
    ca, ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __third_odd (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __fourth_odd (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __fifth_odd (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ __sixth_odd (a_4x, e_4x, ca, 
    ce, ci, co, cu, da, de, di, do_0, du);
    return (a_4x, e_4x, ca, ce, ci, co, cu);
  }
  proc __theta_rho_pi_chi_iota (a_4x:BArray800.t, e_4x:BArray800.t,
                                rc_index:W256.t, ca:W256.t, ce:W256.t,
                                ci:W256.t, co:W256.t, cu:W256.t) : BArray800.t *
                                                                   BArray800.t = {
    var da:W256.t;
    var de:W256.t;
    var di:W256.t;
    var do_0:W256.t;
    var du:W256.t;
    (da, de, di, do_0, du) <@ __first (ca, ce, ci, co, cu);
    (a_4x, e_4x) <@ __second_last (a_4x, e_4x, rc_index, da, de, di, 
    do_0, du);
    (a_4x, e_4x) <@ __third_last (a_4x, e_4x, da, de, di, do_0, du);
    (a_4x, e_4x) <@ __fourth_last (a_4x, e_4x, da, de, di, do_0, du);
    (a_4x, e_4x) <@ __fifth_last (a_4x, e_4x, da, de, di, do_0, du);
    (a_4x, e_4x) <@ __sixth_last (a_4x, e_4x, da, de, di, do_0, du);
    return (a_4x, e_4x);
  }
  proc __keccakf1600_avx2x4_alt (a_4x:BArray800.t) : BArray800.t = {
    var rC:BArray192.t;
    var ca:W256.t;
    var ce:W256.t;
    var ci:W256.t;
    var co:W256.t;
    var cu:W256.t;
    var rc_index:W256.t;
    var e_4x:BArray800.t;
    e_4x <- witness;
    rC <- witness;
    rC <- kECCAK1600_RC;
    (ca, ce, ci, co, cu) <@ __prepare_theta (a_4x);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 0));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 1));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 2));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 3));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 4));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 5));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 6));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 7));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 8));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 9));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 10));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 11));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 12));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 13));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 14));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 15));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 16));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 17));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 18));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 19));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 20));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 21));
    (e_4x, a_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_odd (
    e_4x, a_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 22));
    (a_4x, e_4x, ca, ce, ci, co, cu) <@ _theta_rho_pi_chi_iota_prepare_theta_even (
    a_4x, e_4x, rc_index, ca, ce, ci, co, cu);
    rc_index <- (VPBROADCAST_4u64 (BArray192.get64 rC 23));
    (e_4x, a_4x) <@ __theta_rho_pi_chi_iota (e_4x, a_4x, rc_index, ca, 
    ce, ci, co, cu);
    return a_4x;
  }
  proc _keccakf1600_avx2x4_alt (a:BArray800.t) : BArray800.t = {
    
    a <@ __keccakf1600_avx2x4_alt (a);
    return a;
  }
  proc __f1600_loopbody_native (st:BArray800.t, rol8:BArray32.t,
                                rol56:BArray32.t, rC:BArray192.t, i:int,
                                y10:W256.t, y14:W256.t, y8:W256.t,
                                y15:W256.t, y9:W256.t, y13:W256.t, y3:W256.t,
                                y7:W256.t, y2:W256.t) : BArray800.t *
                                                        W256.t * W256.t *
                                                        W256.t * W256.t *
                                                        W256.t * W256.t *
                                                        W256.t * W256.t *
                                                        W256.t = {
    var i0:int;
    var i1:int;
    var i2:int;
    var i3:int;
    var i4:int;
    var i5:int;
    var i6:int;
    var i7:int;
    var i8:int;
    var i9:int;
    var i10:int;
    var i11:int;
    var i12:int;
    var i13:int;
    var i14:int;
    var i15:int;
    var i16:int;
    var i17:int;
    var i18:int;
    var i19:int;
    var i20:int;
    var i21:int;
    var i22:int;
    var i23:int;
    var y4:W256.t;
    var y0:W256.t;
    var y11:W256.t;
    var y12:W256.t;
    var y1:W256.t;
    var y6:W256.t;
    var y5:W256.t;
    i0 <- 0;
    i1 <- 1;
    i2 <- 2;
    i3 <- 3;
    i4 <- 4;
    i5 <- 5;
    i6 <- 6;
    i7 <- 9;
    i8 <- 10;
    i9 <- 13;
    i10 <- 14;
    i11 <- 16;
    i12 <- 17;
    i13 <- 19;
    i14 <- 20;
    i15 <- 23;
    i16 <- 7;
    i17 <- 8;
    i18 <- 11;
    i19 <- 12;
    i20 <- 15;
    i21 <- 18;
    i22 <- 21;
    i23 <- 22;
    y4 <- (BArray800.get256 st i5);
    y0 <- (y9 `^` (BArray800.get256 st i14));
    st <- (BArray800.set256 st i16 y9);
    y9 <- y10;
    y11 <- (BArray800.get256 st i6);
    y12 <- (BArray800.get256 st i11);
    st <- (BArray800.set256 st i18 y3);
    y1 <- (y4 `^` (BArray800.get256 st i8));
    y10 <- (BArray800.get256 st i2);
    st <- (BArray800.set256 st i17 y4);
    y12 <- (y12 `^` y3);
    y6 <- (BArray800.get256 st i1);
    y4 <- (BArray800.get256 st i10);
    st <- (BArray800.set256 st i21 y14);
    y0 <- (y0 `^` y1);
    y1 <- (y11 `^` y8);
    y11 <- (y7 `^` (BArray800.get256 st i12));
    st <- (BArray800.set256 st i20 y10);
    y12 <- (y12 `^` y1);
    y1 <- (y9 `^` y15);
    y3 <- (BArray800.get256 st i7);
    st <- (BArray800.set256 st i19 y8);
    y11 <- (y11 `^` y1);
    y1 <- (y14 `^` (BArray800.get256 st i9));
    y12 <- (y12 `^` y6);
    y8 <- (BArray800.get256 st i3);
    y11 <- (y11 `^` y10);
    y10 <- (y13 `^` (BArray800.get256 st i15));
    y3 <- (y3 `^` y4);
    st <- (BArray800.set256 st i22 y4);
    y4 <- (VPSRL_4u64 y12 (W128.of_int 63));
    y5 <- (VPSRL_4u64 y11 (W128.of_int 63));
    y0 <- (y0 `^` (BArray800.get256 st i0));
    y10 <- (y10 `^` y1);
    y1 <- (BArray800.get256 st i4);
    y10 <- (y10 `^` y8);
    y14 <- y1;
    y1 <- (y2 `^` (BArray800.get256 st i13));
    st <- (BArray800.set256 st i23 y14);
    y1 <- (y1 `^` y3);
    y3 <- (VPSLL_4u64 y12 (W128.of_int 1));
    y3 <- (y3 `|` y4);
    y4 <- (VPSLL_4u64 y11 (W128.of_int 1));
    y1 <- (y1 `^` y14);
    y4 <- (y4 `|` y5);
    y14 <- (VPSRL_4u64 y10 (W128.of_int 63));
    y3 <- (y3 `^` y1);
    y5 <- (VPSLL_4u64 y10 (W128.of_int 1));
    y4 <- (y4 `^` y0);
    y5 <- (y5 `|` y14);
    y6 <- (y4 `^` y6);
    y5 <- (y5 `^` y12);
    y12 <- (VPSRL_4u64 y1 (W128.of_int 63));
    y1 <- (VPSLL_4u64 y1 (W128.of_int 1));
    y7 <- (y5 `^` y7);
    y9 <- (y5 `^` y9);
    y1 <- (y1 `|` y12);
    y12 <- (y3 `^` (BArray800.get256 st i0));
    y1 <- (y1 `^` y11);
    y11 <- (VPSRL_4u64 y0 (W128.of_int 63));
    y0 <- (VPSLL_4u64 y0 (W128.of_int 1));
    y13 <- (y1 `^` y13);
    y8 <- (y1 `^` y8);
    y0 <- (y0 `|` y11);
    y0 <- (y0 `^` y10);
    y10 <- (y4 `^` (BArray800.get256 st i6));
    y2 <- (y0 `^` y2);
    y11 <- (VPSRL_4u64 y10 (W128.of_int 20));
    y10 <- (VPSLL_4u64 y10 (W128.of_int 44));
    y10 <- (y10 `|` y11);
    y11 <- (y5 `^` y15);
    y15 <-
    (VPBROADCAST_4u64 (BArray192.get64 rC (W64.to_uint (W64.of_int i))));
    y14 <- (VPSRL_4u64 y11 (W128.of_int 21));
    y11 <- (VPSLL_4u64 y11 (W128.of_int 43));
    y11 <- (y11 `|` y14);
    y14 <- ((invw y10) `&` y11);
    y14 <- (y14 `^` y15);
    y15 <- (y14 `^` y12);
    y14 <- (VPSRL_4u64 y13 (W128.of_int 43));
    y13 <- (VPSLL_4u64 y13 (W128.of_int 21));
    st <- (BArray800.set256 st i0 y15);
    y13 <- (y13 `|` y14);
    y14 <- ((invw y11) `&` y13);
    y15 <- (y14 `^` y10);
    y14 <- (VPSRL_4u64 y2 (W128.of_int 50));
    y2 <- (VPSLL_4u64 y2 (W128.of_int 14));
    st <- (BArray800.set256 st i1 y15);
    y2 <- (y2 `|` y14);
    y14 <- ((invw y13) `&` y2);
    y11 <- (y14 `^` y11);
    st <- (BArray800.set256 st i2 y11);
    y11 <- ((invw y2) `&` y12);
    y12 <- ((invw y12) `&` y10);
    y11 <- (y11 `^` y13);
    st <- (BArray800.set256 st i3 y11);
    y11 <- (y12 `^` y2);
    y2 <- (VPSRL_4u64 y8 (W128.of_int 36));
    y8 <- (VPSLL_4u64 y8 (W128.of_int 28));
    st <- (BArray800.set256 st i4 y11);
    y8 <- (y8 `|` y2);
    y2 <- (y0 `^` (BArray800.get256 st i7));
    y10 <- (VPSRL_4u64 y2 (W128.of_int 44));
    y2 <- (VPSLL_4u64 y2 (W128.of_int 20));
    y2 <- (y2 `|` y10);
    y10 <- (y3 `^` (BArray800.get256 st i8));
    y11 <- (VPSRL_4u64 y10 (W128.of_int 61));
    y10 <- (VPSLL_4u64 y10 (W128.of_int 3));
    y10 <- (y10 `|` y11);
    y11 <- ((invw y2) `&` y10);
    y11 <- (y11 `^` y8);
    st <- (BArray800.set256 st i5 y11);
    y11 <- (y4 `^` (BArray800.get256 st i11));
    y12 <- (VPSRL_4u64 y11 (W128.of_int 19));
    y11 <- (VPSLL_4u64 y11 (W128.of_int 45));
    y11 <- (y11 `|` y12);
    y12 <- ((invw y10) `&` y11);
    y12 <- (y12 `^` y2);
    st <- (BArray800.set256 st i6 y12);
    y12 <- (VPSRL_4u64 y7 (W128.of_int 3));
    y7 <- (VPSLL_4u64 y7 (W128.of_int 61));
    y7 <- (y7 `|` y12);
    y12 <- ((invw y11) `&` y7);
    y10 <- (y12 `^` y10);
    y12 <- ((invw y7) `&` y8);
    y8 <- ((invw y8) `&` y2);
    y2 <- (VPSRL_4u64 y6 (W128.of_int 63));
    y6 <- (VPSLL_4u64 y6 (W128.of_int 1));
    y14 <- (y12 `^` y11);
    y6 <- (y6 `|` y2);
    y2 <- (VPSRL_4u64 y9 (W128.of_int 58));
    y12 <- (y8 `^` y7);
    y9 <- (VPSLL_4u64 y9 (W128.of_int 6));
    st <- (BArray800.set256 st i7 y12);
    y7 <- (y0 `^` (BArray800.get256 st i13));
    y9 <- (y9 `|` y2);
    y2 <- (y1 `^` (BArray800.get256 st i9));
    y7 <- (VPSHUFB_256 y7 (BArray32.get256 rol8 0));
    y11 <- (VPSRL_4u64 y2 (W128.of_int 39));
    y2 <- (VPSLL_4u64 y2 (W128.of_int 25));
    y11 <- (y11 `|` y2);
    y2 <- ((invw y9) `&` y11);
    y8 <- ((invw y11) `&` y7);
    y12 <- (y2 `^` y6);
    y2 <- (y3 `^` (BArray800.get256 st i14));
    y8 <- (y8 `^` y9);
    st <- (BArray800.set256 st i8 y12);
    y12 <- (VPSRL_4u64 y2 (W128.of_int 46));
    y2 <- (VPSLL_4u64 y2 (W128.of_int 18));
    y2 <- (y12 `|` y2);
    y12 <- ((invw y7) `&` y2);
    y15 <- (y12 `^` y11);
    y11 <- ((invw y2) `&` y6);
    y6 <- ((invw y6) `&` y9);
    y12 <- (y11 `^` y7);
    st <- (BArray800.set256 st i9 y12);
    y12 <- (y6 `^` y2);
    y6 <- (y0 `^` (BArray800.get256 st i23));
    y0 <- (y0 `^` (BArray800.get256 st i22));
    st <- (BArray800.set256 st i10 y12);
    y2 <- (VPSRL_4u64 y6 (W128.of_int 37));
    y6 <- (VPSLL_4u64 y6 (W128.of_int 27));
    y2 <- (y2 `|` y6);
    y6 <- (y3 `^` (BArray800.get256 st i17));
    y3 <- (y3 `^` (BArray800.get256 st i16));
    y7 <- (VPSRL_4u64 y6 (W128.of_int 28));
    y6 <- (VPSLL_4u64 y6 (W128.of_int 36));
    y7 <- (y7 `|` y6);
    y6 <- (y4 `^` (BArray800.get256 st i19));
    y4 <- (y4 `^` (BArray800.get256 st i18));
    y12 <- (VPSRL_4u64 y6 (W128.of_int 54));
    y6 <- (VPSLL_4u64 y6 (W128.of_int 10));
    y12 <- (y12 `|` y6);
    y6 <- (y5 `^` (BArray800.get256 st i12));
    y5 <- (y5 `^` (BArray800.get256 st i20));
    y9 <- ((invw y7) `&` y12);
    y11 <- (VPSRL_4u64 y6 (W128.of_int 49));
    y6 <- (VPSLL_4u64 y6 (W128.of_int 15));
    y9 <- (y9 `^` y2);
    y11 <- (y11 `|` y6);
    y6 <- ((invw y12) `&` y11);
    y6 <- (y6 `^` y7);
    st <- (BArray800.set256 st i11 y6);
    y6 <- (y1 `^` (BArray800.get256 st i15));
    y1 <- (y1 `^` (BArray800.get256 st i21));
    y6 <- (VPSHUFB_256 y6 (BArray32.get256 rol56 0));
    y13 <- ((invw y11) `&` y6);
    y13 <- (y13 `^` y12);
    st <- (BArray800.set256 st i12 y13);
    y13 <- ((invw y6) `&` y2);
    y2 <- ((invw y2) `&` y7);
    y2 <- (y2 `^` y6);
    y6 <- (VPSRL_4u64 y4 (W128.of_int 62));
    y13 <- (y13 `^` y11);
    st <- (BArray800.set256 st i13 y2);
    y2 <- (VPSRL_4u64 y5 (W128.of_int 2));
    y5 <- (VPSLL_4u64 y5 (W128.of_int 62));
    y2 <- (y2 `|` y5);
    y5 <- (VPSRL_4u64 y1 (W128.of_int 9));
    y1 <- (VPSLL_4u64 y1 (W128.of_int 55));
    y4 <- (VPSLL_4u64 y4 (W128.of_int 2));
    y1 <- (y5 `|` y1);
    y5 <- (VPSRL_4u64 y0 (W128.of_int 25));
    y4 <- (y6 `|` y4);
    y0 <- (VPSLL_4u64 y0 (W128.of_int 39));
    y5 <- (y5 `|` y0);
    y0 <- ((invw y1) `&` y5);
    y0 <- (y0 `^` y2);
    st <- (BArray800.set256 st i14 y0);
    y0 <- (VPSRL_4u64 y3 (W128.of_int 23));
    y3 <- (VPSLL_4u64 y3 (W128.of_int 41));
    y0 <- (y0 `|` y3);
    y7 <- ((invw y0) `&` y4);
    y3 <- ((invw y5) `&` y0);
    y7 <- (y7 `^` y5);
    y5 <- ((invw y4) `&` y2);
    y2 <- ((invw y2) `&` y1);
    y5 <- (y5 `^` y0);
    y3 <- (y3 `^` y1);
    y2 <- (y2 `^` y4);
    st <- (BArray800.set256 st i15 y5);
    return (st, y10, y14, y8, y15, y9, y13, y3, y7, y2);
  }
  proc __regs_fetch (st:BArray800.t) : W256.t * W256.t * W256.t * W256.t *
                                       W256.t * W256.t * W256.t * W256.t *
                                       W256.t = {
    var y10:W256.t;
    var y14:W256.t;
    var y8:W256.t;
    var y15:W256.t;
    var y9:W256.t;
    var y13:W256.t;
    var y3:W256.t;
    var y7:W256.t;
    var y2:W256.t;
    y10 <- (BArray800.get256 st 7);
    y14 <- (BArray800.get256 st 8);
    y8 <- (BArray800.get256 st 11);
    y15 <- (BArray800.get256 st 12);
    y9 <- (BArray800.get256 st 15);
    y13 <- (BArray800.get256 st 18);
    y3 <- (BArray800.get256 st 21);
    y7 <- (BArray800.get256 st 22);
    y2 <- (BArray800.get256 st 24);
    return (y10, y14, y8, y15, y9, y13, y3, y7, y2);
  }
  proc __regs_unfetch (st:BArray800.t, y10:W256.t, y14:W256.t, y8:W256.t,
                       y15:W256.t, y9:W256.t, y13:W256.t, y3:W256.t,
                       y7:W256.t, y2:W256.t) : BArray800.t = {
    
    st <- (BArray800.set256 st 7 y10);
    st <- (BArray800.set256 st 8 y14);
    st <- (BArray800.set256 st 11 y8);
    st <- (BArray800.set256 st 12 y15);
    st <- (BArray800.set256 st 15 y9);
    st <- (BArray800.set256 st 18 y13);
    st <- (BArray800.set256 st 21 y3);
    st <- (BArray800.set256 st 22 y7);
    st <- (BArray800.set256 st 24 y2);
    return st;
  }
  proc __keccakf1600_avx2x4_nat (st:BArray800.t) : BArray800.t = {
    var y10:W256.t;
    var y14:W256.t;
    var y8:W256.t;
    var y15:W256.t;
    var y9:W256.t;
    var y13:W256.t;
    var y3:W256.t;
    var y7:W256.t;
    var y2:W256.t;
    var rol8:BArray32.t;
    var rol56:BArray32.t;
    var rc:BArray192.t;
    var i:int;
    rc <- witness;
    rol56 <- witness;
    rol8 <- witness;
    (y10, y14, y8, y15, y9, y13, y3, y7, y2) <@ __regs_fetch (st);
    rol8 <- rOL8;
    rol56 <- rOL56;
    rc <- kECCAK1600_RC;
    i <- 0;
    (st, y10, y14, y8, y15, y9, y13, y3, y7, y2) <@ __f1600_loopbody_native (
    st, rol8, rol56, rc, i, y10, y14, y8, y15, y9, y13, y3, y7, y2);
    i <- (i + 1);
    while ((i < 24)) {
      (st, y10, y14, y8, y15, y9, y13, y3, y7, y2) <@ __f1600_loopbody_native (
      st, rol8, rol56, rc, i, y10, y14, y8, y15, y9, y13, y3, y7, y2);
      i <- (i + 1);
    }
    st <@ __regs_unfetch (st, y10, y14, y8, y15, y9, y13, y3, y7, y2);
    return st;
  }
  proc _keccakf1600_avx2x4_nat (st:BArray800.t) : BArray800.t = {
    
    st <@ __keccakf1600_avx2x4_nat (st);
    return st;
  }
  proc _keccakf1600_avx2x4 (a:BArray800.t) : BArray800.t = {
    var kECCAK_F:int;
    kECCAK_F <@ __KECCAK_Fx4 ((2 + 512));
    if ((kECCAK_F = 256)) {
      a <@ _keccakf1600_avx2x4_alt (a);
    } else {
      if ((kECCAK_F = 512)) {
        a <@ _keccakf1600_avx2x4_nat (a);
      } else {
        a <@ _keccakf1600_avx2x4_ref (a);
      }
    }
    return a;
  }
  proc _keccakf1600_avx2x4_ (a:BArray800.t) : BArray800.t = {
    
    a <- a;
    a <@ _keccakf1600_avx2x4 (a);
    a <- a;
    return a;
  }
  proc __state_init_avx2x4 (st:BArray800.t) : BArray800.t = {
    var z256:W256.t;
    var i:int;
    z256 <- (set0_256);
    i <- 0;
    while ((i < (32 * 25))) {
      st <- (BArray800.set256d st i z256);
      i <- (i + 32);
    }
    return st;
  }
  proc __addratebit_avx2x4 (st:BArray800.t, rATE8:int) : BArray800.t = {
    var t64:W64.t;
    var t256:W256.t;
    t64 <- (W64.of_int (1 `<<` (((8 * rATE8) - 1) %% 64)));
    t256 <- (VPBROADCAST_4u64 t64);
    t256 <- (t256 `^` (BArray800.get256 st ((rATE8 - 1) %/ 8)));
    st <- (BArray800.set256 st ((rATE8 - 1) %/ 8) t256);
    return st;
  }
  proc __addstate_m_bcast_avx2x4 (st:BArray800.t, aT:int, buf:int, _LEN:int,
                                  _TRAILB:int) : BArray800.t * int * int = {
    var aT8:int;
    var w:W256.t;
    var at:int;
    aT8 <- aT;
    aT <- (8 * (aT %/ 8));
    if (((aT8 %% 8) <> 0)) {
      (buf, _LEN, _TRAILB, aT8, w) <@ __m_ilen_read_bcast_upto8_at (buf,
      _LEN, _TRAILB, aT, aT8);
      w <- (w `^` (BArray800.get256 st (aT %/ 8)));
      st <- (BArray800.set256 st (aT %/ 8) w);
      aT <- aT8;
    } else {
      
    }
    at <- (32 * (aT %/ 8));
    while ((at < (32 * ((aT %/ 8) + (_LEN %/ 8))))) {
      w <- (VPBROADCAST_4u64 (loadW64 Glob.mem buf));
      buf <- (buf + 8);
      w <- (w `^` (BArray800.get256d st at));
      st <- (BArray800.set256d st at w);
      at <- (at + 32);
    }
    aT <- (aT + (8 * (_LEN %/ 8)));
    _LEN <- (_LEN %% 8);
    if (((0 < _LEN) \/ ((_TRAILB %% 256) <> 0))) {
      (buf, _LEN, _TRAILB, aT, w) <@ __m_ilen_read_bcast_upto8_at (buf, 
      _LEN, _TRAILB, aT, aT);
      w <- (w `^` (BArray800.get256d st at));
      st <- (BArray800.set256d st at w);
    } else {
      
    }
    return (st, aT, buf);
  }
  proc __absorb_m_bcast_avx2x4 (st:BArray800.t, aT:int, buf:int, _LEN:int,
                                _TRAILB:int, _RATE8:int) : BArray800.t * int = {
    var iTERS:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, buf) <@ __addstate_m_bcast_avx2x4 (st, aT, buf,
      (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      st <@ _keccakf1600_avx2x4 (st);
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, buf) <@ __addstate_m_bcast_avx2x4 (st, 0, buf, _RATE8,
        0);
        st <@ _keccakf1600_avx2x4 (st);
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1) <@ __addstate_m_bcast_avx2x4 (st, aT, buf, _LEN,
    _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit_avx2x4 (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __addstate_m_avx2x4 (st:BArray800.t, aT:int, buf0:int, buf1:int,
                            buf2:int, buf3:int, _LEN:int, _TRAILB:int) : 
  BArray800.t * int * int * int * int * int = {
    var aT8:int;
    var t0:W64.t;
    var t1:W64.t;
    var t2:W64.t;
    var t3:W64.t;
    var at:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    var  ___5:int;
    var  ___6:int;
    var  ___7:int;
    var  ___8:int;
    var  ___9:int;
    var  ___10:int;
    var  ___11:int;
    var  ___12:int;
    var  ___13:int;
    var  ___14:int;
    var  ___15:int;
    var  ___16:int;
    var  ___17:int;
    var  ___18:int;
    aT8 <- aT;
    aT <- (8 * (aT %/ 8));
    if (((aT8 %% 8) <> 0)) {
      (buf0,  __,  ___0,  ___1, t0) <@ __m_ilen_read_upto8_at (buf0, 
      _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 0)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 0)) `^` t0));
      (buf1,  ___2,  ___3,  ___4, t1) <@ __m_ilen_read_upto8_at (buf1, 
      _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 1)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 1)) `^` t1));
      (buf2,  ___5,  ___6,  ___7, t2) <@ __m_ilen_read_upto8_at (buf2, 
      _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 2)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 2)) `^` t2));
      (buf3, _LEN, _TRAILB, aT8, t3) <@ __m_ilen_read_upto8_at (buf3, 
      _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 3)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 3)) `^` t3));
      aT <- aT8;
    } else {
      
    }
    at <- (4 * (aT %/ 8));
    while ((at < ((4 * (aT %/ 8)) + (4 * (_LEN %/ 8))))) {
      t0 <- (loadW64 Glob.mem buf0);
      buf0 <- (buf0 + 8);
      st <-
      (BArray800.set64 st (at + 0) ((BArray800.get64 st (at + 0)) `^` t0));
      t1 <- (loadW64 Glob.mem buf1);
      buf1 <- (buf1 + 8);
      st <-
      (BArray800.set64 st (at + 1) ((BArray800.get64 st (at + 1)) `^` t1));
      t2 <- (loadW64 Glob.mem buf2);
      buf2 <- (buf2 + 8);
      st <-
      (BArray800.set64 st (at + 2) ((BArray800.get64 st (at + 2)) `^` t2));
      t3 <- (loadW64 Glob.mem buf3);
      buf3 <- (buf3 + 8);
      st <-
      (BArray800.set64 st (at + 3) ((BArray800.get64 st (at + 3)) `^` t3));
      at <- (at + 4);
    }
    aT <- (aT + (8 * (_LEN %/ 8)));
    _LEN <- (_LEN %% 8);
    if (((0 < _LEN) \/ ((_TRAILB %% 256) <> 0))) {
      (buf0,  ___8,  ___9,  ___10, t0) <@ __m_ilen_read_upto8_at (buf0, 
      _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 0) ((BArray800.get64 st (at + 0)) `^` t0));
      (buf1,  ___11,  ___12,  ___13, t1) <@ __m_ilen_read_upto8_at (buf1,
      _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 1) ((BArray800.get64 st (at + 1)) `^` t1));
      (buf2,  ___14,  ___15,  ___16, t2) <@ __m_ilen_read_upto8_at (buf2,
      _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 2) ((BArray800.get64 st (at + 2)) `^` t2));
      (buf3,  ___17,  ___18, aT, t3) <@ __m_ilen_read_upto8_at (buf3, 
      _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 3) ((BArray800.get64 st (at + 3)) `^` t3));
    } else {
      
    }
    return (st, aT, buf0, buf1, buf2, buf3);
  }
  proc __absorb_m_avx2x4 (st:BArray800.t, aT:int, buf0:int, buf1:int,
                          buf2:int, buf3:int, _LEN:int, _TRAILB:int,
                          _RATE8:int) : BArray800.t * int = {
    var iTERS:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, buf0, buf1, buf2, buf3) <@ __addstate_m_avx2x4 (st, aT, 
      buf0, buf1, buf2, buf3, (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      st <@ _keccakf1600_avx2x4 (st);
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, buf0, buf1, buf2, buf3) <@ __addstate_m_avx2x4 (st, 0,
        buf0, buf1, buf2, buf3, _RATE8, 0);
        st <@ _keccakf1600_avx2x4 (st);
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1,  ___2,  ___3,  ___4) <@ __addstate_m_avx2x4 (st, 
    aT, buf0, buf1, buf2, buf3, _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit_avx2x4 (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __dumpstate_m_avx2x4 (buf0:int, buf1:int, buf2:int, buf3:int,
                             _LEN:int, st:BArray800.t) : int * int * int *
                                                         int = {
    var x0:W256.t;
    var x1:W256.t;
    var x2:W256.t;
    var x3:W256.t;
    var t0:W64.t;
    var t1:W64.t;
    var t2:W64.t;
    var t3:W64.t;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    i <- 0;
    while ((i < (32 * (_LEN %/ 32)))) {
      x0 <- (BArray800.get256d st ((4 * i) + (0 * 32)));
      x1 <- (BArray800.get256d st ((4 * i) + (1 * 32)));
      x2 <- (BArray800.get256d st ((4 * i) + (2 * 32)));
      x3 <- (BArray800.get256d st ((4 * i) + (3 * 32)));
      i <- (i + 32);
      (x0, x1, x2, x3) <@ __4u64x4_u256x4 (x0, x1, x2, x3);
      Glob.mem <- (storeW256 Glob.mem buf0 x0);
      buf0 <- (buf0 + 32);
      Glob.mem <- (storeW256 Glob.mem buf1 x1);
      buf1 <- (buf1 + 32);
      Glob.mem <- (storeW256 Glob.mem buf2 x2);
      buf2 <- (buf2 + 32);
      Glob.mem <- (storeW256 Glob.mem buf3 x3);
      buf3 <- (buf3 + 32);
    }
    while ((i < (8 * (_LEN %/ 8)))) {
      t0 <- (BArray800.get64d st ((4 * i) + (0 * 8)));
      Glob.mem <- (storeW64 Glob.mem buf0 t0);
      t1 <- (BArray800.get64d st ((4 * i) + (1 * 8)));
      Glob.mem <- (storeW64 Glob.mem buf1 t1);
      t2 <- (BArray800.get64d st ((4 * i) + (2 * 8)));
      Glob.mem <- (storeW64 Glob.mem buf2 t2);
      t3 <- (BArray800.get64d st ((4 * i) + (3 * 8)));
      Glob.mem <- (storeW64 Glob.mem buf3 t3);
      i <- (i + 8);
      buf0 <- (buf0 + 8);
      buf1 <- (buf1 + 8);
      buf2 <- (buf2 + 8);
      buf3 <- (buf3 + 8);
    }
    if ((0 < (_LEN %% 8))) {
      t0 <- (BArray800.get64d st ((4 * i) + (0 * 8)));
      (buf0,  __) <@ __m_ilen_write_upto8 (buf0, (_LEN %% 8), t0);
      t1 <- (BArray800.get64d st ((4 * i) + (1 * 8)));
      (buf1,  ___0) <@ __m_ilen_write_upto8 (buf1, (_LEN %% 8), t1);
      t2 <- (BArray800.get64d st ((4 * i) + (2 * 8)));
      (buf2,  ___1) <@ __m_ilen_write_upto8 (buf2, (_LEN %% 8), t2);
      t3 <- (BArray800.get64d st ((4 * i) + (3 * 8)));
      (buf3,  ___2) <@ __m_ilen_write_upto8 (buf3, (_LEN %% 8), t3);
    } else {
      
    }
    return (buf0, buf1, buf2, buf3);
  }
  proc __squeeze_m_avx2x4 (st:BArray800.t, buf0:int, buf1:int, buf2:int,
                           buf3:int, _LEN:int, _RATE8:int) : BArray800.t = {
    var iTERS:int;
    var lO:int;
    var i:int;
    iTERS <- (_LEN %/ _RATE8);
    lO <- (_LEN %% _RATE8);
    if ((0 < iTERS)) {
      i <- 0;
      while ((i < iTERS)) {
        st <@ _keccakf1600_avx2x4 (st);
        (buf0, buf1, buf2, buf3) <@ __dumpstate_m_avx2x4 (buf0, buf1, 
        buf2, buf3, _RATE8, st);
        i <- (i + 1);
      }
    } else {
      
    }
    if ((0 < lO)) {
      st <@ _keccakf1600_avx2x4 (st);
      (buf0, buf1, buf2, buf3) <@ __dumpstate_m_avx2x4 (buf0, buf1, buf2,
      buf3, lO, st);
    } else {
      
    }
    return st;
  }
  proc _init_updstate_avx2x4 (st:BArray808.t, r64:int, trailb:W8.t) : 
  BArray808.t = {
    var kst:BArray800.t;
    var status:W64.t;
    var t:W64.t;
    kst <- witness;
    kst <- (SBArray808_800.get_sub256 st 0);
    kst <@ __state_init_avx2x4 (kst);
    st <- (SBArray808_800.set_sub256 st 0 kst);
    status <- (zeroextu64 trailb);
    status <- (status `<<` (W8.of_int 8));
    r64 <- (W8.to_uint ((W8.of_int r64) - (W8.of_int 1)));
    t <- (zeroextu64 (W8.of_int r64));
    status <- (status + t);
    status <- (status `<<` (W8.of_int 8));
    st <- (BArray808.set64 st (4 * 25) status);
    return st;
  }
  proc _ststatus_data_avx2x4 (ststatus:W64.t) : W64.t * int * int = {
    var trailb:W64.t;
    var at:W64.t;
    var r8:W64.t;
    var c_200:W64.t;
    var c_0:W64.t;
    var r8_ui:int;
    var at_ui:int;
    at <- ststatus;
    at <- (at `&` (W64.of_int 255));
    ststatus <- (ststatus `>>` (W8.of_int 8));
    r8 <- ststatus;
    r8 <- (r8 `&` (W64.of_int 255));
    r8 <- (r8 + (W64.of_int 1));
    r8 <- (r8 `<<` (W8.of_int 3));
    c_200 <- (W64.of_int 200);
    r8 <- (((W64.of_int 200) \ult r8) ? c_200 : r8);
    c_0 <- (W64.of_int 0);
    at <- ((r8 \ule at) ? c_0 : at);
    ststatus <- (ststatus `>>` (W8.of_int 8));
    ststatus <- (ststatus `&` (W64.of_int 255));
    trailb <- ststatus;
    r8_ui <- (W64.to_uint r8);
    at_ui <- (W64.to_uint at);
    return (trailb, r8_ui, at_ui);
  }
  proc _finish_updstate_avx2x4 (st:BArray808.t) : BArray808.t = {
    var ststatus:W64.t;
    var trailb:W64.t;
    var t8:W8.t;
    var t128:W128.t;
    var t256:W256.t;
    var rbit:W64.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    (trailb, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    t8 <- (truncateu8 (W64.of_int at));
    at <- (at `|>>` 3);
    at <- (at `<<` 5);
    t8 <- (t8 `&` (W8.of_int 7));
    t8 <- (t8 `<<` (W8.of_int 3));
    trailb <- (trailb `<<` (t8 `&` (W8.of_int 63)));
    t128 <- (VMOV_64 trailb);
    t256 <- (VPBROADCAST_4u64 (truncateu64 t128));
    t256 <- (t256 `^` (BArray808.get256d st at));
    st <- (BArray808.set256d st at t256);
    rbit <- (W64.of_int 1);
    rbit <- (rbit `<<` (W8.of_int 63));
    r8 <- (r8 - 1);
    r8 <- (r8 `|>>` 3);
    r8 <- (r8 `<<` 5);
    t128 <- (VMOV_64 rbit);
    t256 <- (VPBROADCAST_4u64 (truncateu64 t128));
    t256 <- (t256 `^` (BArray808.get256d st r8));
    st <- (BArray808.set256d st r8 t256);
    st <-
    (BArray808.set32d st ((4 * 8) * 25)
    ((BArray808.get32d st ((4 * 8) * 25)) `&` (W32.of_int 4278255360)));
    return st;
  }
  proc _add_m_bcast_updstate_avx2x4 (st:BArray800.t, at:int, buf:int,
                                     upto:int) : BArray800.t * int * int = {
    var at8:W64.t;
    var t64:W64.t;
    var sh:W8.t;
    var t128:W128.t;
    var t256:W256.t;
    var upto8:W64.t;
    var len:int;
    var buf2:int;
    var newat:int;
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      (buf2, t64) <@ __m_rlen_read_upto8 (buf, len);
      len <- (len + (W64.to_uint at8));
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      t128 <- (VMOV_64 t64);
      t256 <- (VPBROADCAST_4u64 (truncateu64 t128));
      t256 <- (t256 `^` (BArray800.get256d st ((4 * at) + 0)));
      st <- (BArray800.set256d st ((4 * at) + 0) t256);
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        buf <- (buf + len);
        at <- (at + 8);
      } else {
        buf <- buf2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    newat <- (newat + 8);
    while ((newat <= upto)) {
      t256 <- (VPBROADCAST_4u64 (loadW64 Glob.mem buf));
      t256 <- (t256 `^` (BArray800.get256d st (4 * at)));
      st <- (BArray800.set256d st (4 * at) t256);
      at <- newat;
      buf <- (buf + 8);
      newat <- (newat + 8);
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      (buf, t64) <@ __m_rlen_read_upto8 (buf, (W64.to_uint upto8));
      t128 <- (VMOV_64 t64);
      t256 <- (VPBROADCAST_4u64 (truncateu64 t128));
      t256 <- (t256 `^` (BArray800.get256d st (4 * at)));
      st <- (BArray800.set256d st (4 * at) t256);
    } else {
      
    }
    at <- upto;
    return (st, at, buf);
  }
  proc _absorb_m_bcast_updstate_avx2x4 (st:BArray808.t, buf:int, len:int) : 
  BArray808.t = {
    var ststatus:W64.t;
    var stk:BArray800.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    var  ___0:W64.t;
    var  ___1:int;
    stk <- witness;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    stk <- (SBArray808_800.get_sub256 st 0);
    len <- (len + at);
    while ((r8 <= len)) {
      (stk, at, buf) <@ _add_m_bcast_updstate_avx2x4 (stk, at, buf, r8);
      stk <@ _keccakf1600_avx2x4 (stk);
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (stk, at,  ___1) <@ _add_m_bcast_updstate_avx2x4 (stk, at, buf, len);
    st <- (SBArray808_800.set_sub256 st 0 stk);
    st <- (BArray808.set8d st (32 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _add_m_updstate_avx2x4 (st:BArray800.t, at:int, buf0:int, buf1:int,
                               buf2:int, buf3:int, upto:int) : BArray800.t *
                                                               int * int *
                                                               int * int *
                                                               int = {
    var at8:W64.t;
    var shval:W8.t;
    var t64:W64.t;
    var sh:W8.t;
    var upto8:W64.t;
    var len:int;
    var newat:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      shval <- (truncateu8 at8);
      shval <- (shval `<<` (W8.of_int 3));
      ( __, t64) <@ __m_rlen_read_upto8 (buf0, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 0)
      ((BArray800.get64d st ((4 * at) + 0)) `^` t64));
      ( ___0, t64) <@ __m_rlen_read_upto8 (buf1, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 8)
      ((BArray800.get64d st ((4 * at) + 8)) `^` t64));
      ( ___1, t64) <@ __m_rlen_read_upto8 (buf2, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 16)
      ((BArray800.get64d st ((4 * at) + 16)) `^` t64));
      ( ___2, t64) <@ __m_rlen_read_upto8 (buf3, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 24)
      ((BArray800.get64d st ((4 * at) + 24)) `^` t64));
      len <- (len + (W64.to_uint at8));
      if ((8 <= len)) {
        len <- 8;
        at <- (at + 8);
      } else {
        at <- upto;
      }
      len <- (len - (W64.to_uint at8));
      buf0 <- (buf0 + len);
      buf1 <- (buf1 + len);
      buf2 <- (buf2 + len);
      buf3 <- (buf3 + len);
    } else {
      
    }
    newat <- at;
    newat <- (newat + 8);
    while ((newat <= upto)) {
      t64 <- (loadW64 Glob.mem buf0);
      st <-
      (BArray800.set64d st ((4 * at) + 0)
      ((BArray800.get64d st ((4 * at) + 0)) `^` t64));
      t64 <- (loadW64 Glob.mem buf1);
      st <-
      (BArray800.set64d st ((4 * at) + 8)
      ((BArray800.get64d st ((4 * at) + 8)) `^` t64));
      t64 <- (loadW64 Glob.mem buf2);
      st <-
      (BArray800.set64d st ((4 * at) + 16)
      ((BArray800.get64d st ((4 * at) + 16)) `^` t64));
      t64 <- (loadW64 Glob.mem buf3);
      st <-
      (BArray800.set64d st ((4 * at) + 24)
      ((BArray800.get64d st ((4 * at) + 24)) `^` t64));
      at <- newat;
      buf0 <- (buf0 + 8);
      buf1 <- (buf1 + 8);
      buf2 <- (buf2 + 8);
      buf3 <- (buf3 + 8);
      newat <- (newat + 8);
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      (buf0, t64) <@ __m_rlen_read_upto8 (buf0, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 0)
      ((BArray800.get64d st ((4 * at) + 0)) `^` t64));
      (buf1, t64) <@ __m_rlen_read_upto8 (buf1, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 8)
      ((BArray800.get64d st ((4 * at) + 8)) `^` t64));
      (buf2, t64) <@ __m_rlen_read_upto8 (buf2, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 16)
      ((BArray800.get64d st ((4 * at) + 16)) `^` t64));
      (buf3, t64) <@ __m_rlen_read_upto8 (buf3, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 24)
      ((BArray800.get64d st ((4 * at) + 24)) `^` t64));
    } else {
      
    }
    at <- upto;
    return (st, at, buf0, buf1, buf2, buf3);
  }
  proc _absorb_m_updstate_avx2x4 (st:BArray808.t, buf0:int, buf1:int,
                                  buf2:int, buf3:int, len:int) : BArray808.t = {
    var ststatus:W64.t;
    var stk:BArray800.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    var  ___0:W64.t;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    stk <- witness;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    stk <- (SBArray808_800.get_sub256 st 0);
    (* Erased call to spill *)
    len <- (len + at);
    while ((r8 <= len)) {
      (* Erased call to spill *)
      (stk, at, buf0, buf1, buf2, buf3) <@ _add_m_updstate_avx2x4 (stk, 
      at, buf0, buf1, buf2, buf3, r8);
      (* Erased call to unspill *)
      stk <@ _keccakf1600_avx2x4 (stk);
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (stk, at,  ___1,  ___2,  ___3,  ___4) <@ _add_m_updstate_avx2x4 (
    stk, at, buf0, buf1, buf2, buf3, len);
    (* Erased call to unspill *)
    st <- (SBArray808_800.set_sub256 st 0 stk);
    st <- (BArray808.set8d st (32 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _dump_m_updstate_avx2x4 (buf0:int, buf1:int, buf2:int, buf3:int,
                                st:BArray800.t, at:int, upto:int) : int *
                                                                    int *
                                                                    int *
                                                                    int * int = {
    var at8:W64.t;
    var sh:W8.t;
    var t64:W64.t;
    var upto8:W64.t;
    var len:int;
    var newat:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (BArray800.get64d st ((4 * at) + 0));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
       __ <@ __m_rlen_write_upto8 (buf0, t64, len);
      t64 <- (BArray800.get64d st ((4 * at) + 8));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
       ___0 <@ __m_rlen_write_upto8 (buf1, t64, len);
      t64 <- (BArray800.get64d st ((4 * at) + 16));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
       ___1 <@ __m_rlen_write_upto8 (buf2, t64, len);
      t64 <- (BArray800.get64d st ((4 * at) + 24));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
       ___2 <@ __m_rlen_write_upto8 (buf3, t64, len);
      len <- (len + (W64.to_uint at8));
      if ((8 <= len)) {
        len <- 8;
        at <- (at + 8);
      } else {
        at <- upto;
      }
      len <- (len - (W64.to_uint at8));
      buf0 <- (buf0 + len);
      buf1 <- (buf1 + len);
      buf2 <- (buf2 + len);
      buf3 <- (buf3 + len);
    } else {
      
    }
    newat <- at;
    newat <- (newat + 8);
    while ((newat <= upto)) {
      t64 <- (BArray800.get64d st ((4 * at) + 0));
      Glob.mem <- (storeW64 Glob.mem buf0 t64);
      t64 <- (BArray800.get64d st ((4 * at) + 8));
      Glob.mem <- (storeW64 Glob.mem buf1 t64);
      t64 <- (BArray800.get64d st ((4 * at) + 16));
      Glob.mem <- (storeW64 Glob.mem buf2 t64);
      t64 <- (BArray800.get64d st ((4 * at) + 24));
      Glob.mem <- (storeW64 Glob.mem buf3 t64);
      at <- newat;
      buf0 <- (buf0 + 8);
      buf1 <- (buf1 + 8);
      buf2 <- (buf2 + 8);
      buf3 <- (buf3 + 8);
      newat <- (newat + 8);
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      t64 <- (BArray800.get64d st ((4 * at) + 0));
      buf0 <@ __m_rlen_write_upto8 (buf0, t64, (W64.to_uint upto8));
      t64 <- (BArray800.get64d st ((4 * at) + 8));
      buf1 <@ __m_rlen_write_upto8 (buf1, t64, (W64.to_uint upto8));
      t64 <- (BArray800.get64d st ((4 * at) + 16));
      buf2 <@ __m_rlen_write_upto8 (buf2, t64, (W64.to_uint upto8));
      t64 <- (BArray800.get64d st ((4 * at) + 24));
      buf3 <@ __m_rlen_write_upto8 (buf3, t64, (W64.to_uint upto8));
    } else {
      
    }
    at <- upto;
    return (buf0, buf1, buf2, buf3, at);
  }
  proc _squeeze_m_updstate_avx2x4 (st:BArray808.t, buf0:int, buf1:int,
                                   buf2:int, buf3:int, len:int) : BArray808.t = {
    var ststatus:W64.t;
    var stk:BArray800.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    var  ___0:W64.t;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    stk <- witness;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    stk <- (SBArray808_800.get_sub256 st 0);
    if ((at = 0)) {
      stk <@ _keccakf1600_avx2x4 (stk);
    } else {
      
    }
    len <- (len + at);
    while ((r8 < len)) {
      (buf0, buf1, buf2, buf3, at) <@ _dump_m_updstate_avx2x4 (buf0, 
      buf1, buf2, buf3, stk, at, r8);
      stk <@ _keccakf1600_avx2x4 (stk);
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    ( ___1,  ___2,  ___3,  ___4, at) <@ _dump_m_updstate_avx2x4 (buf0, 
    buf1, buf2, buf3, stk, at, len);
    st <- (SBArray808_800.set_sub256 st 0 stk);
    st <- (BArray808.set8d st (32 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc ststatus_updstate_avx2x4 (status:BArray3.t, st:BArray808.t) : 
  BArray3.t = {
    var ststatus:W64.t;
    var r8:int;
    var at:int;
    var  __:W64.t;
    var  ___0:W64.t;
     __ <- (init_msf);
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    status <- (BArray3.set8 status 0 (truncateu8 (W64.of_int r8)));
    status <- (BArray3.set8 status 1 (truncateu8 (W64.of_int at)));
    status <- (BArray3.set8 status 2 (BArray808.get8d st ((32 * 25) + 2)));
    return status;
  }
  proc init_updstate_avx2x4 (st:BArray808.t, r64:int, trailb:W8.t) : 
  BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    r64 <- r64;
    trailb <- trailb;
    st <@ _init_updstate_avx2x4 (st, r64, trailb);
    return st;
  }
  proc finish_updstate_avx2x4 (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ _finish_updstate_avx2x4 (st);
    return st;
  }
  proc absorb_m_bcast_updstate_avx2x4 (st:BArray808.t, buf:int, len:int) : 
  BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    buf <- buf;
    len <- len;
    st <@ _absorb_m_bcast_updstate_avx2x4 (st, buf, len);
    return st;
  }
  proc absorb_m_updstate_avx2x4 (st:BArray808.t, buf0:int, buf1:int,
                                 buf2:int, buf3:int, len:int) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    buf0 <- buf0;
    buf1 <- buf1;
    buf2 <- buf2;
    buf3 <- buf3;
    len <- len;
    st <@ _absorb_m_updstate_avx2x4 (st, buf0, buf1, buf2, buf3, len);
    return st;
  }
  proc squeeze_m_updstate_avx2x4 (st:BArray808.t, buf0:int, buf1:int,
                                  buf2:int, buf3:int, len:int) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    buf0 <- buf0;
    buf1 <- buf1;
    buf2 <- buf2;
    buf3 <- buf3;
    len <- len;
    st <@ _squeeze_m_updstate_avx2x4 (st, buf0, buf1, buf2, buf3, len);
    return st;
  }
  proc __sha3 (out:int, inp:int, inlen:int, _RATE64:int, _OUTLEN:int) : unit = {
    var _st:BArray208.t;
    var st:BArray208.t;
    var trailb:W8.t;
    var r64:int;
    var olen:int;
    _st <- witness;
    st <- witness;
    st <- _st;
    r64 <- _RATE64;
    trailb <- (W8.of_int 6);
    st <@ _init_updstate (st, r64, trailb);
    (* Erased call to spill *)
    st <@ _absorb_m_updstate (st, inp, inlen);
    st <@ _finish_updstate (st);
    (* Erased call to unspill *)
    olen <- _OUTLEN;
    st <@ _squeeze_m_updstate (st, out, olen);
    return ();
  }
  proc jkcp_sha3_224 (out:int, inp:int, inlen:int) : unit = {
    
    __sha3 (out, inp, inlen, (144 %/ 8), 28);
    return ();
  }
  proc jkcp_sha3_256 (out:int, inp:int, inlen:int) : unit = {
    
    __sha3 (out, inp, inlen, (136 %/ 8), 32);
    return ();
  }
  proc jkcp_sha3_384 (out:int, inp:int, inlen:int) : unit = {
    
    __sha3 (out, inp, inlen, (104 %/ 8), 48);
    return ();
  }
  proc jkcp_sha3_512 (out:int, inp:int, inlen:int) : unit = {
    
    __sha3 (out, inp, inlen, (72 %/ 8), 64);
    return ();
  }
  proc __shake (out:int, outlen:int, inp:int, inlen:int, _RATE64:int) : unit = {
    var _st:BArray208.t;
    var st:BArray208.t;
    var trailb:W8.t;
    var r64:int;
    _st <- witness;
    st <- witness;
    st <- _st;
    r64 <- _RATE64;
    trailb <- (W8.of_int 31);
    st <@ _init_updstate (st, r64, trailb);
    (* Erased call to spill *)
    st <@ _absorb_m_updstate (st, inp, inlen);
    st <@ _finish_updstate (st);
    (* Erased call to unspill *)
    st <@ _squeeze_m_updstate (st, out, outlen);
    return ();
  }
  proc jkcp_shake128 (out:int, outlen:int, inp:int, inlen:int) : unit = {
    
    __shake (out, outlen, inp, inlen, (168 %/ 8));
    return ();
  }
  proc jkcp_shake256 (out:int, outlen:int, inp:int, inlen:int) : unit = {
    
    __shake (out, outlen, inp, inlen, (136 %/ 8));
    return ();
  }
  proc __keccak_init (st:BArray208.t, _RATE64:int, _TRAILB:int) : BArray208.t = {
    var trailb:W8.t;
    var r64:int;
    r64 <- _RATE64;
    trailb <- (W8.of_int _TRAILB);
    st <@ _init_updstate (st, r64, trailb);
    return st;
  }
  proc jkcp_sha3_224_init (st:BArray208.t) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccak_init (st, (144 %/ 8), 6);
    return st;
  }
  proc jkcp_sha3_256_init (st:BArray208.t) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccak_init (st, (136 %/ 8), 6);
    return st;
  }
  proc jkcp_sha3_384_init (st:BArray208.t) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccak_init (st, (104 %/ 8), 6);
    return st;
  }
  proc jkcp_sha3_512_init (st:BArray208.t) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccak_init (st, (72 %/ 8), 6);
    return st;
  }
  proc jkcp_shake128_init (st:BArray208.t) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccak_init (st, (168 %/ 8), 31);
    return st;
  }
  proc jkcp_shake256_init (st:BArray208.t) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccak_init (st, (136 %/ 8), 31);
    return st;
  }
  proc jkcp_keccak_absorb (st:BArray208.t, buf:int, len:int) : BArray208.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    buf <- buf;
    st <@ _absorb_m_updstate (st, buf, len);
    return st;
  }
  proc jkcp_keccak_squeeze (st:BArray208.t, buf:int, len:int) : BArray208.t = {
    var ms:W64.t;
    var nonempty:bool;
    var ststatus:W64.t;
    var trailb:W8.t;
    ms <- (init_msf);
    st <- st;
    buf <- buf;
    nonempty <- (0 < len);
    if (nonempty) {
      ms <- (update_msf nonempty ms);
      ststatus <- (BArray208.get64 st 25);
      (* Erased call to declassify *)
      ststatus <- (protect_64 ststatus ms);
      ststatus <- (ststatus `>>` (W8.of_int 16));
      trailb <- (truncateu8 ststatus);
      if ((trailb <> (W8.of_int 0))) {
        st <@ _finish_updstate (st);
      } else {
        
      }
      st <@ _squeeze_m_updstate (st, buf, len);
    } else {
      
    }
    return st;
  }
  proc __keccakx4_init (st:BArray808.t, _RATE64:int, _TRAILB:int) : BArray808.t = {
    var trailb:W8.t;
    var r64:int;
    r64 <- _RATE64;
    trailb <- (W8.of_int _TRAILB);
    st <@ _init_updstate_avx2x4 (st, r64, trailb);
    return st;
  }
  proc jkcp_sha3_224x4_init (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccakx4_init (st, (144 %/ 8), 6);
    return st;
  }
  proc jkcp_sha3_256x4_init (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccakx4_init (st, (136 %/ 8), 6);
    return st;
  }
  proc jkcp_sha3_384x4_init (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccakx4_init (st, (104 %/ 8), 6);
    return st;
  }
  proc jkcp_sha3_512x4_init (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccakx4_init (st, (72 %/ 8), 6);
    return st;
  }
  proc jkcp_shake128x4_init (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccakx4_init (st, (168 %/ 8), 31);
    return st;
  }
  proc jkcp_shake256x4_init (st:BArray808.t) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    st <@ __keccakx4_init (st, (136 %/ 8), 31);
    return st;
  }
  proc jkcp_keccakx4_absorb_bcast (st:BArray808.t, buf:int, len:int) : 
  BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    buf <- buf;
    len <- len;
    st <@ _absorb_m_bcast_updstate_avx2x4 (st, buf, len);
    return st;
  }
  proc jkcp_keccakx4_absorb (st:BArray808.t, buf0:int, buf1:int, buf2:int,
                             buf3:int, len:int) : BArray808.t = {
    var  __:W64.t;
     __ <- (init_msf);
    st <- st;
    buf0 <- buf0;
    buf1 <- buf1;
    buf2 <- buf2;
    buf3 <- buf3;
    len <- len;
    st <@ _absorb_m_updstate_avx2x4 (st, buf0, buf1, buf2, buf3, len);
    return st;
  }
  proc jkcp_keccakx4_squeeze (st:BArray808.t, buf0:int, buf1:int, buf2:int,
                              buf3:int, len:int) : BArray808.t = {
    var ms:W64.t;
    var nonempty:bool;
    var ststatus:W64.t;
    var trailb:W8.t;
    ms <- (init_msf);
    st <- st;
    buf0 <- buf0;
    buf1 <- buf1;
    buf2 <- buf2;
    buf3 <- buf3;
    len <- len;
    nonempty <- (0 < len);
    if (nonempty) {
      ms <- (update_msf nonempty ms);
      ststatus <- (BArray808.get64 st (4 * 25));
      (* Erased call to declassify *)
      ststatus <- (protect_64 ststatus ms);
      ststatus <- (ststatus `>>` (W8.of_int 16));
      trailb <- (truncateu8 ststatus);
      if ((trailb <> (W8.of_int 0))) {
        st <@ _finish_updstate_avx2x4 (st);
      } else {
        
      }
      st <@ _squeeze_m_updstate_avx2x4 (st, buf0, buf1, buf2, buf3, len);
    } else {
      
    }
    return st;
  }
  proc __a_ilen_read_upto8_at (buf:BArray999.t, offset:int, dELTA:int,
                               lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W64.t = {
    var w:W64.t;
    var t16:W64.t;
    var t8:W64.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 8) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w <- (W64.of_int 0);
    } else {
      if ((8 <= lEN)) {
        w <- (BArray999.get64d buf (offset + dELTA));
        w <@ __SHLQ (w, (aT - cUR));
        dELTA <- (dELTA + ((cUR + 8) - aT));
        lEN <- (lEN - ((cUR + 8) - aT));
        aT <- (cUR + 8);
      } else {
        if ((4 <= lEN)) {
          w <- (zeroextu64 (BArray999.get32d buf (offset + dELTA)));
          w <@ __SHLQ (w, (aT - cUR));
          dELTA <-
          (dELTA + (((cUR + 8) <= (aT + 4)) ? ((cUR + 8) - aT) : 4));
          lEN <- (lEN - (((cUR + 8) <= (aT + 4)) ? ((cUR + 8) - aT) : 4));
          aT <- (((cUR + 8) <= (aT + 4)) ? (cUR + 8) : (aT + 4));
        } else {
          w <- (W64.of_int 0);
        }
        if (((aT < (cUR + 8)) /\ (2 <= lEN))) {
          t16 <- (zeroextu64 (BArray999.get16d buf (offset + dELTA)));
          dELTA <-
          (dELTA + (((cUR + 8) <= (aT + 2)) ? ((cUR + 8) - aT) : 2));
          lEN <- (lEN - (((cUR + 8) <= (aT + 2)) ? ((cUR + 8) - aT) : 2));
          t16 <@ __SHLQ (t16, (aT - cUR));
          w <- (w `|` t16);
          aT <- (((cUR + 8) <= (aT + 2)) ? (cUR + 8) : (aT + 2));
        } else {
          
        }
        if (((aT < (cUR + 8)) /\ (1 <= lEN))) {
          t8 <- (zeroextu64 (BArray999.get8d buf (offset + dELTA)));
          dELTA <- (dELTA + 1);
          lEN <- (lEN - 1);
          t8 <@ __SHLQ (t8, (aT - cUR));
          w <- (w `|` t8);
          aT <- (aT + 1);
        } else {
          
        }
        if (((aT < (cUR + 8)) /\ (tRAIL <> 0))) {
          t8 <- (W64.of_int (tRAIL %% 256));
          t8 <- (t8 `<<` (W8.of_int (8 * (aT - cUR))));
          w <- (w `|` t8);
          aT <- (aT + 1);
          tRAIL <- 0;
        } else {
          
        }
      }
    }
    return (dELTA, lEN, tRAIL, aT, w);
  }
  proc __a_ilen_read_upto16_at (buf:BArray999.t, offset:int, dELTA:int,
                                lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W128.t = {
    var w:W128.t;
    var t64_0:W64.t;
    var t64_1:W64.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 16) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w <- (set0_128);
    } else {
      if ((16 <= lEN)) {
        w <- (BArray999.get128d buf (offset + dELTA));
        w <@ __SHLDQ (w, (aT - cUR));
        dELTA <- (dELTA + (16 - (aT - cUR)));
        lEN <- (lEN - (16 - (aT - cUR)));
        aT <- (cUR + 16);
      } else {
        if (((cUR + 8) <= aT)) {
          w <- (set0_128);
          (dELTA, lEN, tRAIL, aT, t64_1) <@ __a_ilen_read_upto8_at (buf,
          offset, dELTA, lEN, tRAIL, (cUR + 8), aT);
          w <- (VPINSR_2u64 w t64_1 (W8.of_int 1));
        } else {
          (dELTA, lEN, tRAIL, aT, t64_0) <@ __a_ilen_read_upto8_at (buf,
          offset, dELTA, lEN, tRAIL, cUR, aT);
          w <- (VMOV_64 t64_0);
          (dELTA, lEN, tRAIL, aT, t64_1) <@ __a_ilen_read_upto8_at (buf,
          offset, dELTA, lEN, tRAIL, (cUR + 8), aT);
          w <- (VPINSR_2u64 w t64_1 (W8.of_int 1));
        }
      }
    }
    return (dELTA, lEN, tRAIL, aT, w);
  }
  proc __a_ilen_read_upto32_at (buf:BArray999.t, offset:int, dELTA:int,
                                lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W256.t = {
    var w:W256.t;
    var t128_0:W128.t;
    var t128_1:W128.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 32) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w <- (set0_256);
    } else {
      if (((aT = cUR) /\ (32 <= lEN))) {
        w <- (BArray999.get256d buf (offset + dELTA));
        dELTA <- (dELTA + 32);
        lEN <- (lEN - 32);
        aT <- (aT + 32);
      } else {
        if (((cUR + 16) <= aT)) {
          w <- (set0_256);
          (dELTA, lEN, tRAIL, aT, t128_1) <@ __a_ilen_read_upto16_at (
          buf, offset, dELTA, lEN, tRAIL, (cUR + 16), aT);
          w <- (VINSERTI128 w t128_1 (W8.of_int 1));
        } else {
          (dELTA, lEN, tRAIL, aT, t128_0) <@ __a_ilen_read_upto16_at (
          buf, offset, dELTA, lEN, tRAIL, cUR, aT);
          w <- (zeroextu256 t128_0);
          (dELTA, lEN, tRAIL, aT, t128_1) <@ __a_ilen_read_upto16_at (
          buf, offset, dELTA, lEN, tRAIL, (cUR + 16), aT);
          w <- (VINSERTI128 w t128_1 (W8.of_int 1));
        }
      }
    }
    return (dELTA, lEN, tRAIL, aT, w);
  }
  proc __a_ilen_read_bcast_upto8_at (buf:BArray999.t, offset:int, dELTA:int,
                                     lEN:int, tRAIL:int, cUR:int, aT:int) : 
  int * int * int * int * W256.t = {
    var w256:W256.t;
    var w:W64.t;
    var t128:W128.t;
    if (((((lEN < 0) \/ (aT < cUR)) \/ ((cUR + 8) <= aT)) \/
        ((lEN = 0) /\ (tRAIL = 0)))) {
      w256 <- (set0_256);
    } else {
      if ((8 <= lEN)) {
        w256 <- (VPBROADCAST_4u64 (BArray999.get64d buf (offset + dELTA)));
        w256 <@ __SHLQ_256 (w256, (aT - cUR));
        dELTA <- (dELTA + ((cUR + 8) - aT));
        lEN <- (lEN - ((cUR + 8) - aT));
        aT <- (cUR + 8);
      } else {
        (dELTA, lEN, tRAIL, aT, w) <@ __a_ilen_read_upto8_at (buf, offset,
        dELTA, lEN, tRAIL, cUR, aT);
        t128 <- (VMOV_64 w);
        w256 <- (VPBROADCAST_4u64 (truncateu64 t128));
      }
    }
    return (dELTA, lEN, tRAIL, aT, w256);
  }
  proc __a_ilen_write_upto8 (buf:BArray999.t, offset:int, dELTA:int, lEN:int,
                             w:W64.t) : BArray999.t * int * int = {
    
    if ((0 < lEN)) {
      if ((8 <= lEN)) {
        buf <- (BArray999.set64d buf (offset + dELTA) w);
        dELTA <- (dELTA + 8);
        lEN <- (lEN - 8);
      } else {
        if ((4 <= lEN)) {
          buf <- (BArray999.set32d buf (offset + dELTA) (truncateu32 w));
          w <- (w `>>` (W8.of_int 32));
          dELTA <- (dELTA + 4);
          lEN <- (lEN - 4);
        } else {
          
        }
        if ((2 <= lEN)) {
          buf <- (BArray999.set16d buf (offset + dELTA) (truncateu16 w));
          w <- (w `>>` (W8.of_int 16));
          dELTA <- (dELTA + 2);
          lEN <- (lEN - 2);
        } else {
          
        }
        if ((1 <= lEN)) {
          buf <- (BArray999.set8d buf (offset + dELTA) (truncateu8 w));
          dELTA <- (dELTA + 1);
          lEN <- (lEN - 1);
        } else {
          
        }
      }
    } else {
      
    }
    return (buf, dELTA, lEN);
  }
  proc __a_ilen_write_upto16 (buf:BArray999.t, offset:int, dELTA:int,
                              lEN:int, w:W128.t) : BArray999.t * int * int = {
    var t64:W64.t;
    if ((0 < lEN)) {
      if ((16 <= lEN)) {
        buf <- (BArray999.set128d buf (offset + dELTA) w);
        dELTA <- (dELTA + 16);
        lEN <- (lEN - 16);
      } else {
        if ((8 <= lEN)) {
          buf <-
          (BArray999.set64d buf (offset + dELTA) (VPEXTR_64 w (W8.of_int 0)));
          dELTA <- (dELTA + 8);
          lEN <- (lEN - 8);
          t64 <- (VPEXTR_64 w (W8.of_int 1));
        } else {
          t64 <- (VPEXTR_64 w (W8.of_int 0));
        }
        (buf, dELTA, lEN) <@ __a_ilen_write_upto8 (buf, offset, dELTA, 
        lEN, t64);
      }
    } else {
      
    }
    return (buf, dELTA, lEN);
  }
  proc __a_ilen_write_upto32 (buf:BArray999.t, offset:int, dELTA:int,
                              lEN:int, w:W256.t) : BArray999.t * int * int = {
    var t128:W128.t;
    if ((0 < lEN)) {
      if ((32 <= lEN)) {
        buf <- (BArray999.set256d buf (offset + dELTA) w);
        dELTA <- (dELTA + 32);
        lEN <- (lEN - 32);
      } else {
        t128 <- (truncateu128 w);
        if ((16 <= lEN)) {
          buf <- (BArray999.set128d buf (offset + dELTA) t128);
          dELTA <- (dELTA + 16);
          lEN <- (lEN - 16);
          t128 <- (VEXTRACTI128 w (W8.of_int 1));
        } else {
          
        }
        (buf, dELTA, lEN) <@ __a_ilen_write_upto16 (buf, offset, dELTA, 
        lEN, t128);
      }
    } else {
      
    }
    return (buf, dELTA, lEN);
  }
  proc __a_rlen_read_upto8 (a:BArray999.t, off:int, len:int) : int * W64.t = {
    var oF:bool;
    var sF:bool;
    var pF:bool;
    var cF:bool;
    var w:W64.t;
    var zf:bool;
    var sh:W8.t;
    var x:W64.t;
    if ((8 <= len)) {
      w <- (BArray999.get64d a off);
      off <- (off + 8);
    } else {
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 4));
      if ((! zf)) {
        w <- (zeroextu64 (BArray999.get32d a off));
        off <- (off + 4);
        sh <- (W8.of_int 32);
      } else {
        w <- (W64.of_int 0);
        sh <- (W8.of_int 0);
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 2));
      if ((! zf)) {
        x <- (zeroextu64 (BArray999.get16d a off));
        x <- (x `<<` (sh `&` (W8.of_int 63)));
        w <- (w + x);
        off <- (off + 2);
        sh <- (sh + (W8.of_int 16));
      } else {
        
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 1));
      if ((! zf)) {
        x <- (zeroextu64 (BArray999.get8d a off));
        x <- (x `<<` (sh `&` (W8.of_int 63)));
        w <- (w + x);
        off <- (off + 1);
      } else {
        
      }
    }
    return (off, w);
  }
  proc __a_rlen_write_upto8 (buf:BArray999.t, off:int, data:W64.t, len:int) : 
  BArray999.t * int = {
    var oF:bool;
    var sF:bool;
    var pF:bool;
    var cF:bool;
    var zf:bool;
    if ((8 <= len)) {
      buf <- (BArray999.set64d buf off data);
      off <- (off + 8);
    } else {
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 4));
      if ((! zf)) {
        buf <- (BArray999.set32d buf off (truncateu32 data));
        off <- (off + 4);
        data <- (data `>>` (W8.of_int 32));
      } else {
        
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 2));
      if ((! zf)) {
        buf <- (BArray999.set16d buf off (truncateu16 data));
        off <- (off + 2);
        data <- (data `>>` (W8.of_int 16));
      } else {
        
      }
      (oF, cF, sF, pF, zf) <- (TEST_64 (W64.of_int len) (W64.of_int 1));
      if ((! zf)) {
        buf <- (BArray999.set8d buf off (truncateu8 data));
        off <- (off + 1);
      } else {
        
      }
    }
    return (buf, off);
  }
  proc __addstate (st:BArray200.t, aT:int, buf:BArray999.t, offset:int,
                   _LEN:int, _TRAILB:int) : BArray200.t * int * int = {
    var inc:int;
    var hAS_AVX2:bool;
    var dELTA:int;
    var aT8:int;
    var w:W64.t;
    var t256:W256.t;
    var i:int;
    var t128:W128.t;
    var at:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    dELTA <- 0;
    if (((aT %% 8) <> 0)) {
      aT8 <- (8 * (aT %/ 8));
      (dELTA, _LEN, _TRAILB, aT, w) <@ __a_ilen_read_upto8_at (buf, offset,
      dELTA, _LEN, _TRAILB, aT8, aT);
      st <- (BArray200.set64d st aT8 ((BArray200.get64d st aT8) `^` w));
    } else {
      
    }
    if (hAS_AVX2) {
      inc <- (_LEN %/ 32);
      i <- 0;
      while ((i < inc)) {
        t256 <- (BArray999.get256d buf (offset + dELTA));
        dELTA <- (dELTA + 32);
        t256 <- (t256 `^` (BArray200.get256d st (aT + (32 * i))));
        st <- (BArray200.set256d st (aT + (32 * i)) t256);
        i <- (i + 1);
      }
      if ((16 <= (_LEN %% 32))) {
        t128 <- (BArray999.get128d buf (offset + dELTA));
        dELTA <- (dELTA + 16);
        t128 <- (t128 `^` (BArray200.get128d st (aT + ((_LEN %/ 32) * 32))));
        st <- (BArray200.set128d st (aT + ((_LEN %/ 32) * 32)) t128);
      } else {
        
      }
      if ((8 <= (_LEN %% 16))) {
        w <- (BArray999.get64d buf (offset + dELTA));
        dELTA <- (dELTA + 8);
        st <-
        (BArray200.set64d st (aT + ((_LEN %/ 16) * 16))
        ((BArray200.get64d st (aT + ((_LEN %/ 16) * 16))) `^` w));
      } else {
        
      }
    } else {
      at <- (aT %/ 8);
      offset <- (offset + dELTA);
      dELTA <- 0;
      while ((at < ((aT %/ 8) + (_LEN %/ 8)))) {
        w <- (BArray999.get64d buf offset);
        offset <- (offset + 8);
        st <- (BArray200.set64 st at ((BArray200.get64 st at) `^` w));
        at <- (at + 1);
      }
    }
    aT <- (aT + (8 * (_LEN %/ 8)));
    _LEN <- (_LEN %% 8);
    if (((0 < _LEN) \/ ((_TRAILB %% 256) <> 0))) {
      aT8 <- aT;
      (dELTA, _LEN, _TRAILB, aT, w) <@ __a_ilen_read_upto8_at (buf, offset,
      dELTA, _LEN, _TRAILB, aT, aT);
      st <- (BArray200.set64d st aT8 ((BArray200.get64d st aT8) `^` w));
    } else {
      
    }
    offset <- (offset + dELTA);
    return (st, aT, offset);
  }
  proc __absorb (st:BArray200.t, aT:int, buf:BArray999.t, _TRAILB:int,
                 _RATE8:int) : BArray200.t * int = {
    var _LEN:int;
    var iTERS:int;
    var offset:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    offset <- 0;
    _LEN <- 999;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, offset) <@ __addstate (st, aT, buf, offset, (_RATE8 - aT),
      0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      (* Erased call to spill *)
      st <@ _keccakf1600 (st);
      (* Erased call to unspill *)
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, offset) <@ __addstate (st, 0, buf, offset, _RATE8, 0);
        (* Erased call to spill *)
        st <@ _keccakf1600 (st);
        (* Erased call to unspill *)
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1) <@ __addstate (st, aT, buf, offset, _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __dumpstate (buf:BArray999.t, offset:int, _LEN:int, st:BArray200.t) : 
  BArray999.t * int = {
    var inc:int;
    var hAS_AVX2:bool;
    var dELTA:int;
    var t:W64.t;
    var j:int;
    var t256:W256.t;
    var t128:W128.t;
    var i:int;
    var  __:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    dELTA <- 0;
    if (hAS_AVX2) {
      inc <- (_LEN %/ 32);
      j <- 0;
      while ((j < inc)) {
        t256 <- (BArray200.get256d st (32 * j));
        buf <- (BArray999.set256d buf (offset + dELTA) t256);
        dELTA <- (dELTA + 32);
        j <- (j + 1);
      }
      if ((16 <= (_LEN %% 32))) {
        t128 <- (BArray200.get128d st ((_LEN %/ 32) * 32));
        buf <- (BArray999.set128d buf (offset + dELTA) t128);
        dELTA <- (dELTA + 16);
      } else {
        
      }
      if ((8 <= (_LEN %% 16))) {
        t <- (BArray200.get64d st ((_LEN %/ 16) * 16));
        buf <- (BArray999.set64d buf (offset + dELTA) t);
        dELTA <- (dELTA + 8);
      } else {
        
      }
    } else {
      i <- 0;
      while ((i < (_LEN %/ 8))) {
        t <- (BArray200.get64 st i);
        buf <- (BArray999.set64d buf offset t);
        offset <- (offset + 8);
        i <- (i + 1);
      }
    }
    if ((0 < (_LEN %% 8))) {
      t <- (BArray200.get64 st (_LEN %/ 8));
      (buf, dELTA,  __) <@ __a_ilen_write_upto8 (buf, offset, dELTA,
      (_LEN %% 8), t);
    } else {
      
    }
    offset <- (offset + dELTA);
    return (buf, offset);
  }
  proc __squeeze (st:BArray200.t, buf:BArray999.t, _RATE8:int) : BArray200.t *
                                                                 BArray999.t = {
    var offset:int;
    var i:int;
    offset <- 0;
    i <- 0;
    while ((i < (999 %/ _RATE8))) {
      i <- (i + 1);
      (* Erased call to spill *)
      st <@ _keccakf1600 (st);
      (* Erased call to unspill *)
      (buf, offset) <@ __dumpstate (buf, offset, _RATE8, st);
    }
    if ((0 < (999 %% _RATE8))) {
      (* Erased call to spill *)
      st <@ _keccakf1600 (st);
      (* Erased call to unspill *)
      (buf, offset) <@ __dumpstate (buf, offset, (999 %% _RATE8), st);
    } else {
      
    }
    return (st, buf);
  }
  proc _add_updstate (st:BArray200.t, at:int, buf:BArray999.t, off:int,
                      upto:int) : BArray200.t * int * int = {
    var hAS_AVX2:bool;
    var at8:W64.t;
    var t64:W64.t;
    var sh:W8.t;
    var t256:W256.t;
    var t128:W128.t;
    var upto8:W64.t;
    var len:int;
    var off2:int;
    var newat:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      (off2, t64) <@ __a_rlen_read_upto8 (buf, off, len);
      len <- (len + (W64.to_uint at8));
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        off <- (off + len);
        at <- (at + 8);
      } else {
        off <- off2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    if (hAS_AVX2) {
      newat <- (newat + 32);
      while ((newat <= upto)) {
        t256 <- (BArray999.get256d buf off);
        off <- (off + 32);
        t256 <- (t256 `^` (BArray200.get256d st at));
        st <- (BArray200.set256d st at t256);
        at <- newat;
        newat <- (newat + 32);
      }
      newat <- (newat - 16);
      if ((newat <= upto)) {
        t128 <- (BArray999.get128d buf off);
        off <- (off + 16);
        t128 <- (t128 `^` (BArray200.get128d st at));
        st <- (BArray200.set128d st at t128);
        at <- newat;
      } else {
        
      }
      newat <- at;
      newat <- (newat + 8);
      if ((newat <= upto)) {
        t64 <- (BArray999.get64d buf off);
        off <- (off + 8);
        st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
        at <- newat;
      } else {
        
      }
    } else {
      newat <- (newat + 8);
      while ((newat <= upto)) {
        t64 <- (BArray999.get64d buf off);
        st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
        at <- newat;
        off <- (off + 8);
        newat <- (newat + 8);
      }
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      (off, t64) <@ __a_rlen_read_upto8 (buf, off, (W64.to_uint upto8));
      st <- (BArray200.set64d st at ((BArray200.get64d st at) `^` t64));
    } else {
      
    }
    at <- upto;
    return (st, at, off);
  }
  proc _absorb_updstate (st:BArray208.t, buf:BArray999.t, len:int) : 
  BArray208.t = {
    var kECCAK_F:int;
    var sPILL:bool;
    var ststatus:W64.t;
    var stk:BArray200.t;
    var r8:int;
    var at:int;
    var off:int;
    var  __:W64.t;
    var  ___0:W8.t;
    var  ___1:int;
    stk <- witness;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    sPILL <- (kECCAK_F <> 3);
    ststatus <- (BArray208.get64 st 25);
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data (ststatus);
    stk <- (SBArray208_200.get_sub64 st 0);
    (* Erased call to spill *)
    off <- 0;
    len <- (len + at);
    while ((r8 <= len)) {
      (stk, at, off) <@ _add_updstate (stk, at, buf, off, r8);
      if (sPILL) {
        (* Erased call to spill *)
        stk <@ _keccakf1600 (stk);
        (* Erased call to unspill *)
      } else {
        stk <@ _keccakf1600 (stk);
      }
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (* Erased call to unspill *)
    (stk, at,  ___1) <@ _add_updstate (stk, at, buf, off, len);
    st <- (SBArray208_200.set_sub64 st 0 stk);
    st <- (BArray208.set8d st (8 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _dump_updstate (buf:BArray999.t, off:int, st:BArray200.t, at:int,
                       upto:int) : BArray999.t * int * int = {
    var hAS_AVX2:bool;
    var at8:W64.t;
    var t64:W64.t;
    var sh:W8.t;
    var t256:W256.t;
    var t128:W128.t;
    var upto8:W64.t;
    var len:int;
    var off2:int;
    var newat:int;
    hAS_AVX2 <@ __HAS_FEATURE (4, ((1 + 2) + 4));
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      t64 <- (BArray200.get64d st at);
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
      (buf, off2) <@ __a_rlen_write_upto8 (buf, off, t64, len);
      len <- (len + (W64.to_uint at8));
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        off <- (off + len);
        at <- (at + 8);
      } else {
        off <- off2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    if (hAS_AVX2) {
      newat <- (newat + 32);
      while ((newat <= upto)) {
        t256 <- (BArray200.get256d st at);
        buf <- (BArray999.set256d buf off t256);
        off <- (off + 32);
        at <- newat;
        newat <- (newat + 32);
      }
      newat <- (newat - 16);
      if ((newat <= upto)) {
        t128 <- (BArray200.get128d st at);
        buf <- (BArray999.set128d buf off t128);
        at <- newat;
        off <- (off + 16);
      } else {
        
      }
      newat <- at;
      newat <- (newat + 8);
      if ((newat <= upto)) {
        t64 <- (BArray200.get64d st at);
        buf <- (BArray999.set64d buf off t64);
        off <- (off + 8);
        at <- newat;
      } else {
        
      }
    } else {
      newat <- (newat + 8);
      while ((newat <= upto)) {
        t64 <- (BArray200.get64d st at);
        buf <- (BArray999.set64d buf off t64);
        at <- newat;
        off <- (off + 8);
        newat <- (newat + 8);
      }
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      t64 <- (BArray200.get64d st at);
      (buf, off) <@ __a_rlen_write_upto8 (buf, off, t64,
      (W64.to_uint upto8));
    } else {
      
    }
    at <- upto;
    return (buf, off, at);
  }
  proc _squeeze_updstate (st:BArray208.t, buf:BArray999.t, len:int) : 
  BArray208.t * BArray999.t = {
    var kECCAK_F:int;
    var sPILL:bool;
    var ststatus:W64.t;
    var stk:BArray200.t;
    var r8:int;
    var at:int;
    var off:int;
    var  __:W64.t;
    var  ___0:W8.t;
    var  ___1:int;
    stk <- witness;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    sPILL <- (kECCAK_F <> 3);
    ststatus <- (BArray208.get64 st 25);
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data (ststatus);
    stk <- (SBArray208_200.get_sub64 st 0);
    (* Erased call to spill *)
    if ((at = 0)) {
      if (sPILL) {
        (* Erased call to spill *)
        stk <@ _keccakf1600 (stk);
        (* Erased call to unspill *)
      } else {
        stk <@ _keccakf1600 (stk);
      }
      at <- 0;
    } else {
      
    }
    off <- 0;
    len <- (len + at);
    while ((r8 < len)) {
      (buf, off, at) <@ _dump_updstate (buf, off, stk, at, r8);
      if (sPILL) {
        (* Erased call to spill *)
        stk <@ _keccakf1600 (stk);
        (* Erased call to unspill *)
      } else {
        stk <@ _keccakf1600 (stk);
      }
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (buf,  ___1, at) <@ _dump_updstate (buf, off, stk, at, len);
    (* Erased call to unspill *)
    st <- (SBArray208_200.set_sub64 st 0 stk);
    st <- (BArray208.set8d st (8 * 25) (truncateu8 (W64.of_int at)));
    return (st, buf);
  }
  proc _squeeze_state (st:BArray200.t, r8:int, at:int, buf:BArray999.t,
                       len:int) : BArray200.t * BArray999.t * int = {
    var kECCAK_F:int;
    var sPILL:bool;
    var off:int;
    var  __:int;
    kECCAK_F <@ __KECCAK_F ((2 + 512));
    sPILL <- (kECCAK_F <> 3);
    if ((at = 0)) {
      if (sPILL) {
        (* Erased call to spill *)
        st <@ _keccakf1600 (st);
        (* Erased call to unspill *)
      } else {
        st <@ _keccakf1600 (st);
      }
      at <- 0;
    } else {
      
    }
    off <- 0;
    len <- (len + at);
    while ((r8 < len)) {
      (buf, off, at) <@ _dump_updstate (buf, off, st, at, r8);
      if (sPILL) {
        (* Erased call to spill *)
        st <@ _keccakf1600 (st);
        (* Erased call to unspill *)
      } else {
        st <@ _keccakf1600 (st);
      }
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (buf,  __, at) <@ _dump_updstate (buf, off, st, at, len);
    return (st, buf, at);
  }
  proc absorb_updstate (st:BArray208.t, buf:BArray999.t, len:int) : BArray208.t = {
    
    st <- st;
    buf <- buf;
    len <- len;
    st <@ _absorb_updstate (st, buf, len);
    return st;
  }
  proc squeeze_updstate (st:BArray208.t, buf:BArray999.t, len:int) : 
  BArray208.t * BArray999.t = {
    
    st <- st;
    buf <- buf;
    len <- len;
    (st, buf) <@ _squeeze_updstate (st, buf, len);
    return (st, buf);
  }
  proc __addstate_avx2 (st:BArray224.t, aT:int, buf:BArray999.t, offset:int,
                        _LEN:int, _TRAILB:int) : BArray224.t * int * int = {
    var dELTA:int;
    var r0:W256.t;
    var r1:W256.t;
    var t64_2:W64.t;
    var t128_1:W128.t;
    var t128_2:W128.t;
    var r3:W256.t;
    var t64_3:W64.t;
    var r4:W256.t;
    var t64_4:W64.t;
    var r5:W256.t;
    var t64_5:W64.t;
    var r6:W256.t;
    var r2:W256.t;
    dELTA <- 0;
    if ((aT < 8)) {
      (dELTA, _LEN, _TRAILB, aT, r0) <@ __a_ilen_read_bcast_upto8_at (
      buf, offset, dELTA, _LEN, _TRAILB, 0, aT);
      st <- (BArray224.set256 st 0 ((BArray224.get256 st 0) `^` r0));
    } else {
      
    }
    if (((aT < 40) /\ ((0 < _LEN) \/ (_TRAILB <> 0)))) {
      (dELTA, _LEN, _TRAILB, aT, r1) <@ __a_ilen_read_upto32_at (buf, 
      offset, dELTA, _LEN, _TRAILB, 8, aT);
      st <- (BArray224.set256 st 1 ((BArray224.get256 st 1) `^` r1));
    } else {
      
    }
    if (((0 < _LEN) \/ (_TRAILB <> 0))) {
      (dELTA, _LEN, _TRAILB, aT, t64_2) <@ __a_ilen_read_upto8_at (buf,
      offset, dELTA, _LEN, _TRAILB, 40, aT);
      t128_1 <- (VMOV_64 t64_2);
      t128_2 <- (set0_128);
      if (((0 < _LEN) \/ (_TRAILB <> 0))) {
        (dELTA, _LEN, _TRAILB, aT, r3) <@ __a_ilen_read_upto32_at (buf,
        offset, dELTA, _LEN, _TRAILB, 48, aT);
        (dELTA, _LEN, _TRAILB, aT, t64_3) <@ __a_ilen_read_upto8_at (
        buf, offset, dELTA, _LEN, _TRAILB, 80, aT);
        t128_2 <- (VMOV_64 t64_3);
        (dELTA, _LEN, _TRAILB, aT, r4) <@ __a_ilen_read_upto32_at (buf,
        offset, dELTA, _LEN, _TRAILB, 88, aT);
        (dELTA, _LEN, _TRAILB, aT, t64_4) <@ __a_ilen_read_upto8_at (
        buf, offset, dELTA, _LEN, _TRAILB, 120, aT);
        t128_1 <- (VPINSR_2u64 t128_1 t64_4 (W8.of_int 1));
        (dELTA, _LEN, _TRAILB, aT, r5) <@ __a_ilen_read_upto32_at (buf,
        offset, dELTA, _LEN, _TRAILB, 128, aT);
        (dELTA, _LEN, _TRAILB, aT, t64_5) <@ __a_ilen_read_upto8_at (
        buf, offset, dELTA, _LEN, _TRAILB, 160, aT);
        t128_2 <- (VPINSR_2u64 t128_2 t64_5 (W8.of_int 1));
        (dELTA, _LEN, _TRAILB, aT, r6) <@ __a_ilen_read_upto32_at (buf,
        offset, dELTA, _LEN, _TRAILB, 168, aT);
        st <@ __addstate_r3456_avx2 (st, r3, r4, r5, r6);
      } else {
        
      }
      r2 <- (zeroextu256 t128_2);
      r2 <- (VINSERTI128 r2 t128_1 (W8.of_int 1));
      st <- (BArray224.set256 st 2 ((BArray224.get256 st 2) `^` r2));
    } else {
      
    }
    offset <- (offset + dELTA);
    return (st, aT, offset);
  }
  proc __absorb_avx2 (st:BArray224.t, aT:int, buf:BArray999.t, _TRAILB:int,
                      _RATE8:int) : BArray224.t * int = {
    var _LEN:int;
    var iTERS:int;
    var offset:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    offset <- 0;
    _LEN <- 999;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, offset) <@ __addstate_avx2 (st, aT, buf, offset,
      (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      st <@ _keccakf1600_avx2 (st);
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, offset) <@ __addstate_avx2 (st, 0, buf, offset, _RATE8,
        0);
        st <@ _keccakf1600_avx2 (st);
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1) <@ __addstate_avx2 (st, aT, buf, offset, _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit_avx2 (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __dumpstate_avx2 (buf:BArray999.t, offset:int, _LEN:int,
                         st:BArray224.t) : BArray999.t * int = {
    var dELTA:int;
    var t128_1:W128.t;
    var t128_0:W128.t;
    var t:W64.t;
    var t256_0:W256.t;
    var t256_1:W256.t;
    var t256_2:W256.t;
    var t256_3:W256.t;
    var t256_4:W256.t;
    var  __:int;
    dELTA <- 0;
    if ((8 <= _LEN)) {
      (buf, dELTA,  __) <@ __a_ilen_write_upto32 (buf, offset, dELTA, 8,
      (BArray224.get256 st 0));
      _LEN <- (_LEN - 8);
    } else {
      (buf, dELTA, _LEN) <@ __a_ilen_write_upto32 (buf, offset, dELTA, 
      _LEN, (BArray224.get256 st 0));
    }
    (buf, dELTA, _LEN) <@ __a_ilen_write_upto32 (buf, offset, dELTA, 
    _LEN, (BArray224.get256 st 1));
    if ((0 < _LEN)) {
      t128_1 <- (VEXTRACTI128 (BArray224.get256 st 2) (W8.of_int 1));
      t128_0 <- (truncateu128 (BArray224.get256 st 2));
      t <- (VPEXTR_64 t128_1 (W8.of_int 0));
      (buf, dELTA, _LEN) <@ __a_ilen_write_upto8 (buf, offset, dELTA, 
      _LEN, t);
      if ((0 < _LEN)) {
        t256_0 <-
        (VPBLEND_8u32 (BArray224.get256 st 3) (BArray224.get256 st 4)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_1 <-
        (VPBLEND_8u32 (BArray224.get256 st 4) (BArray224.get256 st 3)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_2 <-
        (VPBLEND_8u32 (BArray224.get256 st 5) (BArray224.get256 st 6)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_3 <-
        (VPBLEND_8u32 (BArray224.get256 st 6) (BArray224.get256 st 5)
        (W8.of_int
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        t256_4 <-
        (VPBLEND_8u32 t256_0 t256_3
        (W8.of_int
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((1 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) +
        ((2 ^ 1) *
        ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
        ));
        (buf, dELTA, _LEN) <@ __a_ilen_write_upto32 (buf, offset, dELTA,
        _LEN, t256_4);
        if ((0 < _LEN)) {
          t <- (VPEXTR_64 t128_0 (W8.of_int 0));
          (buf, dELTA, _LEN) <@ __a_ilen_write_upto8 (buf, offset, dELTA,
          _LEN, t);
        } else {
          
        }
        if ((0 < _LEN)) {
          t256_4 <-
          (VPBLEND_8u32 t256_3 t256_1
          (W8.of_int
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
          ));
          (buf, dELTA, _LEN) <@ __a_ilen_write_upto32 (buf, offset, dELTA,
          _LEN, t256_4);
        } else {
          
        }
        if ((0 < _LEN)) {
          t <- (VPEXTR_64 t128_1 (W8.of_int 1));
          (buf, dELTA, _LEN) <@ __a_ilen_write_upto8 (buf, offset, dELTA,
          _LEN, t);
        } else {
          
        }
        if ((0 < _LEN)) {
          t256_4 <-
          (VPBLEND_8u32 t256_2 t256_0
          (W8.of_int
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
          ));
          (buf, dELTA, _LEN) <@ __a_ilen_write_upto32 (buf, offset, dELTA,
          _LEN, t256_4);
        } else {
          
        }
        if ((0 < _LEN)) {
          t <- (VPEXTR_64 t128_0 (W8.of_int 1));
          (buf, dELTA, _LEN) <@ __a_ilen_write_upto8 (buf, offset, dELTA,
          _LEN, t);
        } else {
          
        }
        if ((0 < _LEN)) {
          t256_4 <-
          (VPBLEND_8u32 t256_1 t256_2
          (W8.of_int
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((1 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) +
          ((2 ^ 1) *
          ((0 %% (2 ^ 1)) + ((2 ^ 1) * ((1 %% (2 ^ 1)) + ((2 ^ 1) * 1))))))))))))))
          ));
          (buf, dELTA, _LEN) <@ __a_ilen_write_upto32 (buf, offset, dELTA,
          _LEN, t256_4);
        } else {
          
        }
      } else {
        
      }
    } else {
      
    }
    offset <- (offset + dELTA);
    return (buf, offset);
  }
  proc __squeeze_avx2 (st:BArray224.t, buf:BArray999.t, _RATE8:int) : 
  BArray224.t * BArray999.t = {
    var _LEN:int;
    var iTERS:int;
    var lO:int;
    var offset:int;
    var i:int;
    offset <- 0;
    _LEN <- 999;
    iTERS <- (_LEN %/ _RATE8);
    lO <- (_LEN %% _RATE8);
    i <- 0;
    while ((i < iTERS)) {
      st <@ _keccakf1600_avx2 (st);
      (buf, offset) <@ __dumpstate_avx2 (buf, offset, _RATE8, st);
      i <- (i + 1);
    }
    if ((0 < lO)) {
      st <@ _keccakf1600_avx2 (st);
      (buf, offset) <@ __dumpstate_avx2 (buf, offset, lO, st);
    } else {
      
    }
    return (st, buf);
  }
  proc __addstate_bcast_avx2x4 (st:BArray800.t, aT:int, buf:BArray999.t,
                                offset:int, _LEN:int, _TRAILB:int) : 
  BArray800.t * int * int = {
    var dELTA:int;
    var aT8:int;
    var w:W256.t;
    var at:int;
    dELTA <- 0;
    aT8 <- aT;
    aT <- (8 * (aT %/ 8));
    if (((aT8 %% 8) <> 0)) {
      (dELTA, _LEN, _TRAILB, aT8, w) <@ __a_ilen_read_bcast_upto8_at (
      buf, offset, dELTA, _LEN, _TRAILB, aT, aT8);
      w <- (w `^` (BArray800.get256 st (aT %/ 8)));
      st <- (BArray800.set256 st (aT %/ 8) w);
      aT <- aT8;
    } else {
      
    }
    offset <- (offset + dELTA);
    at <- (32 * (aT %/ 8));
    while ((at < (32 * ((aT %/ 8) + (_LEN %/ 8))))) {
      w <- (VPBROADCAST_4u64 (BArray999.get64d buf offset));
      offset <- (offset + 8);
      w <- (w `^` (BArray800.get256d st at));
      st <- (BArray800.set256d st at w);
      at <- (at + 32);
    }
    aT <- (aT + (8 * (_LEN %/ 8)));
    _LEN <- (_LEN %% 8);
    if (((0 < _LEN) \/ ((_TRAILB %% 256) <> 0))) {
      (dELTA, _LEN, _TRAILB, aT, w) <@ __a_ilen_read_bcast_upto8_at (
      buf, offset, 0, _LEN, _TRAILB, aT, aT);
      w <- (w `^` (BArray800.get256d st at));
      st <- (BArray800.set256d st at w);
      offset <- (offset + dELTA);
    } else {
      
    }
    return (st, aT, offset);
  }
  proc __absorb_bcast_avx2x4 (st:BArray800.t, aT:int, buf:BArray999.t,
                              _TRAILB:int, _RATE8:int) : BArray800.t * int = {
    var _LEN:int;
    var iTERS:int;
    var offset:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    offset <- 0;
    _LEN <- 999;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, offset) <@ __addstate_bcast_avx2x4 (st, aT, buf, offset,
      (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      st <@ _keccakf1600_avx2x4 (st);
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, offset) <@ __addstate_bcast_avx2x4 (st, 0, buf, offset,
        _RATE8, 0);
        st <@ _keccakf1600_avx2x4 (st);
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1) <@ __addstate_bcast_avx2x4 (st, aT, buf, offset, 
    _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit_avx2x4 (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __addstate_avx2x4 (st:BArray800.t, aT:int, buf0:BArray999.t,
                          buf1:BArray999.t, buf2:BArray999.t,
                          buf3:BArray999.t, offset:int, _LEN:int, _TRAILB:int) : 
  BArray800.t * int * int = {
    var dELTA:int;
    var aT8:int;
    var t0:W64.t;
    var t1:W64.t;
    var t2:W64.t;
    var t3:W64.t;
    var at:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    var  ___5:int;
    var  ___6:int;
    var  ___7:int;
    var  ___8:int;
    var  ___9:int;
    var  ___10:int;
    var  ___11:int;
    var  ___12:int;
    var  ___13:int;
    var  ___14:int;
    var  ___15:int;
    var  ___16:int;
    var  ___17:int;
    var  ___18:int;
    var  ___19:int;
    var  ___20:int;
    var  ___21:int;
    var  ___22:int;
    dELTA <- 0;
    aT8 <- aT;
    aT <- (8 * (aT %/ 8));
    if (((aT8 %% 8) <> 0)) {
      ( __,  ___0,  ___1,  ___2, t0) <@ __a_ilen_read_upto8_at (buf0, 
      offset, dELTA, _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 0)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 0)) `^` t0));
      ( ___3,  ___4,  ___5,  ___6, t1) <@ __a_ilen_read_upto8_at (buf1,
      offset, dELTA, _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 1)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 1)) `^` t1));
      ( ___7,  ___8,  ___9,  ___10, t2) <@ __a_ilen_read_upto8_at (buf2,
      offset, dELTA, _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 2)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 2)) `^` t2));
      (dELTA, _LEN, _TRAILB, aT8, t3) <@ __a_ilen_read_upto8_at (buf3,
      offset, dELTA, _LEN, _TRAILB, aT, aT8);
      st <-
      (BArray800.set64 st ((4 * (aT %/ 8)) + 3)
      ((BArray800.get64 st ((4 * (aT %/ 8)) + 3)) `^` t3));
      aT <- aT8;
    } else {
      
    }
    offset <- (offset + dELTA);
    at <- (4 * (aT %/ 8));
    while ((at < ((4 * (aT %/ 8)) + (4 * (_LEN %/ 8))))) {
      t0 <- (BArray999.get64d buf0 offset);
      st <-
      (BArray800.set64 st (at + 0) ((BArray800.get64 st (at + 0)) `^` t0));
      t1 <- (BArray999.get64d buf1 offset);
      st <-
      (BArray800.set64 st (at + 1) ((BArray800.get64 st (at + 1)) `^` t1));
      t2 <- (BArray999.get64d buf2 offset);
      st <-
      (BArray800.set64 st (at + 2) ((BArray800.get64 st (at + 2)) `^` t2));
      t3 <- (BArray999.get64d buf3 offset);
      offset <- (offset + 8);
      st <-
      (BArray800.set64 st (at + 3) ((BArray800.get64 st (at + 3)) `^` t3));
      at <- (at + 4);
    }
    aT <- (aT + (8 * (_LEN %/ 8)));
    _LEN <- (_LEN %% 8);
    if (((0 < _LEN) \/ ((_TRAILB %% 256) <> 0))) {
      ( ___11,  ___12,  ___13,  ___14, t0) <@ __a_ilen_read_upto8_at (
      buf0, offset, 0, _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 0) ((BArray800.get64 st (at + 0)) `^` t0));
      ( ___15,  ___16,  ___17,  ___18, t1) <@ __a_ilen_read_upto8_at (
      buf1, offset, 0, _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 1) ((BArray800.get64 st (at + 1)) `^` t1));
      ( ___19,  ___20,  ___21,  ___22, t2) <@ __a_ilen_read_upto8_at (
      buf2, offset, 0, _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 2) ((BArray800.get64 st (at + 2)) `^` t2));
      (dELTA, _LEN, _TRAILB, aT, t3) <@ __a_ilen_read_upto8_at (buf3, 
      offset, 0, _LEN, _TRAILB, aT, aT);
      st <-
      (BArray800.set64 st (at + 3) ((BArray800.get64 st (at + 3)) `^` t3));
      offset <- (offset + dELTA);
    } else {
      
    }
    return (st, aT, offset);
  }
  proc __absorb_avx2x4 (st:BArray800.t, aT:int, buf0:BArray999.t,
                        buf1:BArray999.t, buf2:BArray999.t, buf3:BArray999.t,
                        _TRAILB:int, _RATE8:int) : BArray800.t * int = {
    var _LEN:int;
    var iTERS:int;
    var offset:int;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    offset <- 0;
    _LEN <- 999;
    if ((_RATE8 <= (aT + _LEN))) {
      (st,  __, offset) <@ __addstate_avx2x4 (st, aT, buf0, buf1, buf2, 
      buf3, offset, (_RATE8 - aT), 0);
      _LEN <- (_LEN - (_RATE8 - aT));
      aT <- 0;
      st <@ _keccakf1600_avx2x4 (st);
      iTERS <- (_LEN %/ _RATE8);
      i <- 0;
      while ((i < iTERS)) {
        (st,  ___0, offset) <@ __addstate_avx2x4 (st, 0, buf0, buf1, 
        buf2, buf3, offset, _RATE8, 0);
        st <@ _keccakf1600_avx2x4 (st);
        i <- (i + 1);
      }
      _LEN <- (_LEN %% _RATE8);
    } else {
      
    }
    (st, aT,  ___1) <@ __addstate_avx2x4 (st, aT, buf0, buf1, buf2, buf3,
    offset, _LEN, _TRAILB);
    if ((_TRAILB <> 0)) {
      st <@ __addratebit_avx2x4 (st, _RATE8);
    } else {
      
    }
    return (st, aT);
  }
  proc __dumpstate_avx2x4 (buf0:BArray999.t, buf1:BArray999.t,
                           buf2:BArray999.t, buf3:BArray999.t, offset:int,
                           _LEN:int, st:BArray800.t) : BArray999.t *
                                                       BArray999.t *
                                                       BArray999.t *
                                                       BArray999.t * int = {
    var x0:W256.t;
    var x1:W256.t;
    var x2:W256.t;
    var x3:W256.t;
    var t0:W64.t;
    var t1:W64.t;
    var t2:W64.t;
    var t3:W64.t;
    var i:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    var  ___5:int;
    var  ___6:int;
    i <- 0;
    while ((i < (32 * (_LEN %/ 32)))) {
      x0 <- (BArray800.get256d st ((4 * i) + (0 * 32)));
      x1 <- (BArray800.get256d st ((4 * i) + (1 * 32)));
      x2 <- (BArray800.get256d st ((4 * i) + (2 * 32)));
      x3 <- (BArray800.get256d st ((4 * i) + (3 * 32)));
      i <- (i + 32);
      (x0, x1, x2, x3) <@ __4u64x4_u256x4 (x0, x1, x2, x3);
      buf0 <- (BArray999.set256d buf0 offset x0);
      buf1 <- (BArray999.set256d buf1 offset x1);
      buf2 <- (BArray999.set256d buf2 offset x2);
      buf3 <- (BArray999.set256d buf3 offset x3);
      offset <- (offset + 32);
    }
    while ((i < (8 * (_LEN %/ 8)))) {
      t0 <- (BArray800.get64d st ((4 * i) + (0 * 8)));
      buf0 <- (BArray999.set64d buf0 offset t0);
      t1 <- (BArray800.get64d st ((4 * i) + (1 * 8)));
      buf1 <- (BArray999.set64d buf1 offset t1);
      t2 <- (BArray800.get64d st ((4 * i) + (2 * 8)));
      buf2 <- (BArray999.set64d buf2 offset t2);
      t3 <- (BArray800.get64d st ((4 * i) + (3 * 8)));
      buf3 <- (BArray999.set64d buf3 offset t3);
      i <- (i + 8);
      offset <- (offset + 8);
    }
    if ((0 < (_LEN %% 8))) {
      t0 <- (BArray800.get64d st ((4 * i) + (0 * 8)));
      (buf0,  __,  ___0) <@ __a_ilen_write_upto8 (buf0, offset, 0,
      (_LEN %% 8), t0);
      t1 <- (BArray800.get64d st ((4 * i) + (1 * 8)));
      (buf1,  ___1,  ___2) <@ __a_ilen_write_upto8 (buf1, offset, 0,
      (_LEN %% 8), t1);
      t2 <- (BArray800.get64d st ((4 * i) + (2 * 8)));
      (buf2,  ___3,  ___4) <@ __a_ilen_write_upto8 (buf2, offset, 0,
      (_LEN %% 8), t2);
      t3 <- (BArray800.get64d st ((4 * i) + (3 * 8)));
      (buf3,  ___5,  ___6) <@ __a_ilen_write_upto8 (buf3, offset, 0,
      (_LEN %% 8), t3);
      offset <- (offset + (_LEN %% 8));
    } else {
      
    }
    return (buf0, buf1, buf2, buf3, offset);
  }
  proc __squeeze_avx2x4 (st:BArray800.t, buf0:BArray999.t, buf1:BArray999.t,
                         buf2:BArray999.t, buf3:BArray999.t, _RATE8:int) : 
  BArray800.t * BArray999.t * BArray999.t * BArray999.t * BArray999.t = {
    var _LEN:int;
    var iTERS:int;
    var lO:int;
    var offset:int;
    var i:int;
    offset <- 0;
    _LEN <- 999;
    iTERS <- (_LEN %/ _RATE8);
    lO <- (_LEN %% _RATE8);
    if ((0 < iTERS)) {
      i <- 0;
      while ((i < iTERS)) {
        st <@ _keccakf1600_avx2x4 (st);
        (buf0, buf1, buf2, buf3, offset) <@ __dumpstate_avx2x4 (buf0, 
        buf1, buf2, buf3, offset, _RATE8, st);
        i <- (i + 1);
      }
    } else {
      
    }
    if ((0 < lO)) {
      st <@ _keccakf1600_avx2x4 (st);
      (buf0, buf1, buf2, buf3, offset) <@ __dumpstate_avx2x4 (buf0, buf1,
      buf2, buf3, offset, lO, st);
    } else {
      
    }
    return (st, buf0, buf1, buf2, buf3);
  }
  proc _add_bcast_updstate_avx2x4 (st:BArray800.t, at:int, buf:BArray999.t,
                                   off:int, upto:int) : BArray800.t * int *
                                                        int = {
    var at8:W64.t;
    var t64:W64.t;
    var sh:W8.t;
    var t128:W128.t;
    var t256:W256.t;
    var upto8:W64.t;
    var len:int;
    var off2:int;
    var newat:int;
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      (off2, t64) <@ __a_rlen_read_upto8 (buf, off, len);
      len <- (len + (W64.to_uint at8));
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      t128 <- (VMOV_64 t64);
      t256 <- (VPBROADCAST_4u64 (truncateu64 t128));
      t256 <- (t256 `^` (BArray800.get256d st ((4 * at) + 0)));
      st <- (BArray800.set256d st ((4 * at) + 0) t256);
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        off <- (off + len);
        at <- (at + 8);
      } else {
        off <- off2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    newat <- (newat + 8);
    while ((newat <= upto)) {
      t256 <- (VPBROADCAST_4u64 (BArray999.get64d buf off));
      t256 <- (t256 `^` (BArray800.get256d st (4 * at)));
      st <- (BArray800.set256d st (4 * at) t256);
      at <- newat;
      off <- (off + 8);
      newat <- (newat + 8);
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      (off, t64) <@ __a_rlen_read_upto8 (buf, off, (W64.to_uint upto8));
      t128 <- (VMOV_64 t64);
      t256 <- (VPBROADCAST_4u64 (truncateu64 t128));
      t256 <- (t256 `^` (BArray800.get256d st (4 * at)));
      st <- (BArray800.set256d st (4 * at) t256);
    } else {
      
    }
    at <- upto;
    return (st, at, off);
  }
  proc _absorb_bcast_updstate_avx2x4 (st:BArray808.t, buf:BArray999.t,
                                      len:int) : BArray808.t = {
    var ststatus:W64.t;
    var stk:BArray800.t;
    var r8:int;
    var at:int;
    var off:int;
    var  __:W64.t;
    var  ___0:W64.t;
    var  ___1:int;
    stk <- witness;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    stk <- (SBArray808_800.get_sub256 st 0);
    off <- 0;
    len <- (len + at);
    while ((r8 <= len)) {
      (stk, at, off) <@ _add_bcast_updstate_avx2x4 (stk, at, buf, off, r8);
      stk <@ _keccakf1600_avx2x4 (stk);
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (stk, at,  ___1) <@ _add_bcast_updstate_avx2x4 (stk, at, buf, off, len);
    st <- (SBArray808_800.set_sub256 st 0 stk);
    st <- (BArray808.set8d st (32 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _add_updstate_avx2x4 (st:BArray800.t, at:int, buf0:BArray999.t,
                             buf1:BArray999.t, buf2:BArray999.t,
                             buf3:BArray999.t, off:int, upto:int) : BArray800.t *
                                                                    int * int = {
    var at8:W64.t;
    var shval:W8.t;
    var t64:W64.t;
    var sh:W8.t;
    var upto8:W64.t;
    var len:int;
    var off2:int;
    var newat:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      shval <- (truncateu8 at8);
      shval <- (shval `<<` (W8.of_int 3));
      ( __, t64) <@ __a_rlen_read_upto8 (buf0, off, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 0)
      ((BArray800.get64d st ((4 * at) + 0)) `^` t64));
      ( ___0, t64) <@ __a_rlen_read_upto8 (buf1, off, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 8)
      ((BArray800.get64d st ((4 * at) + 8)) `^` t64));
      ( ___1, t64) <@ __a_rlen_read_upto8 (buf2, off, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 16)
      ((BArray800.get64d st ((4 * at) + 16)) `^` t64));
      (off2, t64) <@ __a_rlen_read_upto8 (buf3, off, len);
      sh <- shval;
      t64 <- (t64 `<<` (sh `&` (W8.of_int 63)));
      st <-
      (BArray800.set64d st ((4 * at) + 24)
      ((BArray800.get64d st ((4 * at) + 24)) `^` t64));
      len <- (len + (W64.to_uint at8));
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        off <- (off + len);
        at <- (at + 8);
      } else {
        off <- off2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    newat <- (newat + 8);
    while ((newat <= upto)) {
      t64 <- (BArray999.get64d buf0 off);
      st <-
      (BArray800.set64d st ((4 * at) + 0)
      ((BArray800.get64d st ((4 * at) + 0)) `^` t64));
      t64 <- (BArray999.get64d buf1 off);
      st <-
      (BArray800.set64d st ((4 * at) + 8)
      ((BArray800.get64d st ((4 * at) + 8)) `^` t64));
      t64 <- (BArray999.get64d buf2 off);
      st <-
      (BArray800.set64d st ((4 * at) + 16)
      ((BArray800.get64d st ((4 * at) + 16)) `^` t64));
      t64 <- (BArray999.get64d buf3 off);
      st <-
      (BArray800.set64d st ((4 * at) + 24)
      ((BArray800.get64d st ((4 * at) + 24)) `^` t64));
      at <- newat;
      off <- (off + 8);
      newat <- (newat + 8);
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      ( ___2, t64) <@ __a_rlen_read_upto8 (buf0, off, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 0)
      ((BArray800.get64d st ((4 * at) + 0)) `^` t64));
      ( ___3, t64) <@ __a_rlen_read_upto8 (buf1, off, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 8)
      ((BArray800.get64d st ((4 * at) + 8)) `^` t64));
      ( ___4, t64) <@ __a_rlen_read_upto8 (buf2, off, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 16)
      ((BArray800.get64d st ((4 * at) + 16)) `^` t64));
      (off, t64) <@ __a_rlen_read_upto8 (buf3, off, (W64.to_uint upto8));
      st <-
      (BArray800.set64d st ((4 * at) + 24)
      ((BArray800.get64d st ((4 * at) + 24)) `^` t64));
    } else {
      
    }
    at <- upto;
    return (st, at, off);
  }
  proc _absorb_updstate_avx2x4 (st:BArray808.t, buf0:BArray999.t,
                                buf1:BArray999.t, buf2:BArray999.t,
                                buf3:BArray999.t, len:int) : BArray808.t = {
    var ststatus:W64.t;
    var stk:BArray800.t;
    var r8:int;
    var at:int;
    var off:int;
    var  __:W64.t;
    var  ___0:W64.t;
    var  ___1:int;
    stk <- witness;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    stk <- (SBArray808_800.get_sub256 st 0);
    (* Erased call to spill *)
    off <- 0;
    len <- (len + at);
    while ((r8 <= len)) {
      (* Erased call to spill *)
      (stk, at, off) <@ _add_updstate_avx2x4 (stk, at, buf0, buf1, buf2,
      buf3, off, r8);
      (* Erased call to unspill *)
      stk <@ _keccakf1600_avx2x4 (stk);
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (stk, at,  ___1) <@ _add_updstate_avx2x4 (stk, at, buf0, buf1, buf2,
    buf3, off, len);
    (* Erased call to unspill *)
    st <- (SBArray808_800.set_sub256 st 0 stk);
    st <- (BArray808.set8d st (32 * 25) (truncateu8 (W64.of_int at)));
    return st;
  }
  proc _dump_updstate_avx2x4 (buf0:BArray999.t, buf1:BArray999.t,
                              buf2:BArray999.t, buf3:BArray999.t, off:int,
                              st:BArray800.t, at:int, upto:int) : BArray999.t *
                                                                  BArray999.t *
                                                                  BArray999.t *
                                                                  BArray999.t *
                                                                  int * int = {
    var at8:W64.t;
    var sh:W8.t;
    var t64:W64.t;
    var upto8:W64.t;
    var len:int;
    var off2:int;
    var newat:int;
    var  __:int;
    var  ___0:int;
    var  ___1:int;
    var  ___2:int;
    var  ___3:int;
    var  ___4:int;
    at8 <- (W64.of_int at);
    at8 <- (at8 `&` (W64.of_int 7));
    if ((at8 <> (W64.of_int 0))) {
      len <- upto;
      len <- (len - at);
      at <- (at `|>>` 3);
      at <- (at `<<` 3);
      sh <- (truncateu8 at8);
      sh <- (sh `<<` (W8.of_int 3));
      t64 <- (BArray800.get64d st ((4 * at) + 0));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
      (buf0,  __) <@ __a_rlen_write_upto8 (buf0, off, t64, len);
      t64 <- (BArray800.get64d st ((4 * at) + 8));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
      (buf1,  ___0) <@ __a_rlen_write_upto8 (buf1, off, t64, len);
      t64 <- (BArray800.get64d st ((4 * at) + 16));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
      (buf2,  ___1) <@ __a_rlen_write_upto8 (buf2, off, t64, len);
      t64 <- (BArray800.get64d st ((4 * at) + 24));
      t64 <- (t64 `>>` (sh `&` (W8.of_int 63)));
      (buf3, off2) <@ __a_rlen_write_upto8 (buf3, off, t64, len);
      len <- (len + (W64.to_uint at8));
      if ((8 <= len)) {
        len <- 8;
        len <- (len - (W64.to_uint at8));
        off <- (off + len);
        at <- (at + 8);
      } else {
        off <- off2;
        at <- upto;
      }
    } else {
      
    }
    newat <- at;
    newat <- (newat + 8);
    while ((newat <= upto)) {
      t64 <- (BArray800.get64d st ((4 * at) + 0));
      buf0 <- (BArray999.set64d buf0 off t64);
      t64 <- (BArray800.get64d st ((4 * at) + 8));
      buf1 <- (BArray999.set64d buf1 off t64);
      t64 <- (BArray800.get64d st ((4 * at) + 16));
      buf2 <- (BArray999.set64d buf2 off t64);
      t64 <- (BArray800.get64d st ((4 * at) + 24));
      buf3 <- (BArray999.set64d buf3 off t64);
      at <- newat;
      off <- (off + 8);
      newat <- (newat + 8);
    }
    if ((at < upto)) {
      upto8 <- (W64.of_int upto);
      upto8 <- (upto8 `&` (W64.of_int 7));
      t64 <- (BArray800.get64d st ((4 * at) + 0));
      (buf0,  ___2) <@ __a_rlen_write_upto8 (buf0, off, t64,
      (W64.to_uint upto8));
      t64 <- (BArray800.get64d st ((4 * at) + 8));
      (buf1,  ___3) <@ __a_rlen_write_upto8 (buf1, off, t64,
      (W64.to_uint upto8));
      t64 <- (BArray800.get64d st ((4 * at) + 16));
      (buf2,  ___4) <@ __a_rlen_write_upto8 (buf2, off, t64,
      (W64.to_uint upto8));
      t64 <- (BArray800.get64d st ((4 * at) + 24));
      (buf3, off) <@ __a_rlen_write_upto8 (buf3, off, t64,
      (W64.to_uint upto8));
    } else {
      
    }
    at <- upto;
    return (buf0, buf1, buf2, buf3, off, at);
  }
  proc _squeeze_updstate_avx2x4 (st:BArray808.t, buf0:BArray999.t,
                                 buf1:BArray999.t, buf2:BArray999.t,
                                 buf3:BArray999.t, len:int) : BArray808.t *
                                                              BArray999.t *
                                                              BArray999.t *
                                                              BArray999.t *
                                                              BArray999.t = {
    var ststatus:W64.t;
    var stk:BArray800.t;
    var r8:int;
    var at:int;
    var off:int;
    var  __:W64.t;
    var  ___0:W64.t;
    var  ___1:int;
    stk <- witness;
    ststatus <- (BArray808.get64 st (4 * 25));
    (* Erased call to declassify *)
     __ <- (init_msf);
    ( ___0, r8, at) <@ _ststatus_data_avx2x4 (ststatus);
    stk <- (SBArray808_800.get_sub256 st 0);
    if ((at = 0)) {
      stk <@ _keccakf1600_avx2x4 (stk);
    } else {
      
    }
    off <- 0;
    len <- (len + at);
    while ((r8 < len)) {
      (buf0, buf1, buf2, buf3, off, at) <@ _dump_updstate_avx2x4 (buf0, 
      buf1, buf2, buf3, off, stk, at, r8);
      stk <@ _keccakf1600_avx2x4 (stk);
      len <- (len - r8);
      at <- 0;
    }
    len <- len;
    (buf0, buf1, buf2, buf3,  ___1, at) <@ _dump_updstate_avx2x4 (buf0, 
    buf1, buf2, buf3, off, stk, at, len);
    st <- (SBArray808_800.set_sub256 st 0 stk);
    st <- (BArray808.set8d st (32 * 25) (truncateu8 (W64.of_int at)));
    return (st, buf0, buf1, buf2, buf3);
  }
  proc absorb_bcast_updstate_avx2x4 (st:BArray808.t, buf:BArray999.t, len:int) : 
  BArray808.t = {
    
    st <- st;
    buf <- buf;
    len <- len;
    st <@ _absorb_bcast_updstate_avx2x4 (st, buf, len);
    return st;
  }
  proc absorb_updstate_avx2x4 (st:BArray808.t, buf0:BArray999.t,
                               buf1:BArray999.t, buf2:BArray999.t,
                               buf3:BArray999.t, len:int) : BArray808.t = {
    
    st <- st;
    buf0 <- buf0;
    buf1 <- buf1;
    buf2 <- buf2;
    buf3 <- buf3;
    len <- len;
    st <@ _absorb_updstate_avx2x4 (st, buf0, buf1, buf2, buf3, len);
    return st;
  }
  proc squeeze_updstate_avx2x4 (st:BArray808.t, buf0:BArray999.t,
                                buf1:BArray999.t, buf2:BArray999.t,
                                buf3:BArray999.t, len:int) : BArray808.t *
                                                             BArray999.t *
                                                             BArray999.t *
                                                             BArray999.t *
                                                             BArray999.t = {
    
    st <- st;
    buf0 <- buf0;
    buf1 <- buf1;
    buf2 <- buf2;
    buf3 <- buf3;
    (st, buf0, buf1, buf2, buf3) <@ _squeeze_updstate_avx2x4 (st, buf0, 
    buf1, buf2, buf3, len);
    return (st, buf0, buf1, buf2, buf3);
  }
}.
