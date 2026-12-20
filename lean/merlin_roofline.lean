/-!
# merlin_roofline — pure lean 4.35.0 structural spine for softtrain-roofline

proves n2 involutory xor rollback, n3b reversible residual coupling bijection,
imp-2 4-round feistel seal bijection on 128-bit particle16, hwm1-sl2 determinant-1
shear closure and t < 0 rewind, swarm honesty ledger conservation, n6 canonical
prefix-kv exact reuse and collision soundness, v2_dense_88b 128-bit pack/unpack
bijection, n2 batched sgmv lora linear additivity, and u51 symmetric dithered
rounding zero-bias conservation.
-/

namespace leanonme.merlin_roofline

structure particle16 where
  c0 : UInt32
  c1 : UInt32
  c2 : UInt32
  c3 : UInt32
  deriving DecidableEq

def xor_particle (a b : particle16) : particle16 :=
  ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2, a.c3 ^^^ b.c3⟩

theorem ui32_xor_involution (a b : UInt32) : (a ^^^ b) ^^^ b = a := by
  apply UInt32.eq_of_toBitVec_eq
  simp [UInt32.toBitVec_xor, BitVec.xor_assoc]

theorem n2_xor_particle_involution (a b : particle16) :
    xor_particle (xor_particle a b) b = a := by
  cases a; cases b
  simp [xor_particle, ui32_xor_involution]

def rev_coupling_fwd (f_fn g_fn : Int → Int) (x1 x2 : Int) : Int × Int :=
  let y1 := x1 + f_fn x2
  let y2 := x2 + g_fn y1
  (y1, y2)

def rev_coupling_inv (f_fn g_fn : Int → Int) (y1 y2 : Int) : Int × Int :=
  let x2 := y2 - g_fn y1
  let x1 := y1 - f_fn x2
  (x1, x2)

theorem n3b_coupling_left_inverse (f_fn g_fn : Int → Int) (x1 x2 : Int) :
    let (y1, y2) := rev_coupling_fwd f_fn g_fn x1 x2
    rev_coupling_inv f_fn g_fn y1 y2 = (x1, x2) := by
  dsimp [rev_coupling_fwd, rev_coupling_inv]
  have hx2 : x2 + g_fn (x1 + f_fn x2) - g_fn (x1 + f_fn x2) = x2 := by omega
  rw [hx2]
  refine Prod.ext ?_ rfl
  omega

theorem n3b_coupling_right_inverse (f_fn g_fn : Int → Int) (y1 y2 : Int) :
    let (x1, x2) := rev_coupling_inv f_fn g_fn y1 y2
    rev_coupling_fwd f_fn g_fn x1 x2 = (y1, y2) := by
  dsimp [rev_coupling_fwd, rev_coupling_inv]
  have hy1 : y1 - f_fn (y2 - g_fn y1) + f_fn (y2 - g_fn y1) = y1 := by omega
  rw [hy1]
  refine Prod.ext rfl ?_
  omega

def feistel_round_fwd (f : UInt32 → UInt32 → UInt32) (rk : UInt32) (p : particle16) : particle16 :=
  let mask : UInt32 := 0xa5a55a5a
  ⟨p.c1, p.c2 ^^^ f p.c1 rk, p.c3, p.c0 ^^^ f p.c3 (rk ^^^ mask)⟩

def feistel_round_inv (f : UInt32 → UInt32 → UInt32) (rk : UInt32) (p : particle16) : particle16 :=
  let mask : UInt32 := 0xa5a55a5a
  ⟨p.c3 ^^^ f p.c2 (rk ^^^ mask), p.c0, p.c1 ^^^ f p.c0 rk, p.c2⟩

theorem imp2_feistel_round_inv (f : UInt32 → UInt32 → UInt32) (rk : UInt32) (p : particle16) :
    feistel_round_inv f rk (feistel_round_fwd f rk p) = p := by
  cases p
  simp [feistel_round_fwd, feistel_round_inv, ui32_xor_involution]

def seal_v2_fwd (f : UInt32 → UInt32 → UInt32) (k0 k1 k2 k3 : UInt32) (p : particle16) : particle16 :=
  feistel_round_fwd f k3 (feistel_round_fwd f k2 (feistel_round_fwd f k1 (feistel_round_fwd f k0 p)))

def seal_v2_inv (f : UInt32 → UInt32 → UInt32) (k0 k1 k2 k3 : UInt32) (p : particle16) : particle16 :=
  feistel_round_inv f k0 (feistel_round_inv f k1 (feistel_round_inv f k2 (feistel_round_inv f k3 p)))

theorem imp2_seal_v2_bijection (f : UInt32 → UInt32 → UInt32) (k0 k1 k2 k3 : UInt32) (p : particle16) :
    seal_v2_inv f k0 k1 k2 k3 (seal_v2_fwd f k0 k1 k2 k3 p) = p := by
  simp [seal_v2_fwd, seal_v2_inv, imp2_feistel_round_inv]

structure mat2 where
  m00 : Int
  m01 : Int
  m10 : Int
  m11 : Int
  deriving DecidableEq

def mat2_mul (a b : mat2) : mat2 :=
  ⟨a.m00 * b.m00 + a.m01 * b.m10, a.m00 * b.m01 + a.m01 * b.m11,
   a.m10 * b.m00 + a.m11 * b.m10, a.m10 * b.m01 + a.m11 * b.m11⟩

def mat2_det (a : mat2) : Int := a.m00 * a.m11 - a.m01 * a.m10

def shear_a (k : Int) : mat2 := ⟨1, k, 0, 1⟩
def shear_b (k : Int) : mat2 := ⟨1, 0, k, 1⟩

theorem sl2_det_shear_a (k : Int) : mat2_det (shear_a k) = 1 := by
  simp [mat2_det, shear_a]

theorem sl2_det_shear_b (k : Int) : mat2_det (shear_b k) = 1 := by
  simp [mat2_det, shear_b]

theorem mat2_mul_shear_a_cancel (m : mat2) (k : Int) :
    mat2_mul (mat2_mul m (shear_a k)) (shear_a (-k)) = m := by
  cases m with | mk a b c d =>
  simp only [mat2_mul, shear_a, Int.mul_one, Int.mul_zero, Int.add_zero, Int.mul_neg]
  have h1 : -(a * k) + (a * k + b) = b := by omega
  have h2 : -(c * k) + (c * k + d) = d := by omega
  rw [h1, h2]

theorem mat2_mul_shear_b_cancel (m : mat2) (k : Int) :
    mat2_mul (mat2_mul m (shear_b k)) (shear_b (-k)) = m := by
  cases m with | mk a b c d =>
  simp only [mat2_mul, shear_b, Int.mul_one, Int.mul_zero, Int.zero_add, Int.mul_neg]
  have ha : a + b * k + -(b * k) = a := by omega
  have hc : c + d * k + -(d * k) = c := by omega
  rw [ha, hc]

theorem sl2_shear_step_rewind (m : mat2) (k1 k2 : Int) :
    mat2_mul (mat2_mul (mat2_mul (mat2_mul m (shear_a k1)) (shear_b k2)) (shear_b (-k2))) (shear_a (-k1)) = m := by
  rw [mat2_mul_shear_b_cancel, mat2_mul_shear_a_cancel]

structure honesty_ledger where
  virtual_total : Nat
  evaluated     : Nat
  n3a_pruned    : Nat
  n6_collapsed  : Nat
  dormant_pool  : Nat

def ledger_conserved (l : honesty_ledger) : Prop :=
  l.evaluated + l.n3a_pruned + l.n6_collapsed + l.dormant_pool = l.virtual_total

theorem honesty_ledger_dormant_exact (v e p c : Nat) (h : e + p + c ≤ v) :
    ledger_conserved ⟨v, e, p, c, v - (e + p + c)⟩ := by
  simp [ledger_conserved]
  omega

structure prefix_kv_entry (key_ty val_ty : Type) where
  prefix_key : key_ty
  key_hash   : UInt64
  kv_state   : val_ty

def n6_lookup {key_ty val_ty : Type} [DecidableEq key_ty]
    (hash_key : key_ty → UInt64) (eval_prefix : key_ty → val_ty)
    (entry : prefix_kv_entry key_ty val_ty) (q : key_ty) : Bool × val_ty :=
  if q = entry.prefix_key then
    if hash_key q = entry.key_hash then
      (true, entry.kv_state)
    else
      (false, eval_prefix q)
  else
    (false, eval_prefix q)

theorem n6_prefix_kv_exact {key_ty val_ty : Type} [DecidableEq key_ty]
    (hash_key : key_ty → UInt64) (eval_prefix : key_ty → val_ty)
    (p1 p2 : key_ty) (hp : p1 = p2) :
    n6_lookup hash_key eval_prefix ⟨p1, hash_key p1, eval_prefix p1⟩ p2 = (true, eval_prefix p2) := by
  rw [hp]
  simp [n6_lookup]

theorem n6_prefix_kv_exact_l1_zero {key_ty : Type} [DecidableEq key_ty]
    (hash_key : key_ty → UInt64) (eval_prefix : key_ty → Int)
    (p1 p2 : key_ty) (hp : p1 = p2) :
    (n6_lookup hash_key eval_prefix ⟨p1, hash_key p1, eval_prefix p1⟩ p2).2 - eval_prefix p2 = 0 := by
  rw [n6_prefix_kv_exact hash_key eval_prefix p1 p2 hp]
  dsimp
  omega

theorem n6_prefix_kv_miss_sound {key_ty val_ty : Type} [DecidableEq key_ty]
    (hash_key : key_ty → UInt64) (eval_prefix : key_ty → val_ty)
    (entry : prefix_kv_entry key_ty val_ty) (q : key_ty) (hne : q ≠ entry.prefix_key) :
    n6_lookup hash_key eval_prefix entry q = (false, eval_prefix q) := by
  simp [n6_lookup, hne]

theorem n6_prefix_kv_collision_no_alias {key_ty val_ty : Type} [DecidableEq key_ty]
    (hash_key : key_ty → UInt64) (eval_prefix : key_ty → val_ty)
    (entry : prefix_kv_entry key_ty val_ty) (q : key_ty)
    (_hcoll : hash_key q = entry.key_hash) (hne : q ≠ entry.prefix_key) :
    n6_lookup hash_key eval_prefix entry q = (false, eval_prefix q) :=
  n6_prefix_kv_miss_sound hash_key eval_prefix entry q hne

structure payload88 where
  c0       : UInt32
  c1       : UInt32
  c2_lo24  : BitVec 24
  deriving DecidableEq

def pack88 (payload : payload88) (hdr8 : BitVec 8) (hdr16 : BitVec 16)
    (mac16 : BitVec 16) : particle16 :=
  ⟨ payload.c0
  , payload.c1
  , UInt32.ofBitVec (BitVec.ofNat 32 (payload.c2_lo24.toNat + hdr8.toNat * 16777216))
  , UInt32.ofBitVec (BitVec.ofNat 32 (hdr16.toNat + mac16.toNat * 65536)) ⟩

def unpack88 (p : particle16) : payload88 :=
  ⟨ p.c0
  , p.c1
  , BitVec.ofNat 24 (p.c2.toBitVec.toNat % 16777216) ⟩

def unpack_hdr8 (p : particle16) : BitVec 8 :=
  BitVec.ofNat 8 (p.c2.toBitVec.toNat / 16777216)

def unpack_hdr16 (p : particle16) : BitVec 16 :=
  BitVec.ofNat 16 (p.c3.toBitVec.toNat % 65536)

def unpack_mac16 (p : particle16) : BitVec 16 :=
  BitVec.ofNat 16 (p.c3.toBitVec.toNat / 65536)

theorem dense88_pack_unpack_exact (payload : payload88)
    (hdr8 : BitVec 8) (hdr16 : BitVec 16) (mac16 : BitVec 16) :
    unpack88 (pack88 payload hdr8 hdr16 mac16) = payload := by
  cases payload with | mk w0 w1 w2 =>
  simp only [unpack88, pack88, UInt32.toBitVec_ofBitVec]
  apply congrArg (payload88.mk w0 w1)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hw2 : w2.toNat < 2 ^ 24 := w2.isLt
  have hh8 : hdr8.toNat < 2 ^ 8 := hdr8.isLt
  omega

theorem dense88_unpack_hdr8_exact (payload : payload88)
    (hdr8 : BitVec 8) (hdr16 : BitVec 16) (mac16 : BitVec 16) :
    unpack_hdr8 (pack88 payload hdr8 hdr16 mac16) = hdr8 := by
  cases payload with | mk _ _ w2 =>
  simp only [unpack_hdr8, pack88, UInt32.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hw2 : w2.toNat < 2 ^ 24 := w2.isLt
  have hh8 : hdr8.toNat < 2 ^ 8 := hdr8.isLt
  omega

theorem dense88_unpack_hdr16_exact (payload : payload88)
    (hdr8 : BitVec 8) (hdr16 : BitVec 16) (mac16 : BitVec 16) :
    unpack_hdr16 (pack88 payload hdr8 hdr16 mac16) = hdr16 := by
  simp only [unpack_hdr16, pack88, UInt32.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hh16 : hdr16.toNat < 2 ^ 16 := hdr16.isLt
  have hmac : mac16.toNat < 2 ^ 16 := mac16.isLt
  omega

theorem dense88_unpack_mac16_exact (payload : payload88)
    (hdr8 : BitVec 8) (hdr16 : BitVec 16) (mac16 : BitVec 16) :
    unpack_mac16 (pack88 payload hdr8 hdr16 mac16) = mac16 := by
  simp only [unpack_mac16, pack88, UInt32.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hh16 : hdr16.toNat < 2 ^ 16 := hdr16.isLt
  have hmac : mac16.toNat < 2 ^ 16 := mac16.isLt
  omega

theorem dense88_unpack_pack_exact (p : particle16) :
    pack88 (unpack88 p) (unpack_hdr8 p) (unpack_hdr16 p) (unpack_mac16 p) = p := by
  cases p with | mk c0 c1 c2 c3 =>
  cases c2 with | ofBitVec v2 =>
  cases c3 with | ofBitVec v3 =>
  simp only [pack88, unpack88, unpack_hdr8, unpack_hdr16, unpack_mac16]
  have hc2 : BitVec.ofNat 32
      ((BitVec.ofNat 24 (v2.toNat % 16777216)).toNat +
       (BitVec.ofNat 8 (v2.toNat / 16777216)).toNat * 16777216) = v2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have hv2 : v2.toNat < 2 ^ 32 := v2.isLt
    omega
  have hc3 : BitVec.ofNat 32
      ((BitVec.ofNat 16 (v3.toNat % 65536)).toNat +
       (BitVec.ofNat 16 (v3.toNat / 65536)).toNat * 65536) = v3 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    have hv3 : v3.toNat < 2 ^ 32 := v3.isLt
    omega
  rw [hc2, hc3]

def vec_add_int : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | w :: ws, d :: ds => (w + d) :: vec_add_int ws ds

def dot_int : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, x :: xs => w * x + dot_int ws xs

theorem dot_int_vec_add_left (w_base delta_w x : List Int)
    (h_len : w_base.length = delta_w.length) :
    dot_int (vec_add_int w_base delta_w) x = dot_int w_base x + dot_int delta_w x := by
  induction w_base generalizing delta_w x with
  | nil =>
    cases delta_w with
    | nil => simp [vec_add_int, dot_int]
    | cons _ _ => simp at h_len
  | cons w ws ih =>
    cases delta_w with
    | nil => simp at h_len
    | cons d ds =>
      cases x with
      | nil => simp [vec_add_int, dot_int]
      | cons xi xs =>
        simp only [List.length_cons] at h_len
        have htl : ws.length = ds.length := by omega
        simp only [vec_add_int, dot_int]
        rw [ih ds xs htl, Int.add_mul]
        omega

theorem n2_sgmv_linear_additivity (w_base : List Int) (delta_w : Nat → List Int)
    (b : Nat) (x : List Int) (h_len : w_base.length = (delta_w b).length) :
    dot_int (vec_add_int w_base (delta_w b)) x = dot_int w_base x + dot_int (delta_w b) x :=
  dot_int_vec_add_left w_base (delta_w b) x h_len

theorem n2_base_immutable (base : particle16) (delta : Nat → particle16) (b : Nat) :
    xor_particle (xor_particle base (delta b)) (delta b) = base :=
  n2_xor_particle_involution base (delta b)

def xor_slab : List particle16 → List particle16 → List particle16
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor_particle a b :: xor_slab as bs

theorem xor_slab_involution (base d : List particle16) (h_len : base.length = d.length) :
    xor_slab (xor_slab base d) d = base := by
  induction base generalizing d with
  | nil =>
    cases d with
    | nil => rfl
    | cons _ _ => simp at h_len
  | cons a as ih =>
    cases d with
    | nil => simp at h_len
    | cons x xs =>
      simp only [List.length_cons] at h_len
      have htl : as.length = xs.length := by omega
      simp only [xor_slab, n2_xor_particle_involution, ih xs htl]

theorem n2_slab_base_immutable (base : List particle16) (delta : Nat → List particle16)
    (b : Nat) (h_len : base.length = (delta b).length) :
    xor_slab (xor_slab base (delta b)) (delta b) = base :=
  xor_slab_involution base (delta b) h_len

theorem u51_symmetric_dither_unbiased (u d : Int) :
    (u + d) + (u - d) = 2 * u := by
  omega

theorem u51_symmetric_dither_zero_drift (u d : Int) :
    ((u + d) - u) + ((u - d) - u) = 0 := by
  omega

theorem u51_symmetric_dither_mean_exact (u d : Int) :
    ((u + d) + (u - d)) / 2 = u := by
  omega

def antithetic_pair_sum : List (Int × Int) → Int
  | [] => 0
  | (u, d) :: tl => ((u + d) + (u - d)) + antithetic_pair_sum tl

def exact_update_sum : List (Int × Int) → Int
  | [] => 0
  | (u, _) :: tl => u + exact_update_sum tl

theorem u51_antithetic_stream_unbiased (steps : List (Int × Int)) :
    antithetic_pair_sum steps = 2 * exact_update_sum steps := by
  induction steps with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with | mk u d =>
    simp only [antithetic_pair_sum, exact_update_sum]
    rw [ih]
    omega

theorem u51_deterministic_truncation_stalls (u q : Nat) (hu : 0 < u) (hlt : u < q) :
    u / q = 0 ∧ 0 < u - (u / q) * q := by
  have hdiv : u / q = 0 := Nat.div_eq_of_lt hlt
  simp [hdiv, hu]

#print axioms ui32_xor_involution
#print axioms n2_xor_particle_involution
#print axioms n3b_coupling_left_inverse
#print axioms n3b_coupling_right_inverse
#print axioms imp2_feistel_round_inv
#print axioms imp2_seal_v2_bijection
#print axioms sl2_det_shear_a
#print axioms sl2_det_shear_b
#print axioms mat2_mul_shear_a_cancel
#print axioms mat2_mul_shear_b_cancel
#print axioms sl2_shear_step_rewind
#print axioms honesty_ledger_dormant_exact
#print axioms n6_prefix_kv_exact
#print axioms n6_prefix_kv_exact_l1_zero
#print axioms n6_prefix_kv_miss_sound
#print axioms n6_prefix_kv_collision_no_alias
#print axioms dense88_pack_unpack_exact
#print axioms dense88_unpack_hdr8_exact
#print axioms dense88_unpack_hdr16_exact
#print axioms dense88_unpack_mac16_exact
#print axioms dense88_unpack_pack_exact
#print axioms dot_int_vec_add_left
#print axioms n2_sgmv_linear_additivity
#print axioms n2_base_immutable
#print axioms xor_slab_involution
#print axioms n2_slab_base_immutable
#print axioms u51_symmetric_dither_unbiased
#print axioms u51_symmetric_dither_zero_drift
#print axioms u51_symmetric_dither_mean_exact
#print axioms u51_antithetic_stream_unbiased
#print axioms u51_deterministic_truncation_stalls

end leanonme.merlin_roofline
