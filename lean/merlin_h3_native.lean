import Std.Tactic.BVDecide

/-!
# merlin_h3_native — structural abi, reversible ycocg-r, and rotl32 bijections
-/

namespace leanonme.merlin_h3_native

theorem q4ss_sym_range_bounded (q : Int) (h1 : -7 ≤ q) (h2 : q ≤ 7) :
    1 ≤ q + 8 ∧ q + 8 ≤ 15 := by
  omega

theorem h3_tiny42_block_partition : 42 + 8 = (50 : Nat) := rfl

theorem h3_adaln_stride_exact : 3 * 6 * 5376 = (96768 : Nat) := rfl

theorem h3_vpatch_dim_exact : 24 * 1 * 2 * 2 = (96 : Nat) := rfl

theorem h3_vae_proj_out_exact : 3 * 4 * 16 * 16 = (3072 : Nat) := rfl

theorem h3_ycocgr_mod256_roundtrip (r g b : UInt8) :
    let co := r - b
    let t  := b + (co >>> 1)
    let cg := g - t
    let y  := t + (cg >>> 1)
    let t2 := y - (cg >>> 1)
    let g2 := cg + t2
    let b2 := t2 - (co >>> 1)
    let r2 := co + b2
    r2 = r ∧ g2 = g ∧ b2 = b := by
  bv_decide

theorem h3_vae_tile_coverage_832 : 4 * 256 - 3 * 64 = (832 : Nat) := rfl

theorem h3_vae_tile_coverage_480 : 3 * 256 - 2 * 144 = (480 : Nat) := rfl

theorem h3_vae_tile_coverage_288 : 2 * 256 - 1 * 224 = (288 : Nat) := rfl

theorem h3_vae_temporal_clip_exact : (5 + 2) * 4 - 3 - 5 - 3 = (17 : Nat) := rfl

theorem h3_rotl32_invertible_13 (x : UInt32) :
    let y := (x <<< 13) ||| (x >>> 19)
    let z := (y >>> 13) ||| (y <<< 19)
    z = x := by
  bv_decide

#print axioms q4ss_sym_range_bounded
#print axioms h3_tiny42_block_partition
#print axioms h3_adaln_stride_exact
#print axioms h3_vpatch_dim_exact
#print axioms h3_vae_proj_out_exact
#print axioms h3_ycocgr_mod256_roundtrip
#print axioms h3_vae_tile_coverage_832
#print axioms h3_vae_tile_coverage_480
#print axioms h3_vae_tile_coverage_288
#print axioms h3_vae_temporal_clip_exact
#print axioms h3_rotl32_invertible_13

end leanonme.merlin_h3_native
