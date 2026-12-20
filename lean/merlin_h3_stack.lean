/-!
# merlin_h3_stack — n5 involutory rollback, hwm1-sl2 unit det, and n3a bounds
-/

namespace leanonme.merlin_h3_stack

theorem n5_xor_involution (a b : UInt64) : (a ^^^ b) ^^^ b = a := by
  have h : (a ^^^ b) ^^^ b = a ^^^ (b ^^^ b) := UInt64.xor_assoc a b b
  rw [h, UInt64.xor_self, UInt64.xor_zero]

theorem n5_xor_involution_u32 (a b : UInt32) : (a ^^^ b) ^^^ b = a := by
  have h : (a ^^^ b) ^^^ b = a ^^^ (b ^^^ b) := UInt32.xor_assoc a b b
  rw [h, UInt32.xor_self, UInt32.xor_zero]

theorem hwm1_sl2_unit_det (k : Int) : 1 * (k + 1) - k * 1 = 1 := by
  omega

theorem pbit_n3a_trit_bounded (x : Nat) : x % 4 < 4 := by
  omega

theorem softshape_6law_bounded (x : Nat) : x % 6 < 6 := by
  omega

theorem n5_undo_overflow_monotone (top cap ovf : Nat) (h : top ≥ cap) :
    ovf + 1 > ovf ∧ top ≥ cap := by
  exact ⟨Nat.lt_succ_self ovf, h⟩

theorem archon_o1_probe_bound (w1 w2 : Nat) (h1 : w1 ≤ 4) (h2 : w2 ≤ 4) :
    w1 + w2 ≤ 8 := by
  omega

#print axioms n5_xor_involution
#print axioms n5_xor_involution_u32
#print axioms hwm1_sl2_unit_det
#print axioms pbit_n3a_trit_bounded
#print axioms softshape_6law_bounded
#print axioms n5_undo_overflow_monotone
#print axioms archon_o1_probe_bound

end leanonme.merlin_h3_stack
