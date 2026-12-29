import UST
namespace RovGrid.UST

def ScaledImage (u : Int) := { y : Int // u ∣ y }

def scaledCodec (u : Int) (hu : u ≠ 0) : Codec Int (ScaledImage u) where
  encode x := ⟨u*x, ⟨x,rfl⟩⟩
  decode y := y.val / u
  leftInv x := Int.mul_ediv_cancel_left x hu
  rightInv y := by
    apply Subtype.ext
    change u * (y.val / u) = y.val
    rw [Int.mul_comm]
    exact Int.ediv_mul_cancel y.property

theorem scaledCodec_valid_input (u y : Int) :
    (∃ z : ScaledImage u, z.val = y) ↔ y % u = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨z,hz⟩
    rw [← hz]
    exact z.property
  · intro h
    exact ⟨⟨y,h⟩,rfl⟩

theorem scale_nonzero (base level : Nat) (h : 2 ≤ base) :
    scale base level ≠ 0 := by
  unfold scale
  apply Int.ofNat_ne_zero.mpr
  exact Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < base))

def integerCodec (base level : Nat) (h : 2 ≤ base) :
    Codec Int (ScaledImage (scale base level)) :=
  scaledCodec (scale base level) (scale_nonzero base level h)

theorem evalOp_transport (base level : Nat) (h : 2 ≤ base)
    (op : Op) (x y : Int) :
    (lift₂ (integerCodec base level h) (integerCodec base level h)
      (integerCodec base level h) (evalOp op)
      ((integerCodec base level h).encode x)
      ((integerCodec base level h).encode y)).val =
      scale base level * evalOp op x y := by
  rw [lift₂_apply]
  rfl

theorem accepted_certificate_transport (base level : Nat)
    (h : 2 ≤ base) (op : Op) (x y X Y Z : Int)
    (hc : check base level op x y X Y Z = true) :
    (∃ X' Y' : ScaledImage (scale base level),
      X'.val = X ∧ Y'.val = Y ∧
      (lift₂ (integerCodec base level h) (integerCodec base level h)
        (integerCodec base level h) (evalOp op) X' Y').val = Z) := by
  have hv := (check_sound base level op x y X Y Z).mp hc
  rcases hv with ⟨_,hx,hy,hz⟩
  refine ⟨(integerCodec base level h).encode x,
    (integerCodec base level h).encode y, ?_, ?_, ?_⟩
  · exact hx.symm
  · exact hy.symm
  · rw [evalOp_transport]
    exact hz.symm

#print axioms scaledCodec
#print axioms scaledCodec_valid_input
#print axioms scale_nonzero
#print axioms evalOp_transport
#print axioms accepted_certificate_transport
end RovGrid.UST
