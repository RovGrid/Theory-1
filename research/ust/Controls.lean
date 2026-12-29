import ScaledCodec
open RovGrid.UST
example : ¬ (∃ z : ScaledImage 10, z.val = 241) := by
  rw [scaledCodec_valid_input]
  decide
example : ∃ z : ScaledImage 10, z.val = 240 := by
  rw [scaledCodec_valid_input]
  decide
example : (integerCodec 10 1 (by decide)).decode
    ((integerCodec 10 1 (by decide)).encode (-37)) = -37 := by
  exact (integerCodec 10 1 (by decide)).leftInv (-37)
example : check 10 1 .mul 24 37 240 370 8880 = true := by decide
