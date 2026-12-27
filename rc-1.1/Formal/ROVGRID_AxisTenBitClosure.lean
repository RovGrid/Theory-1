import ROVGRID_AxisReverseComplement

/-! Closure of the ten-to-eight-bit structural bridge, conditional on the
    choice of a complement at the two deleted coordinate positions. -/
namespace ROVGRID.AxisTenBitClosure
open ROVGRID.AxisReverseComplement

def ordinaryReflect (w : Word5) : Word5 :=
  ⟨swap w.e, swap w.d, swap w.c, swap w.b, swap w.a⟩

def twistedReflect (w : Word5) : Word5 :=
  ⟨swap w.e, swap w.d, comp w.c, swap w.b, swap w.a⟩

def encode5 (w : Word5) : Word5 :=
  ⟨w.a, w.b, w.c, swap (comp w.d), swap (comp w.e)⟩

theorem ordinary_involutive (w : Word5) : ordinaryReflect (ordinaryReflect w) = w := by
  cases w
  simp [ordinaryReflect, swap_twice]

theorem ordinary_fixed_iff (w : Word5) :
    ordinaryReflect w = w ↔ w.e = swap w.a ∧ w.d = swap w.b ∧ swap w.c = w.c := by
  constructor
  · intro h
    exact ⟨(congrArg Word5.e h).symm, (congrArg Word5.d h).symm, congrArg Word5.c h⟩
  · intro h
    cases w with
    | mk a b c d e =>
      change e = swap a ∧ d = swap b ∧ swap c = c at h
      rcases h with ⟨he,hd,hc⟩
      subst d; subst e
      simp [ordinaryReflect, swap_twice, hc]

theorem no_full_reflection_conjugacy (f : Word5 → Word5)
    (h : ∀ w, f (ordinaryReflect w) = rc5 (f w)) : False := by
  let w : Word5 := ⟨(false,false),(false,false),(false,false),(false,false),(false,false)⟩
  have hw : ordinaryReflect w = w := by rfl
  have e := h w
  rw [hw] at e
  exact rc5_has_no_fixed (f w) e.symm

theorem twisted_involutive (w : Word5) : twistedReflect (twistedReflect w) = w := by
  cases w
  simp [twistedReflect, swap_twice, comp_twice]

theorem twist_has_no_fixed (w : Word5) : twistedReflect w ≠ w := by
  intro h
  exact comp_has_no_fixed w.c (congrArg Word5.c h)

theorem encode5_involutive (w : Word5) : encode5 (encode5 w) = w := by
  cases w
  simp [encode5, swap_comp, comp_twice, swap_twice]

theorem conjugacy10 (w : Word5) : encode5 (rc5 w) = twistedReflect (encode5 w) := by
  cases w
  simp [encode5, rc5, twistedReflect, swap_twice, comp_twice]

theorem deletion_commutes_with_twist (w : Word5) :
    dropCenter (twistedReflect w) = reflect (dropCenter w) := by rfl

theorem deletion_commutes_with_encoding (w : Word5) :
    dropCenter (encode5 w) = enc (dropCenter w) := by rfl

theorem fixed_center_symbols : (symbols.filter fun p => decide (swap p=p)).length = 2 := by decide

theorem full_fixed_count_from_pairs : 4*4*2 = (32 : Nat) := by decide

theorem fixed_free_pair_count : 4^5/2 = (512 : Nat) := by decide

#print axioms ordinary_fixed_iff
#print axioms no_full_reflection_conjugacy
#print axioms twist_has_no_fixed
#print axioms encode5_involutive
#print axioms conjugacy10
#print axioms deletion_commutes_with_twist
#print axioms deletion_commutes_with_encoding
end ROVGRID.AxisTenBitClosure
