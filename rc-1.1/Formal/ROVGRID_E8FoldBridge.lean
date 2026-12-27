import Mathlib

/- ROVGRID_E8FoldBridge | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_E8FoldBridge.lean | historical check 49104890823 -/
section
namespace ROVGRID.E8FoldBridge
set_option warningAsError true

abbrev V := ℤ × ℤ × ℤ × ℤ
def neg (v : V) : V := (-v.1,-v.2.1,-v.2.2.1,-v.2.2.2)
def L (v : V) : V := (-v.2.2.2,v.1,v.2.1,v.2.2.1)
def L2 (v : V) : V := L (L v)
def L4 (v : V) : V := L2 (L2 v)

theorem signed_cycle_four (v : V) : L4 v = neg v := by
  rfl

theorem signed_cycle_eight (v : V) : L4 (L4 v) = v := by
  rcases v with ⟨a,b,c,d⟩
  simp [L4,L2,L]

theorem projective_half_fixed_zero (v : V)
    (h : L2 v = v ∨ L2 v = neg v) : v = (0,0,0,0) := by
  rcases v with ⟨a,b,c,d⟩
  rcases h with h | h
  · simp [L2,L] at h
    rcases h with ⟨h1,h2,h3,h4⟩
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    simp [ha,hb,hc,hd]
  · simp [L2,L,neg] at h
    rcases h with ⟨h1,h2,h3,h4⟩
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    simp [ha,hb,hc,hd]

-- An injective equivariant map preserves the fourth-iterate fixed-point test.
-- Thus a pure four-cycle action cannot match an eight-cycle action before folding.
theorem fourth_iterate_obstruction {X Y : Type*}
    (s : X → X) (t : Y → Y) (f : X → Y)
    (hf : Function.Injective f) (he : ∀ x, f (s x)=t (f x)) (x : X) :
    s (s (s (s x))) = x ↔ t (t (t (t (f x)))) = f x := by
  have h4 : f (s (s (s (s x)))) = t (t (t (t (f x)))) := by
    simp only [he]
  constructor
  · intro h
    rw [← h4,h]
  · intro h
    apply hf
    rw [h4,h]

#print axioms signed_cycle_four
#print axioms signed_cycle_eight
#print axioms projective_half_fixed_zero
#print axioms fourth_iterate_obstruction
end ROVGRID.E8FoldBridge
end
