import NativeSelection
import Symmetry
import OrbitControls
import ReflectionBridge
import SourceCapacity
import FiveLaws

namespace ROVGRID.NativeUnified
open ROVGRID.NativeSelection ROVGRID.NativeSymmetry ROVGRID.PairSum

-- Distinct independent parameters; do not assume d=r or the gap.
theorem source_chain (d r : Nat) (hd : 0<d)
    (R : Fin d → Fin d → Prop)
    (invariant : ∀ a b i j, R i j ↔ R (swap a b i) (swap a b j))
    (h : Function.Injective (@selectedSum d R) ∧ Function.Surjective (@selectedSum d R))
    (hr : Orbit.first (r:Int)) :
    d=SourceFirst.AAA ∧ r=SourceFirst.AAA ∧ Orbit.one (r:Int) ∧
    gap r=free r ∧ Five.H r=37 ∧ Five.S r=73 ∧ Five.H r*Five.S r=2701 ∧
    2^(3*r+1)=1024 ∧ q r=136 ∧ l r=144 ∧ 2^(3*r+1)-q r=888 := by
  have e := forced_complete_selection d hd R invariant h
  have ho := (first_iff_unique_orbit _).mp hr
  have rd := NecessityAudit.source_radius_unique r ho
  have hd' : d=SourceFirst.AAA := by rw [e]; decide
  have g := ((Five.growth r).2.2 ho).2.2
  have t := selected_readout r hr
  exact ⟨hd',rd,ho,gap_is_consequence r hr,g.1,g.2.1,
    (Laws.closure r ho).1,t.1,t.2.1,t.2.2.1,t.2.2.2⟩

-- Actual class counts, geometry and source capacity tied to the same chain.
noncomputable section
open Classical
local instance (priority := low) propDec (p : Prop) : Decidable p := Classical.propDecidable p

theorem source_chain_reflections (d r : Nat) (hd : 0<d)
    (R : Fin d → Fin d → Prop)
    (invariant : ∀ a b i j, R i j ↔ R (swap a b i) (swap a b j))
    (h : Function.Injective (@selectedSum d R) ∧ Function.Surjective (@selectedSum d R))
    (hr : Orbit.first (r:Int)) :
    d=SourceFirst.AAA ∧ r=SourceFirst.AAA ∧ Orbit.one (r:Int) ∧
    Review.gap (r:Int)=0 ∧
    Review.P ((r:Int)+SourceFirst.oneI)=(Axis.capacity r:Int) ∧
    Fintype.card (ReflectionBridge.Rep (ReflectionBridge.global r))=Axis.Q ∧
    Fintype.card (ReflectionBridge.Rep (ReflectionBridge.localAction r))=Axis.L ∧
    Fintype.card (ReflectionBridge.Rep (ReflectionBridge.localAction r))-
      Fintype.card (ReflectionBridge.Rep (ReflectionBridge.global r))=free r ∧
    Axis.R r = (Axis.free r).length*r*Five.H r := by
  have s := source_chain d r hd R invariant h hr
  have ho := s.2.2.1
  have rp : 0<r := by have e := (Orbit.singleOrbit _).mp ho; omega
  have c := Laws.closure r ho
  refine ⟨s.1,s.2.1,ho,(NecessityAudit.gap_orbit_positive r rp).2 ho,
    (SourceCapacity.capacity_review_iff r).2 ho,?_,?_,?_,?_⟩
  · have hg := ReflectionBridge.global_classes r rp
    simp only [← Nat.card_eq_fintype_card] at hg ⊢
    rw [hg,s.2.1]
    decide +kernel
  · have hl := ReflectionBridge.local_classes r rp
    simp only [← Nat.card_eq_fintype_card] at hl ⊢
    rw [hl,s.2.1]
    decide +kernel
  · have hg := ReflectionBridge.class_gap_consequence r hr
    simpa only [← Nat.card_eq_fintype_card] using hg
  · exact (Link.counts r ho).2.2.2.2.2
end

#print axioms source_chain
#print axioms source_chain_reflections
end ROVGRID.NativeUnified
