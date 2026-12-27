import Mathlib
import ROVGRID_RadialSelection

namespace ROVGRID.ProjectionDynamicsCompatibility

def Compatible {X Y : Type*} (P : X → Y) (T : X → X) : Prop :=
  ∀ x y, P x = P y → P (T x) = P (T y)

def imagePoint {X Y : Type*} (P : X → Y) (x : X) : Set.range P :=
  ⟨P x, ⟨x, rfl⟩⟩

/-- The target is the actual image: no surjectivity assumption on Y. -/
theorem dynamics_iff {X Y : Type*} (P : X → Y) (T : X → X) :
    (∃ G : Set.range P → Set.range P,
      ∀ x, G (imagePoint P x) = imagePoint P (T x)) ↔ Compatible P T := by
  constructor
  · rintro ⟨G, hG⟩ x y hxy
    have e : imagePoint P x = imagePoint P y := Subtype.ext hxy
    exact congrArg Subtype.val ((hG x).symm.trans ((congrArg G e).trans (hG y)))
  · intro h
    classical
    let pick : Set.range P → X := fun y => Classical.choose y.property
    have hp : ∀ y : Set.range P, P (pick y) = y.val :=
      fun y => Classical.choose_spec y.property
    refine ⟨fun y => imagePoint P (T (pick y)), ?_⟩
    intro x
    apply Subtype.ext
    exact h (pick (imagePoint P x)) x (hp (imagePoint P x))

theorem dynamics_unique {X Y : Type*} (P : X → Y) (T : X → X)
    (G H : Set.range P → Set.range P)
    (hg : ∀ x, G (imagePoint P x) = imagePoint P (T x))
    (hh : ∀ x, H (imagePoint P x) = imagePoint P (T x)) : G = H := by
  funext y
  obtain ⟨x, hx⟩ := y.property
  have e : imagePoint P x = y := Subtype.ext hx
  rw [← e, hg, hh]

abbrev Cube := Bool × Bool × Bool
def low : Cube := (false,false,false)
def high : Cube := (true,true,true)
def sign (b : Bool) : Int := if b then 1 else -1
def signPoint (x : Cube) : ROVGRID.RadialSelection.V :=
  (sign x.1, sign x.2.1, sign x.2.2)
def project (x : Cube) := ROVGRID.RadialSelection.project (signPoint x)
def toggle (m b : Bool) : Bool := if m then !b else b
def flip (m x : Cube) : Cube :=
  (toggle m.1 x.1, toggle m.2.1 x.2.1, toggle m.2.2 x.2.2)

theorem flip_involution : ∀ m x : Cube, flip m (flip m x) = x := by decide +kernel

theorem fiber_classification : ∀ x y : Cube, project x = project y ↔
    x = y ∨ (x = low ∧ y = high) ∨ (x = high ∧ y = low) := by decide +kernel

theorem flip_classification : ∀ m : Cube,
    Compatible project (flip m) ↔ m = low ∨ m = high := by
  unfold Compatible
  decide +kernel

theorem projection_size :
    (Finset.univ : Finset Cube).card = 8 ∧
    ((Finset.univ : Finset Cube).image project).card = 7 := by decide +kernel

theorem no_unlabeled_recovery : ¬ Function.Injective project := by
  intro h
  have e : low = high := h (by decide)
  exact (by decide : low ≠ high) e

def encode (x : Cube) : ROVGRID.RadialSelection.V × Bool := (project x,x.1)

theorem one_bit_suffices : Function.Injective encode := by
  intro x y h
  have h' : ∀ a b : Cube, encode a = encode b → a = b := by decide +kernel
  exact h' x y h

noncomputable def recover (y : ROVGRID.RadialSelection.V × Bool) : Cube := by
  classical
  exact if h : ∃ x, encode x = y then Classical.choose h else low

theorem exact_recovery (x : Cube) : recover (encode x) = x := by
  classical
  unfold recover
  split_ifs with h
  · exact one_bit_suffices (Classical.choose_spec h)
  · exact (h ⟨x,rfl⟩).elim

theorem one_bit_necessary {B : Type*} (label : Cube → B)
    (h : Function.Injective (fun x => (project x,label x))) :
    label low ≠ label high := by
  intro e
  have hp : project low = project high := by decide
  have he : (project low,label low) = (project high,label high) :=
    Prod.ext hp e
  exact (by decide : low ≠ high) (h he)

theorem mixed_flip_rejected : ¬ Compatible project (flip (true,false,false)) := by
  unfold Compatible
  decide +kernel

theorem projected_flip_iff (m : Cube) :
    (∃ G : Set.range project → Set.range project,
      ∀ x, G (imagePoint project x) = imagePoint project (flip m x)) ↔
      m = low ∨ m = high :=
  (dynamics_iff project (flip m)).trans (flip_classification m)

#print axioms dynamics_iff
#print axioms dynamics_unique
#print axioms flip_involution
#print axioms fiber_classification
#print axioms flip_classification
#print axioms projection_size
#print axioms no_unlabeled_recovery
#print axioms one_bit_suffices
#print axioms exact_recovery
#print axioms one_bit_necessary
#print axioms mixed_flip_rejected
#print axioms projected_flip_iff
end ROVGRID.ProjectionDynamicsCompatibility
