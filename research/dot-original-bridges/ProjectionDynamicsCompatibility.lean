import Lean

namespace ROVGRID.ProjectionDynamicsCompatibility

def Compatible {X : Type u} {Y : Type v} (P : X → Y) (T : X → X) : Prop :=
  ∀ x y, P x = P y → P (T x) = P (T y)

theorem factor_iff {X : Type u} {Y : Type v} (P : X → Y) (T : X → X) :
    (∃ G : Y → Y, ∀ x, G (P x) = P (T x)) ↔ Compatible P T := by
  constructor
  · rintro ⟨G,hG⟩ x y h
    rw [← hG x, ← hG y, h]
  · intro h
    classical
    let G : Y → Y := fun z =>
      if hz : ∃ x, P x = z then P (T (Classical.choose hz)) else z
    refine ⟨G, ?_⟩
    intro x
    have hx : ∃ y, P y = P x := ⟨x,rfl⟩
    simp only [G, dite_eq_left hx]
    exact h _ x (Classical.choose_spec hx)

theorem factor_unique_on_image {X : Type u} {Y : Type v} (P : X → Y) (T : X → X)
    (G H : Y → Y) (hg : ∀ x, G (P x) = P (T x))
    (hh : ∀ x, H (P x) = P (T x)) :
    ∀ x, G (P x) = H (P x) := by
  intro x
  exact (hg x).trans (hh x).symm

abbrev Cube := Fin 8
def bit0 (x : Cube) : Nat := x.val % 2
def bit1 (x : Cube) : Nat := x.val / 2 % 2
def bit2 (x : Cube) : Nat := x.val / 4 % 2

-- Relative-coordinate projection along the body diagonal of the unit cube.
def project (x : Cube) : Int × Int :=
  ((bit0 x : Int) - bit2 x, (bit1 x : Int) - bit2 x)

-- Three times the orthogonal projection onto the plane normal to (1,1,1).
def scaledOrthogonal (x : Cube) : Int × Int × Int :=
  let a : Int := bit0 x
  let b : Int := bit1 x
  let c : Int := bit2 x
  let sum := a+b+c
  (3*a-sum,3*b-sum,3*c-sum)

theorem orthogonal_same_fibers : ∀ x y : Cube,
    scaledOrthogonal x = scaledOrthogonal y ↔ project x = project y := by
  decide +kernel

-- Canonical labels of the seven image points: 0 and 7 share a fiber.
def imageLabel (x : Cube) : Fin 7 := ⟨x.val % 7, Nat.mod_lt _ (by decide)⟩

def flip (m x : Cube) : Cube :=
  ⟨(((bit0 x + bit0 m) % 2) +
     2 * ((bit1 x + bit1 m) % 2) +
     4 * ((bit2 x + bit2 m) % 2)) % 8, Nat.mod_lt _ (by decide)⟩

theorem projection_fibers :
    ∀ x y : Cube, project x = project y ↔
      x = y ∨ (x = 0 ∧ y = 7) ∨ (x = 7 ∧ y = 0) := by
  decide +kernel

theorem seven_image_labels :
    (∀ x y : Cube, project x = project y ↔ imageLabel x = imageLabel y) ∧
      (∀ j : Fin 7, ∃ x : Cube, imageLabel x = j) := by
  decide +kernel

theorem flip_reversible : ∀ m x : Cube, flip m (flip m x) = x := by
  decide +kernel

theorem flip_classification :
    ∀ m : Cube, Compatible project (flip m) ↔ m = 0 ∨ m = 7 := by
  unfold Compatible
  decide +kernel

theorem projected_dynamics_classification (m : Cube) :
    (∃ G : (Int × Int) → (Int × Int), ∀ x,
      G (project x) = project (flip m x)) ↔ m = 0 ∨ m = 7 :=
  (factor_iff project (flip m)).trans (flip_classification m)

theorem identity_action : ∀ x : Cube, flip 0 x = x := by decide +kernel
theorem global_flip_action : ∀ x : Cube,
    project (flip 7 x) = (-(project x).1, -(project x).2) := by decide +kernel

-- Every non-compatible flip separates the collided opposite corners.
theorem negative_controls :
    ∀ m : Cube, m ≠ 0 → m ≠ 7 → project (flip m 0) ≠ project (flip m 7) := by
  decide +kernel

def extraBit (x : Cube) : Bool := bit2 x == 1

theorem one_bit_sufficient :
    ∀ x y : Cube, (project x, extraBit x) = (project y, extraBit y) → x = y := by
  decide +kernel

theorem no_bit_insufficient : project (0 : Cube) = project 7 ∧ (0 : Cube) ≠ 7 := by
  decide +kernel

theorem distinguish_required {L : Type u} (label : Cube → L)
    (h : ∀ x y : Cube, (project x, label x) = (project y, label y) → x = y) :
    label 0 ≠ label 7 := by
  intro he
  have e : (project (0 : Cube), label 0) = (project 7, label 7) :=
    by rw [no_bit_insufficient.1, he]
  exact no_bit_insufficient.2 (h 0 7 e)

theorem singleton_label_impossible (label : Cube → Fin 1) :
    ¬ (∀ x y : Cube, (project x, label x) = (project y, label y) → x = y) := by
  intro h
  apply distinguish_required label h
  exact Subsingleton.elim _ _

-- Explicit reconstruction, not merely an injectivity claim.
def recover (p : Int × Int) (b : Bool) : Cube :=
  let z : Int := if b then 1 else 0
  ⟨((p.1 + z + 2*(p.2+z) + 4*z).toNat)%8, Nat.mod_lt _ (by decide)⟩

theorem recover_exact : ∀ x : Cube, recover (project x) (extraBit x) = x := by
  decide +kernel

theorem finite_compatible_classification :
    ∀ m : Cube, Compatible imageLabel (flip m) ↔ m=0 ∨ m=7 := by
  unfold Compatible
  decide +kernel

#print axioms recover_exact
#print axioms finite_compatible_classification
#print axioms factor_iff
#print axioms factor_unique_on_image
#print axioms projection_fibers
#print axioms seven_image_labels
#print axioms flip_reversible
#print axioms flip_classification
#print axioms projected_dynamics_classification
#print axioms identity_action
#print axioms global_flip_action
#print axioms negative_controls
#print axioms one_bit_sufficient
#print axioms no_bit_insufficient
#print axioms distinguish_required
#print axioms singleton_label_impossible
end ROVGRID.ProjectionDynamicsCompatibility
