import Lean

namespace ROVGRID.PlanarMinimum
abbrev Point := Int × Int

def det (u v w : Point) : Int :=
  (v.1-u.1)*(w.2-u.2) - (v.2-u.2)*(w.1-u.1)

-- Algebraic criterion for a full-dimensional planar convex hull:
-- at least one non-collinear triple. The geometric equivalence is
-- stated separately in the release notes.
def closure {n : Nat} (p : Fin n → Point) : Prop :=
  ∃ i j k : Fin n, det (p i) (p j) (p k) ≠ 0

def distinct {n : Nat} (p : Fin n → Point) : Prop :=
  ∀ i j : Fin n, p i = p j → i = j

theorem noncollinearIndices {n : Nat} (p : Fin n → Point) (i j k : Fin n)
    (h : det (p i) (p j) (p k) ≠ 0) :
    i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  constructor
  · intro e; subst j; simp [det] at h
  · constructor
    · intro e; subst k; simp [det] at h
    · intro e; subst k; simp [det, Int.mul_comm] at h

theorem closureRequiresThree {n : Nat} (p : Fin n → Point) (h : closure p) : 3 ≤ n := by
  rcases h with ⟨i,j,k,h⟩
  obtain ⟨hij,hik,hjk⟩ := noncollinearIndices p i j k h
  have h1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have h2 : i.val ≠ k.val := fun e => hik (Fin.ext e)
  have h3 : j.val ≠ k.val := fun e => hjk (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  omega

def parabola {n : Nat} (i : Fin n) : Point := (i.val, (i.val : Int)*(i.val : Int))

theorem parabolaDistinct (n : Nat) : distinct (@parabola n) := by
  intro i j h
  have he := congrArg Prod.fst h
  apply Fin.ext
  simp [parabola] at he
  omega

theorem closureRealizable (n : Nat) (h : 3 ≤ n) : closure (@parabola n) := by
  refine ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,?_⟩
  change (2:Int) ≠ 0
  decide

theorem minimalClosure (n : Nat) :
    (∃ p : Fin n → Point, distinct p ∧ closure p) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨p,_,hc⟩
    exact closureRequiresThree p hc
  · intro h
    exact ⟨parabola, parabolaDistinct n, closureRealizable n h⟩

theorem originTwoDirections (v w : Point) :
    det (0,0) v w = v.1*w.2-v.2*w.1 := by
  simp [det]

end ROVGRID.PlanarMinimum
