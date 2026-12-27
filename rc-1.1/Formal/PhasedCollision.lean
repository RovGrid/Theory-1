import Std
/- ROVGRID Phased48, recovered from 8 December private proof package.
   Formal local collision lemma, not a claim of physical momentum or a
   complete Lean model of the 48-channel motion on periodic grids. -/
namespace ROVGRID.PhasedCollision

def Bit (x : Int) : Prop := x=0 ∨ x=1

def forward (x y z : Int) : Int × Int × Int :=
  (x+y*(z-x), y+z*(x-y), z+x*(y-z))
def inverse (x y z : Int) : Int × Int × Int :=
  (x+z*(y-x), y+x*(z-y), z+y*(x-z))

theorem local_collision (x y z : Int) (hx : Bit x) (hy : Bit y) (hz : Bit z) :
    let w := forward x y z
    Bit w.1 ∧ Bit w.2.1 ∧ Bit w.2.2 ∧
    w.1+w.2.1+w.2.2=x+y+z ∧
    inverse w.1 w.2.1 w.2.2=(x,y,z) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;>
    subst x <;> subst y <;> subst z <;> simp [Bit, forward, inverse]

theorem singleton_fixed (x y z : Int) (hx : Bit x) (hy : Bit y) (hz : Bit z)
    (h : x+y+z≤1) : forward x y z=(x,y,z) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;>
    subst x <;> subst y <;> subst z <;> simp_all [forward]

#print axioms local_collision
#print axioms singleton_fixed
end ROVGRID.PhasedCollision
