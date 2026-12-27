import Std
namespace ROVGRID.Relations
open Lean.Grind
def unit : Int := 1
def pair := unit+unit
def successor := pair+unit
def gap (x : Int) := x*(x-unit)-pair*x

theorem fromPairs (n : Int) (hn : 0<n) :
    gap n = 0 ↔ n=successor := by
  unfold gap successor pair unit
  have e : n*(n-1)-(1+1)*n=n*(n-3) := by grind
  rw [e, Int.mul_eq_zero]
  omega

theorem joint (a d m : Int) (ha : 0<a) (hd : 0<d) (hm : 0<m)
    (growth : m * (a*(a-unit)) = pair * (m*a))
    (relations : d*(d-unit)=pair*d) : a=successor ∧ d=successor ∧ a=d := by
  have f : m * gap a=0 := by unfold gap; grind
  have z : gap a=0 := (Int.mul_eq_zero.mp f).resolve_left (by omega)
  have x := (fromPairs a ha).mp z
  have y := (fromPairs d hd).mp (by unfold gap; rw [relations]; omega)
  exact ⟨x,y,x.trans y.symm⟩

theorem complement (n : Int) :
    n-unit=pair ↔ n=successor := by unfold successor; omega

theorem redundant (d : Int) : (d-1)*(d-2)-2 = gap d := by
  unfold gap pair unit; grind

theorem hamming (d q : Int) (hd : 2≤d) (hq : 2≤q) :
    (d-1)*(q-1)=2 ↔ (d=3 ∧ q=2) ∨ (d=2 ∧ q=3) := by
  constructor
  · intro h
    have a := Int.mul_nonneg (show 0≤d-2 by omega) (show 0≤q-2 by omega)
    have z : (d-2)*(q-2) = 5-d-q := by grind
    by_cases b : d=2
    · subst d; grind
    · omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem balls (d k : Nat) (hd : d>0) :
    (∀ w : Nat, w≤d → (w≤k ↔ ¬d-w≤k)) ↔ d=2*k+1 := by
  constructor
  · intro h
    have u := h 0 (by omega)
    have r := h k (by omega)
    have t := h (k+1) (by omega)
    omega
  · intro e w h; omega


def vertex (i : Nat) : List Bool :=
  match i with
  | 0 => [false,false,false]
  | 1 => [false,true,true]
  | 2 => [true,false,true]
  | _ => [true,true,false]

def onFace (i j : Nat) (b : Bool) := (vertex i)[j]? == some b
def labels : List (Nat × Bool) := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]
def edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def incident (e : Nat × Nat) (f : Nat × Bool) := onFace e.1 f.1 f.2 && onFace e.2 f.1 f.2
theorem incidence :
    (edges.all fun e => (labels.filter (incident e)).length == 1) = true ∧
    (labels.all fun f => (edges.filter fun e => incident e f).length == 1) = true := by
  decide +kernel
#print axioms fromPairs
#print axioms joint
#print axioms complement
#print axioms redundant
#print axioms hamming
#print axioms balls
#print axioms incidence
end ROVGRID.Relations
