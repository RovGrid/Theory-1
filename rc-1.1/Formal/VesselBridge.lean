import VesselSpatial
import Continuation
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ROVGRID.Vessels

-- Actual positional encoding in every integer radix, least-significant digit first.
def decode (b : Nat) : List Nat → Nat
 | [] => 0
 | d::ds => d+b*decode b ds

def encode (b : Nat) (hb : 2≤b) (n : Nat) : List Nat :=
 if n=0 then [] else n%b :: encode b hb (n/b)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem encode_decode (b : Nat) (hb : 2≤b) (n : Nat) : decode b (encode b hb n)=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [encode]
    split
    · rename_i e; simp [decode,e]
    · rename_i h
      simp only [decode]
      rw [ih (n/b) (Nat.div_lt_self (by omega) (by omega))]
      exact Nat.mod_add_div n b

theorem encode_valid_digits (b : Nat) (hb : 2≤b) (n : Nat) :
    ∀ x ∈ encode b hb n, x<b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [encode]
    split
    · simp
    · rename_i h
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with e|e
      · subst x
        exact Nat.mod_lt _ (by omega)
      · exact ih (n/b) (Nat.div_lt_self (by omega) (by omega)) x e

def convert (b c : Nat) (hc : 2≤c) (ds : List Nat) : List Nat :=
  encode c hc (decode b ds)

theorem base_conversion_invariant (b c : Nat) (hc : 2≤c) (ds : List Nat) :
    decode c (convert b c hc ds)=decode b ds := encode_decode _ _ _

theorem all_bases_identity (b c : Nat) (hb : 2≤b) (hc : 2≤c) (x y : Nat) :
    decode b (encode b hb x)+decode b (encode b hb y)=
      decode c (encode c hc (x+y)) := by simp [encode_decode]

theorem terminal_representation_only :
    decode 10 [0,2,5]=520 ∧ decode 16 [8,0,2]=520 ∧
    decode 20 [0,6,1]=520 := by decide

-- The numerical closure is a consequence of a declared selection condition
-- and declared generators, not a universal theorem of bare unit distinction.
def Kgen (A : Int) := A*(A-1)
def agen (A : Int) := (A-1)^3
def pgen (A : Int) := Kgen A^2+1
def qgen (A : Int) := 2*Kgen A^2+1
def Mgen (A : Int) := (A+1)^5
def Qgen (A : Int) := agen A*(2*agen A+1)
def Rgen (A : Int) := Mgen A-Qgen A

theorem numerical_closure_from_balance (A : Int) (hA : 0<A)
    (h : A^3-(A-1)^3-1 = ((A+1)^3-A^3)-(A^3-(A-1)^3)) :
    A=3 ∧ Kgen A=6 ∧ agen A=8 ∧ pgen A=37 ∧ qgen A=73 ∧
    pgen A*qgen A=2701 ∧ Mgen A=1024 ∧ Qgen A=136 ∧ Rgen A=888 := by
  have he := (shell_balance_unique A hA).mp h
  subst A
  decide

theorem independent_dimension_and_scalar (A d P : Int) (hA : 0<A) (hd : 0<d)
    (hs : A^3-(A-1)^3-1 = ((A+1)^3-A^3)-(A^3-(A-1)^3))
    (hp : 2*P=d*(d-1)) (hbal : P=d) : A=3 ∧ d=3 :=
  ⟨(shell_balance_unique A hA).mp hs,(pair_balance_unique d P hd hp).mp hbal⟩

theorem scalar_does_not_force_dimension_countermodel :
    (3:Int)^3-(3-1)^3-1=((3+1)^3-3^3)-(3^3-(3-1)^3) ∧
    (cubeWords 4).length=16 ∧ (4:Nat)≠3 := by decide

theorem source_and_resolution_do_not_force_generator :
    evolve (fun n : Nat => n+2) 1 1=3 ∧
    evolve (fun n : Nat => n+3) 1 1=4 ∧ (4:Nat)≠3 := by decide

theorem nonminimal_polygon_countermodel :
    signedArea2 [(0,0),(1,0),(1,1),(0,1)] = 2 ∧
    ([(0,0),(1,0),(1,1),(0,1)] : List Point).length=4 := by decide

-- A projection preserves a specified quantity but need not preserve the
-- full state. The exact countermodel is imported from VesselSpatial.
theorem universal_vessel_law_not_injectivity :
    parityA≠parityB ∧ totalWeight Prod.snd parityA=totalWeight Prod.snd parityB := by decide

end ROVGRID.Vessels

namespace ROVGRID.Vessels

theorem rational_shell_balance_factor (A : Rat) :
    A^3-(A-1)^3-(((A+1)^3-A^3)-(A^3-(A-1)^3))-1=3*A*(A-3) := by grind
theorem rational_shell_balance_unique (A : Rat) (hA : 0<A) :
    A^3-(A-1)^3-1 = ((A+1)^3-A^3)-(A^3-(A-1)^3) ↔ A=3 := by
  have ident := rational_shell_balance_factor A
  constructor
  · intro h
    have hz : 3*A*(A-3)=0 := by grind
    rcases Rat.mul_eq_zero.mp hz with e|e
    · rcases Rat.mul_eq_zero.mp e with f|f <;> grind
    · grind
  · intro e
    subst A
    grind

-- The stronger, actual folded-histogram countermodel from this morning.
def foldedAlternative : List Nat := [131,203,383,414,532,408,273,139,45,64,10,4,0,1,1]
theorem folded_complete_data_countermodel :
    let m := ROVGRID.MomentCore.moment
    let F := ROVGRID.MomentCore.F1000
    let h := ROVGRID.MomentCore.histogram
    (List.range 15).map (fun k => F (m foldedAlternative k)) =
      (List.range 15).map (fun k => F (m h k)) ∧
      m foldedAlternative 0=m h 0 ∧ m foldedAlternative 1=m h 1 ∧
      m foldedAlternative 2=m h 2+1998 ∧ foldedAlternative≠h := by
  decide +kernel

end ROVGRID.Vessels
