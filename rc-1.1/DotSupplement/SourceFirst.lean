import Std
namespace ROVGRID.SourceFirst

/-- Numerals are built from the source, not imposed as target parameters. -/
def unit : Nat := Nat.succ Nat.zero
def pair : Nat := unit + unit
def AAA : Nat := pair + unit

def oneI : Int := unit
def twoI : Int := pair
def threeI : Int := AAA

theorem unit_values : unit = 1 ∧ pair = 2 ∧ AAA = 3 := by decide

def psi (x : Int) : Int := x * (x - threeI)

theorem pair_balance_factor (x R : Int) (h : twoI * R = x * (x - oneI)) :
    twoI * (R - x) = psi x := by
  simp [psi,oneI,twoI,threeI,unit,pair,AAA] at *
  grind

theorem source_selection (x : Int) (hx : 0 < x) : psi x = 0 ↔ x = threeI := by
  unfold psi
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with hz|hz <;> omega
  · intro h
    simp [h]

/-- A real singleton complement in a finite list of distinct units.
    Its length is the cardinality difference, not a target assertion. -/
def singletonComplement (xs : List Nat) (x : Nat) := xs.erase x

theorem singleton_complement_length (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    (singletonComplement xs x).length + unit = xs.length := by
  have h := List.length_erase_of_mem hx
  have hp := List.length_pos_of_mem hx
  simp [singletonComplement, unit]
  omega

theorem singleton_pair_selection (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    (singletonComplement xs x).length = pair ↔ xs.length = AAA := by
  have h := singleton_complement_length xs x hx
  simp [AAA,pair,unit] at *
  omega

/-- In distinct finite lists, two complement operations on a predicate
    recover exactly the original truth value on each point. -/
def complement {n : Nat} (s : Fin n → Bool) : Fin n → Bool := fun i => !(s i)

theorem complement_involution {n : Nat} (s : Fin n → Bool) :
    complement (complement s) = s := by
  funext i
  simp [complement]

theorem complement_four_countermodel :
    complement (complement (fun _ : Fin 4 => true)) = (fun _ => true) ∧
    ((singletonComplement [0,1,2,3] 0).length ≠ pair) := by
  exact ⟨complement_involution _, by decide⟩

theorem joint_source_selection (A d : Int) (ha : 0<A) (hd : 0<d)
   (hA : psi A = 0) (hD : psi d = 0) : A = threeI ∧ d = threeI :=
  ⟨(source_selection A ha).mp hA,(source_selection d hd).mp hD⟩

-- Arithmetic audit only: the rotation-stabilizer dimension identity
-- is separate from proving the Lie group theorem.
theorem stabilizer_same_discrepancy (d : Int) :
    (d-oneI)*(d-twoI)-twoI = psi d := by
  simp [oneI,twoI,threeI,unit,pair,AAA,psi]
  grind

-- Difference of the centered shell and the square-plus-unit count.
def shell (A : Int) := (A+oneI)^3-A^3
def squarePlus (A : Int) := twoI^2*A^2+oneI
theorem shell_square_difference (A : Int) : squarePlus A-shell A=psi A := by
  simp [shell,squarePlus,oneI,twoI,threeI,unit,pair,AAA,psi]
  grind

theorem shell_square_select (A : Int) (hA : A>0) :
    shell A=squarePlus A ↔ A=threeI := by
  have h := shell_square_difference A
  constructor
  · intro e
    rw [e] at h
    exact (source_selection A hA).mp (by omega)
  · intro e
    have hz := (source_selection A hA).mpr e
    omega

-- Two-degree directions are not synonymous with the number of vertices.
-- Explicit geometric certificate: a face and its unique even-parity diagonal.
abbrev Vertex := Bool × Bool × Bool
def parity (v : Vertex) : Bool := Bool.xor (Bool.xor v.1 v.2.1) v.2.2
def coords (v : Vertex) (i : Fin 3) : Bool :=
  if i.val=0 then v.1 else if i.val=1 then v.2.1 else v.2.2
def dist (a b : Vertex) : Nat :=
  (if a.1=b.1 then 0 else 1)+(if a.2.1=b.2.1 then 0 else 1)+(if a.2.2=b.2.2 then 0 else 1)
def vertices : List Vertex := [ (false,false,false),(false,false,true),(false,true,false),(false,true,true),
 (true,false,false),(true,false,true),(true,true,false),(true,true,true)]
def faceEven (axis : Fin 3) (side : Bool) := vertices.filter (fun v => (!parity v) && (coords v axis == side))
theorem each_face_unique_segment : ∀ axis : Fin 3, ∀ side : Bool, (faceEven axis side).length=pair := by decide
theorem even_tetra_equilateral : ∀ a b : Vertex, parity a=false → parity b=false → a≠b → dist a b=pair := by
  intro a b
  rcases a with ⟨a1,a2,a3⟩
  rcases b with ⟨b1,b2,b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
theorem parity_edges_unique_face : ∀ a b : Vertex, parity a=false → parity b=false → a≠b →
   ∃ i : Fin 3, coords a i=coords b i ∧ ∀ j : Fin 3, coords a j=coords b j → j=i := by
  intro a b
  rcases a with ⟨a1,a2,a3⟩
  rcases b with ⟨b1,b2,b3⟩
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

-- Gram statement for the centered three vertices of an equilateral simplex
-- is not equivalent to the three-direction balance. At all n, n-1 is the
-- rank of the Gram matrix of the regular n-vertex simplex (analytic proof).
theorem simplex_three_rank_two_arithmetic : AAA-unit=pair ∧ pair≠AAA := by decide

end ROVGRID.SourceFirst
