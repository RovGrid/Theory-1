import Mathlib
import ROVGRID_MinimalKernel
import ROVGRID_BooleanDistinction
import ROVGRID_AffineCubeE8
import ROVGRID_Foundation2
import ROVGRID_SingleClosure
import ROVGRID_GeometryExtension
import ROVGRID_E8Phase
import ROVGRID_E8FoldBridge
import ROVGRID_HopfEnumeration
import ROVGRID_Hopf160Concrete
import ROVGRID_DynamicClosure
import ROVGRID_GeneticSelection
import ROVGRID_LatticeGap
import ROVGRID_RationalIntegralClosure
import ROVGRID_Alpha
import ROVGRID_IntegralCanalization

/- ROVGRID_GeometricAtlas | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_GeometricAtlas.lean | historical check 50680275161 -/
section
/-! Geometric atlas: typed source objects and exact bridge theorems.
The projections used by the renderer are not isometries or additional proofs.
The source hypotheses remain explicit; numerical equality is not an isomorphism. -/
namespace ROVGRID.GeometricAtlas

open ROVGRID.MinimalKernel
open MeasureTheory
open scoped Interval

def origin : ℤ × ℤ := (0,0)
def distinctionVertices : List (ℤ × ℤ) :=
  [origin, ((source : ℤ),0), (0,(source : ℤ)), ((source : ℤ),(source : ℤ))]

theorem first_cell :
    distinctionVertices.length = dimension ∧ dimension = 4 ∧ binary = 2 := by decide

theorem unique_source (a : ℕ) (k : ℚ) :
    ROVGRID.Foundation2.Admissible a k ↔ a=arity ∧ k=(binary : ℚ) := by
  simpa [arity, binary, source] using ROVGRID.Foundation2.admissible_iff a k

theorem source_partition :
    volume (binary : ℚ)=1024 ∧ halfShell (binary : ℚ)=136 ∧
    shell ((arity : ℚ)*(binary : ℚ))=888 := kernel_values

/-- A faithful rectangular layout of the original ten-bit states, not a
replacement of the Boolean predicate by a visually chosen region. -/
def stateXY (n : ℕ) : ℕ × ℕ := (n % 32, n / 32)

theorem stateXY_inverse (n : ℕ) :
    (stateXY n).1 + 32*(stateXY n).2 = n := by
  unfold stateXY
  omega

theorem boolean_partition :
    ROVGRID.BooleanDistinction.states.length=1024 ∧
    (ROVGRID.BooleanDistinction.states.filter ROVGRID.BooleanDistinction.distinction).length=136 ∧
    (ROVGRID.BooleanDistinction.states.filter
      (fun n => !ROVGRID.BooleanDistinction.distinction n)).length=888 :=
  ⟨ROVGRID.BooleanDistinction.state_count, ROVGRID.BooleanDistinction.support_count,
    ROVGRID.BooleanDistinction.complement_count⟩

theorem affine_root_count :
    2*8+(ROVGRID.AffineCubeE8.code.filter
      (fun x => ROVGRID.AffineCubeE8.weight x == 4)).length*2^4=240 :=
  ROVGRID.AffineCubeE8.root_count_from_weights

theorem phase_counts :
    ROVGRID.E8Phase.wReps.length*4+(3*ROVGRID.E8Phase.aReps.length)*8=888 ∧
    ROVGRID.E8Phase.wReps.length+2*(3*ROVGRID.E8Phase.aReps.length)=222 :=
  ROVGRID.E8Phase.extension_counts

theorem shell_counts :
    ROVGRID.HopfEnumeration.B3.length=1776 ∧
    ROVGRID.HopfEnumeration.X.length=888 ∧
    ROVGRID.HopfEnumeration.fibers.length=358 :=
  ⟨ROVGRID.HopfEnumeration.shell_size, ROVGRID.HopfEnumeration.projective_size,
    ROVGRID.HopfEnumeration.base_size⟩

/-- Integer four-space and its quadratic Hopf numerator. -/
def hopfXYZ (v : ROVGRID.HopfEnumeration.V) : ℤ × ℤ × ℤ :=
  let (a,b,c,d) := v
  (2*(a*c+b*d), 2*(a*d-b*c), a*a+b*b-c*c-d*d)

def norm4 (v : ROVGRID.HopfEnumeration.V) : ℤ :=
  let (a,b,c,d) := v
  a*a+b*b+c*c+d*d

theorem hopf_norm (v : ROVGRID.HopfEnumeration.V) :
    let h := hopfXYZ v
    h.1^2+h.2.1^2+h.2.2^2=(norm4 v)^2 := by
  rcases v with ⟨a,b,c,d⟩
  simp only [hopfXYZ,norm4]
  ring

theorem hopf_sector :
    ROVGRID.HopfEnumeration.sector.length=40 ∧
    ROVGRID.HopfEnumeration.rows.length=160 ∧
    ROVGRID.Hopf160Concrete.P.rank=36 :=
  ⟨ROVGRID.HopfEnumeration.sector_size, ROVGRID.HopfEnumeration.row_count,
    ROVGRID.Hopf160Concrete.rank_P⟩

def boxX (n : ℚ) : ℚ := n/2
def boxY (n : ℚ) : ℚ := ROVGRID.DynamicClosure.z n-ROVGRID.DynamicClosure.x n
def boxZ (n : ℚ) : ℚ := 2*ROVGRID.DynamicClosure.x n-n/2
def boxArea (n : ℚ) : ℚ := boxX n*boxY n+boxX n*boxZ n+boxY n*boxZ n

theorem box_balance (n : ℚ) (hn : 4 ≤ n) :
    boxArea n=ROVGRID.DynamicClosure.m n ↔ n=16 := by
  have h : boxArea n-ROVGRID.DynamicClosure.m n=ROVGRID.DynamicClosure.geom n := by
    rfl
  constructor
  · intro he
    apply (ROVGRID.DynamicClosure.unique_geometry n hn).mp
    linarith
  · intro he
    have hz := (ROVGRID.DynamicClosure.unique_geometry n hn).mpr he
    linarith

theorem box_dimensions :
    boxX 16=8 ∧ boxY 16=20 ∧ boxZ 16=26 ∧ boxArea 16=888 ∧
    4*(boxX 16+boxY 16+boxZ 16)=216 := by
  norm_num [boxX,boxY,boxZ,boxArea,ROVGRID.DynamicClosure.x,ROVGRID.DynamicClosure.z]

/-- Coordinates of the cuboid, sharing its actual dimension functions. -/
def boxVertices (n : ℚ) : List (ℚ × ℚ × ℚ) :=
  [0,boxX n].flatMap fun x =>
    [0,boxY n].flatMap fun y => [0,boxZ n].map fun z => (x,y,z)

theorem box_vertex_count (n : ℚ) : (boxVertices n).length=8 := by
  simp [boxVertices]

theorem rational_circle :
    ROVGRID.LatticeGap.Q 3 670 < Real.pi ∧
    Real.pi < ROVGRID.LatticeGap.Q 3 671 :=
  ROVGRID.LatticeGap.selected_pi

theorem rational_selection :
    ROVGRID.RationalIntegralClosure.Q 9=(14800:ℝ)/4711 :=
  ROVGRID.RationalIntegralClosure.selected_value

theorem pyramidal_lock (a : ℕ) (ha : 0 < a) :
    ((3:ℕ)^(2*a+1) < ROVGRID.PyramidalClosure.mass a ∧
      2^(2*a+1)*ROVGRID.PyramidalClosure.mass a < 7^(2*a+1)) ↔ a=3 :=
  ROVGRID.PyramidalClosure.unique_root_interval a ha

theorem fine_structure_geometry (d : ℕ) :
    2*ROVGRID.Alpha.G d=ROVGRID.Alpha.E d*(ROVGRID.Alpha.E d+1) ↔ d=4 :=
  ROVGRID.Alpha.dimension_unique d

theorem integral_geometry (m r : ℕ) (hr : 0 < r) :
    (∫ x in (2*(r:ℝ)-1)..(2*(r:ℝ)+1), 2*x^3) =
      ROVGRID.IntegralCanalization.spectralMass m ↔ m=2 ∧ r=3 :=
  ROVGRID.IntegralCanalization.integral_intersection m r hr

#print axioms first_cell
#print axioms unique_source
#print axioms source_partition
#print axioms stateXY_inverse
#print axioms boolean_partition
#print axioms affine_root_count
#print axioms phase_counts
#print axioms shell_counts
#print axioms hopf_norm
#print axioms hopf_sector
#print axioms box_balance
#print axioms box_dimensions
#print axioms box_vertex_count
#print axioms rational_circle
#print axioms rational_selection
#print axioms pyramidal_lock
#print axioms fine_structure_geometry
#print axioms integral_geometry

end ROVGRID.GeometricAtlas
end
