import Std
namespace ROVGRID.HexOverlap

def hex (a : Int) (p : Int × Int) : Prop :=
  -a ≤ p.1 ∧ p.1 ≤ a ∧ -a ≤ p.2 ∧ p.2 ≤ a ∧
  -a ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ a

def overlap (a : Nat) (p : Int × Int) : Prop :=
  hex a p ∧ hex a (p.1 - a, p.2)

theorem overlap_iff (a : Nat) (x y : Int) :
    overlap a (x,y) ↔ 0 ≤ x ∧ x ≤ a ∧ 0 ≤ x+y ∧ x+y ≤ a := by
  simp only [overlap, hex]
  omega

-- Euclidean squared metric of a triangular lattice with 60-degree basis.
def metricSq (p q : Int × Int) : Int :=
  let x := p.1-q.1
  let y := p.2-q.2
  x*x + x*y + y*y

theorem two_equilateral (a : Int) :
    metricSq (0,0) (a,0) = a*a ∧
    metricSq (0,0) (0,a) = a*a ∧
    metricSq (a,0) (0,a) = a*a ∧
    metricSq (0,0) (a,-a) = a*a ∧
    metricSq (a,0) (a,-a) = a*a := by
  simp [metricSq, Int.neg_mul, Int.mul_neg]
  omega

theorem overlap_corners (a : Nat) :
    overlap a (0,0) ∧ overlap a (a,0) ∧
    overlap a (0,a) ∧ overlap a (a,-(a : Int)) := by
  simp only [overlap_iff]
  omega

def Points (a : Nat) := {p : Int × Int // overlap a p}
def Grid (a : Nat) := Fin (a+1) × Fin (a+1)
abbrev Address (a : Nat) := Fin ((a+1)*(a+1))

def encode (a : Nat) (p : Points a) : Grid a := by
  have h := (overlap_iff a p.val.1 p.val.2).mp p.property
  exact (⟨p.val.1.toNat, by omega⟩, ⟨(p.val.1+p.val.2).toNat, by omega⟩)

def decode (a : Nat) (p : Grid a) : Points a :=
  ⟨(p.1.val, (p.2.val : Int) - p.1.val), (overlap_iff a _ _).mpr (by
    have h := p.1.isLt
    have h' := p.2.isLt
    omega)⟩

theorem decode_encode (a : Nat) (p : Points a) :
    decode a (encode a p) = p := by
  have h := (overlap_iff a p.val.1 p.val.2).mp p.property
  apply Subtype.ext
  apply Prod.ext
  · simp [decode, encode, Int.toNat_of_nonneg h.1]
  · simp [decode, encode,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2.2.1] <;> omega

theorem encode_decode (a : Nat) (p : Grid a) :
    encode a (decode a p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> simp [encode,decode] <;> omega

def flatten (a : Nat) (p : Grid a) : Address a :=
  ⟨p.2.val + (a+1)*p.1.val, by
    have h := p.1.isLt
    have h' := p.2.isLt
    have hm := Nat.mul_le_mul_left (a+1) (show p.1.val + 1 ≤ a+1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega⟩

def unflatten (a : Nat) (p : Address a) : Grid a :=
  (⟨p.val / (a+1), (Nat.div_lt_iff_lt_mul (by omega)).mpr p.isLt⟩,
   ⟨p.val % (a+1), Nat.mod_lt _ (by omega)⟩)

theorem unflatten_flatten (a : Nat) (p : Grid a) :
    unflatten a (flatten a p) = p := by
  apply Prod.ext <;> apply Fin.ext
  · simp [unflatten, flatten, Nat.add_mul_div_left _ _ (by omega : 0 < a+1),
          Nat.div_eq_of_lt p.2.isLt]
  · simp [unflatten, flatten, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]

theorem flatten_unflatten (a : Nat) (p : Address a) :
    flatten a (unflatten a p) = p := by
  apply Fin.ext
  exact Nat.mod_add_div p.val (a+1)

def index (a : Nat) (p : Points a) : Address a := flatten a (encode a p)
def point (a : Nat) (i : Address a) : Points a := decode a (unflatten a i)

theorem point_index (a : Nat) (p : Points a) : point a (index a p) = p := by
  simp only [point, index, unflatten_flatten, decode_encode]

theorem index_point (a : Nat) (i : Address a) : index a (point a i) = i := by
  simp only [point, index, encode_decode, flatten_unflatten]

-- The cardinality certificate is an explicit enumeration without repetition.
def enumeration (a : Nat) : List (Points a) := List.ofFn (point a)

theorem enumeration_length (a : Nat) :
    (enumeration a).length = (a+1)*(a+1) := List.length_ofFn

theorem enumeration_complete (a : Nat) (p : Points a) : p ∈ enumeration a := by
  rw [enumeration, List.mem_ofFn]
  exact ⟨index a p, point_index a p⟩

theorem point_injective (a : Nat) (i j : Address a) (h : point a i = point a j) : i = j := by
  have h' := congrArg (index a) h
  simpa only [index_point] using h'

-- Row description of the two half-hexagons.
theorem positive_row (a : Nat) (x y : Int) (hx : 0 ≤ x) :
    hex a (x,y) ↔ x ≤ a ∧ -(a : Int) ≤ y ∧ y ≤ a-x := by
  simp only [hex]
  omega

theorem negative_row (a : Nat) (x y : Int) (hx : x ≤ 0) :
    hex a (x,y) ↔ -(a : Int) ≤ x ∧ -(a : Int)-x ≤ y ∧ y ≤ a := by
  simp only [hex]
  omega

def sideRows (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sideRows a n + (2*a+1-(n+1))

theorem sideRows_sum (a n : Nat) (h : n ≤ a) :
    2*sideRows a n + n*(n+1) = 2*n*(2*a+1) := by
  induction n with
  | zero => simp [sideRows]
  | succ n ih =>
    have ih' := ih (by omega)
    simp only [sideRows]
    rw [Nat.succ_mul, Nat.mul_add, Nat.mul_one] at ih'
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc] at *
    omega

-- Moving the second center is an essential hypothesis.
theorem coincident_countermodel (a : Nat) (ha : 0 < a) :
    hex a (-(a : Int),0) ∧ ¬ overlap a (-(a : Int),0) := by
  constructor
  · simp only [hex]
    omega
  · rw [overlap_iff]
    omega

def hexCount (a : Nat) := 3*a*(a+1)+1
theorem hex_rows_count (a : Nat) :
    2*sideRows a a + (2*a+1) = hexCount a := by
  have h := sideRows_sum a a (by omega)
  simp only [hexCount,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  rw [← Nat.mul_assoc a 2 a, Nat.mul_comm a 2, Nat.mul_assoc 2 a a] at h
  omega

def commonCount (a : Nat) := (a+1)*(a+1)
def unionCount (a : Nat) := 2*hexCount a - commonCount a

theorem union_formula (a : Nat) : unionCount a = 5*a*a+4*a+1 := by
  simp only [unionCount,hexCount,commonCount,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc]
  omega

theorem selected_counts :
    hexCount 3 = 37 ∧ commonCount 3 = 16 ∧ unionCount 3 = 58 ∧
    commonCount 3*(commonCount 3+1)/2 = 136 ∧
    4*commonCount 3*commonCount 3 = 1024 ∧
    4*commonCount 3*commonCount 3-commonCount 3*(commonCount 3+1)/2 = 888 := by decide

#print axioms overlap_iff
#print axioms two_equilateral
#print axioms overlap_corners
#print axioms decode_encode
#print axioms encode_decode
#print axioms unflatten_flatten
#print axioms flatten_unflatten
#print axioms point_index
#print axioms index_point
#print axioms enumeration_length
#print axioms enumeration_complete
#print axioms point_injective
#print axioms positive_row
#print axioms negative_row
#print axioms sideRows_sum
#print axioms coincident_countermodel
#print axioms hex_rows_count
#print axioms union_formula
#print axioms selected_counts
end ROVGRID.HexOverlap
