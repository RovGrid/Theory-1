import Mathlib
import ROVGRID_AffineCubeE8
import ROVGRID_ParityLock

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/E8SectionBridge.lean -/
section
/-! ROVGRID 1.2: derive coordinate sections from the existing affine code.
No new numerical target is used in the definitions. The original affine
module provides source, arity, binary, mask and weight. This module does
not assume a new shell balance or assert that the sections are unique. -/
namespace ROVGRID.E8SectionBridge
open ROVGRID.AffineCubeE8
open BigOperators

-- These are definitionally equal to the inherited finite types.
-- Literal indices allow Lean instance synthesis; source_sizes checks the equality.

abbrev Vertex := Fin 8
abbrev Coeff := Fin 16
abbrev Word := Fin 256

def fullWeight : Nat := Fintype.card Vertex
def sectionRank : Nat := binary ^ (arity - source)
def support (c : Word) : Finset Vertex :=
  Finset.univ.filter (fun v => bit c.val v.val = source)

def properWord (c : Word) : Prop :=
  c ∈ ROVGRID.AffineCubeE8.code ∧ weight c ≠ 0 ∧ weight c ≠ fullWeight

instance (c : Word) : Decidable (properWord c) := by
  unfold properWord
  infer_instance

def supports : Finset (Finset Vertex) :=
  ((Finset.univ : Finset Coeff).filter
    (fun a => properWord (mask a))).image (fun a => support (mask a))

-- Inherited source identities, not new axioms.
theorem source_sizes :
    Fintype.card Vertex = binary ^ arity ∧
    Fintype.card Coeff = binary ^ (arity + source) := by
  decide

theorem section_rank_from_source :
    sectionRank = arity + source := by
  decide +kernel

theorem support_weight (c : Word) : (support c).card = weight c := by
  revert c
  decide +kernel

theorem proper_word_weight (c : Word) (hc : properWord c) :
    weight c = sectionRank := by
  revert c
  decide +kernel

theorem support_rank (c : Word) (hc : properWord c) :
    (support c).card = sectionRank := by
  rw [support_weight]
  exact proper_word_weight c hc

-- Equivalent finite certificate indexed by the original affine coefficients.
theorem restricted_affine (a b : Coeff)
    (ha : properWord (mask a))
    (hs : support (mask b) ⊆ support (mask a)) :
    (mask b).val = 0 ∨ mask b = mask a := by
  revert a b
  decide +kernel

-- Among affine codewords supported in a proper affine hyperplane,
-- only the zero word and the defining word can occur.
theorem restricted_code (c x : Word)
    (hc : properWord c) (hx : x ∈ ROVGRID.AffineCubeE8.code)
    (hs : support x ⊆ support c) :
    x.val = 0 ∨ x = c := by
  have hc_mem := hc.1
  unfold ROVGRID.AffineCubeE8.code at hc_mem hx
  obtain ⟨a, _, ha⟩ := List.mem_map.mp hc_mem
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hx
  subst c
  subst x
  exact restricted_affine a b hc hs

-- The complement of a proper support is again a proper support.
theorem complement_exists (s : Finset Vertex) (hs : s ∈ supports) :
    ∃ t ∈ supports, s ∩ t = ∅ ∧ s ∪ t = Finset.univ := by
  unfold supports at hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  have h := (Finset.mem_filter.mp ha).2
  have cert : ∀ a : Coeff, properWord (mask a) →
      ∃ b : Coeff, properWord (mask b) ∧
        support (mask a) ∩ support (mask b) = ∅ ∧
        support (mask a) ∪ support (mask b) = Finset.univ := by
    decide +kernel
  obtain ⟨b, hb, hi, hu⟩ := cert a h
  exact ⟨support (mask b), Finset.mem_image.mpr
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩, hi, hu⟩

-- Count proper supports from the cardinality of affine coefficients,
-- subtracting the constant words rather than supplying the answer.
theorem supports_count :
    supports.card = Fintype.card Coeff - binary := by
  decide +kernel

theorem pair_intersections (a b : Coeff)
    (ha : properWord (mask a)) (hb : properWord (mask b)) :
    (support (mask a) ∩ support (mask b)).card = 0 ∨
    (support (mask a) ∩ support (mask b)).card = sectionRank / binary ∨
    (support (mask a) ∩ support (mask b)).card = sectionRank := by
  revert a b
  decide +kernel

-- A translation of the affine cube exchanges each proper hyperplane
-- with its complement. Thus no individual section is preferred by
-- translation symmetry alone.
def translate (t v : Vertex) : Vertex :=
  ⟨(Nat.xor t.val v.val) % (binary ^ arity),
    Nat.mod_lt _ (by decide)⟩

theorem translation_exchanges (a : Coeff)
    (ha : properWord (mask a)) :
    ∃ t : Vertex,
      (support (mask a)).image (translate t) =
        Finset.univ \ support (mask a) := by
  revert a
  decide +kernel

-- Explicit scaled isometry on the integral coordinate section.
-- For parity-compatible coordinates, halving F gives D4 coordinates.
structure SectionCoordinates where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  deriving DecidableEq

def squareNorm (v : SectionCoordinates) : ℤ :=
  v.x * v.x + v.y * v.y + v.z * v.z + v.w * v.w

def pairTransform (v : SectionCoordinates) : SectionCoordinates :=
  ⟨v.x + v.y, v.x - v.y, v.z + v.w, v.z - v.w⟩

def sectionParity (v : SectionCoordinates) : Prop :=
  v.x % (binary : ℤ) = v.y % (binary : ℤ) ∧
  v.x % (binary : ℤ) = v.z % (binary : ℤ) ∧
  v.x % (binary : ℤ) = v.w % (binary : ℤ)

def evenSum (v : SectionCoordinates) : Prop :=
  (v.x + v.y + v.z + v.w) % (binary : ℤ) = 0

def halfTransform (v : SectionCoordinates) : SectionCoordinates :=
  let u := pairTransform v
  ⟨u.x / (binary : ℤ), u.y / (binary : ℤ),
    u.z / (binary : ℤ), u.w / (binary : ℤ)⟩

theorem pairTransform_norm (v : SectionCoordinates) :
    squareNorm (pairTransform v) = (binary : ℤ) * squareNorm v := by
  rcases v with ⟨a,b,c,d⟩
  norm_num [squareNorm, pairTransform, binary, arity, source]; ring

theorem half_left_inverse (v : SectionCoordinates) (h : sectionParity v) :
    pairTransform (halfTransform v) = v := by
  rcases v with ⟨a,b,c,d⟩
  norm_num [sectionParity, binary, arity, source] at h
  rcases h with ⟨h₁,h₂,h₃⟩
  have ha : (a+b)/2 + (a-b)/2 = a := by omega
  have hb : (a+b)/2 - (a-b)/2 = b := by omega
  have hc : (c+d)/2 + (c-d)/2 = c := by omega
  have hd : (c+d)/2 - (c-d)/2 = d := by omega
  simp [halfTransform, pairTransform, binary, arity, source, ha, hb, hc, hd]

theorem half_evenSum (v : SectionCoordinates) (h : sectionParity v) :
    evenSum (halfTransform v) := by
  rcases v with ⟨a,b,c,d⟩
  norm_num [sectionParity, evenSum, halfTransform, pairTransform,
    binary, arity, source] at *; omega

theorem evenSum_to_section (v : SectionCoordinates) (h : evenSum v) :
    sectionParity (pairTransform v) := by
  rcases v with ⟨a,b,c,d⟩
  norm_num [sectionParity, evenSum, pairTransform, binary, arity, source] at *; omega

theorem half_right_inverse (v : SectionCoordinates) :
    halfTransform (pairTransform v) = v := by
  rcases v with ⟨a,b,c,d⟩
  simp [halfTransform, pairTransform, binary, arity, source]
  omega

-- A partition derived from the source rank, without introducing a target
-- constant in these definitions. This is a chosen pointed product model;
-- it is not a proof that this particular extension is forced by E8.
def quotientSize : Nat := binary ^ fullWeight
def gateSize : Nat := arity + source
def ambientSize : Nat := gateSize * quotientSize

def geometricGate (x : Nat) : Bool :=
  decide (x / quotientSize = 0 ∧
    ROVGRID.ParityLock.gramQ (x % quotientSize) = 0)

theorem gate_matches_source (x : Nat) :
    geometricGate x = ROVGRID.ParityLock.gated ROVGRID.ParityLock.gramQ x := by
  rfl

theorem quotient_size_matches_source :
    quotientSize = ROVGRID.ParityLock.points.length := by
  decide +kernel

-- Explicitly named output evaluations: the numerical values below are
-- conclusions, not inputs to the model definitions.
theorem section_results : sectionRank = 4 ∧ supports.card = 14 := by
  decide +kernel

theorem ambient_results : quotientSize = 256 ∧ gateSize = 4 ∧ ambientSize = 1024 := by
  decide +kernel

theorem geometric_partition :
    ((List.range ambientSize).filter geometricGate).length = 136 ∧
    ((List.range ambientSize).filter (fun x => !geometricGate x)).length = 888 := by
  exact ROVGRID.ParityLock.gram_partition

#print axioms restricted_code
#print axioms complement_exists
#print axioms pair_intersections
#print axioms translation_exchanges
#print axioms pairTransform_norm
#print axioms half_left_inverse
#print axioms half_evenSum
#print axioms evenSum_to_section
#print axioms half_right_inverse
#print axioms geometric_partition
end ROVGRID.E8SectionBridge
end
