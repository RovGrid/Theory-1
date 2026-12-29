import NativeSelectionMaster
import NativePhysicsMaster
import E8SectionBridge
import SourceFirst
import Rigidity

/-! Native extension of the existing affine code and pair transform.
    No classification theorem, target root count or new axiom is used.
    The translation law and admissible lift/metric are explicit hypotheses
    of the reconstruction, not consequences of a bare unit. -/
namespace ROVGRID.E8LogicalReconstruction
open ROVGRID.AffineCubeE8
open ROVGRID.E8SectionBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem source_arity (A R : Int) (ha : 0 < A)
    (hp : ROVGRID.SourceFirst.twoI * R = A * (A - ROVGRID.SourceFirst.oneI))
    (hb : R = A) : A = (arity : Int) := by
  have hz := ROVGRID.SourceFirst.pair_balance_factor A R hp
  rw [hb, sub_self, mul_zero] at hz
  have h := (ROVGRID.SourceFirst.source_selection A ha).mp hz.symm
  simpa [ROVGRID.SourceFirst.threeI, ROVGRID.SourceFirst.AAA,
    ROVGRID.SourceFirst.pair, ROVGRID.SourceFirst.unit, arity] using h

def difference (w : Fin 256) (h x : Fin 8) : Nat :=
  (bit w.val (translate h x).val + bit w.val x.val) % 2

-- Finite exact certificate on the inherited code: the law selects the
-- already defined affine words, rather than postulating their membership.
theorem difference_selects_code :
    ∀ w : Fin 256, (∀ h x : Fin 8, difference w h x = difference w h 0)
      ↔ w ∈ ROVGRID.AffineCubeE8.code := by
  decide +kernel

theorem translation_preserves_affine :
    ∀ a : Fin 16, ∀ t : Fin 8, ∃ b : Fin 16,
      ∀ v : Fin 8, affine a (translate t v) = affine b v := by
  decide +kernel

theorem translation_transitive :
    ∀ i j : Fin 8, ∃ t : Fin 8, translate t i = j := by
  decide +kernel

theorem not_full_permutation_symmetry :
    (170 : Fin 256) ∈ ROVGRID.AffineCubeE8.code ∧
    (169 : Fin 256) ∉ ROVGRID.AffineCubeE8.code := by
  decide +kernel

abbrev Z8 := Fin 8 → Int

def leftBlock (z : Z8) : SectionCoordinates := ⟨z 0,z 1,z 2,z 3⟩
def rightBlock (z : Z8) : SectionCoordinates := ⟨z 4,z 5,z 6,z 7⟩
def joinBlocks (a b : SectionCoordinates) : Z8 :=
  ![a.x,a.y,a.z,a.w,b.x,b.y,b.z,b.w]

def pairMap (z : Z8) : Z8 :=
  joinBlocks (pairTransform (leftBlock z)) (pairTransform (rightBlock z))
def pairInv (z : Z8) : Z8 :=
  joinBlocks (halfTransform (leftBlock z)) (halfTransform (rightBlock z))

def pairRule (z : Z8) : Prop :=
  (z 2 + z 3) % 2 = (z 0 + z 1) % 2 ∧
  (z 4 + z 5) % 2 = (z 0 + z 1) % 2 ∧
  (z 6 + z 7) % 2 = (z 0 + z 1) % 2 ∧
  (z 0 + z 2 + z 4 + z 6) % 2 = 0

def target (z : Z8) : Prop :=
  z 1 % 2 = z 0 % 2 ∧ z 2 % 2 = z 0 % 2 ∧
  z 3 % 2 = z 0 % 2 ∧ z 4 % 2 = z 0 % 2 ∧
  z 5 % 2 = z 0 % 2 ∧ z 6 % 2 = z 0 % 2 ∧
  z 7 % 2 = z 0 % 2 ∧
  (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 + z 7) % 4 = 0

def wordCoords (w : Fin 256) : Z8 := fun i => (bit w.val i.val : Int)

theorem word_rule : ∀ w : Fin 256, pairRule (wordCoords w) ↔
    w ∈ ROVGRID.AffineCubeE8.code := by
  unfold pairRule
  decide +kernel

theorem word_coord_reduced : ∀ w : Fin 256, ∀ i : Fin 8,
    wordCoords w i % 2 = wordCoords w i := by
  decide +kernel

-- Every integral tuple has its unique eight-bit readout in the inherited
-- address format. This construction contains no code-membership assumption.
theorem residue_exists (z : Z8) : ∃ w : Fin 256, ∀ i : Fin 8,
    z i % 2 = wordCoords w i := by
  let n : Int := z 0 % 2 + 2*(z 1 % 2) + 4*(z 2 % 2) +
    8*(z 3 % 2) + 16*(z 4 % 2) + 32*(z 5 % 2) +
    64*(z 6 % 2) + 128*(z 7 % 2)
  have hn0 : 0 ≤ n := by dsimp [n]; omega
  have hn1 : n < 256 := by dsimp [n]; omega
  let w : Fin 256 := ⟨n.toNat, by omega⟩
  refine ⟨w, ?_⟩
  intro i
  fin_cases i <;> norm_num [wordCoords, bit, w] <;> dsimp [n] <;> omega

theorem rule_residue (z w : Z8) (h : ∀ i, z i % 2 = w i % 2) :
    pairRule z ↔ pairRule w := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  unfold pairRule
  constructor <;> rintro ⟨a,b,c,d⟩ <;> refine ⟨?_,?_,?_,?_⟩ <;> omega

def integerLift (z : Z8) : Prop :=
  ∃ w ∈ ROVGRID.AffineCubeE8.code, ∀ i : Fin 8, z i % 2 = wordCoords w i

theorem lift_iff_rule (z : Z8) : integerLift z ↔ pairRule z := by
  constructor
  · rintro ⟨w,hw,hr⟩
    exact (rule_residue z (wordCoords w)
      (fun i => (hr i).trans (word_coord_reduced w i).symm)).mpr
      ((word_rule w).mpr hw)
  · intro hz
    obtain ⟨w,hr⟩ := residue_exists z
    refine ⟨w,(word_rule w).mp ((rule_residue z (wordCoords w)
      (fun i => (hr i).trans (word_coord_reduced w i).symm)).mp hz),hr⟩

theorem inverse_left (z : Z8) : pairInv (pairMap z) = z := by
  funext i
  fin_cases i <;> norm_num [pairInv,pairMap,joinBlocks,leftBlock,rightBlock,
    halfTransform,pairTransform,binary,arity,source] <;> omega

theorem target_iff_rule (z : Z8) : target (pairMap z) ↔ pairRule z := by
  norm_num [target,pairRule,pairMap,joinBlocks,leftBlock,rightBlock,pairTransform]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · rintro ⟨a,b,c,d⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem inverse_right (w : Z8) (h : target w) : pairMap (pairInv w) = w := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,hs⟩
  funext i
  fin_cases i <;> norm_num [pairInv,pairMap,joinBlocks,leftBlock,rightBlock,
    halfTransform,pairTransform,binary,arity,source] <;> omega

theorem exact_integer_image (w : Z8) : target w ↔
    ∃ z : Z8, integerLift z ∧ pairMap z = w := by
  constructor
  · intro hw
    have he := inverse_right w hw
    refine ⟨pairInv w,(lift_iff_rule _).mpr ((target_iff_rule _).mp ?_),he⟩
    rwa [he]
  · rintro ⟨z,hz,rfl⟩
    exact (target_iff_rule z).mpr ((lift_iff_rule z).mp hz)

def square (z : Z8) : Int :=
  squareNorm (leftBlock z) + squareNorm (rightBlock z)

theorem norm_transport (z : Z8) : square (pairMap z) = 2 * square z := by
  simp [square,pairMap,joinBlocks,leftBlock,rightBlock,pairTransform,squareNorm]
  <;> ring

theorem sign_residue (a : Int) : (-a) % 2 = a % 2 := by omega

def sign (k i : Fin 8) : Rat := if k = i then -1 else 1

-- Entrywise Gram invariance under sign changes and the actual transitive
-- address translations. No assumption of arbitrary coordinate permutation.
theorem metric_uniform (G : Matrix (Fin 8) (Fin 8) Rat)
    (hs : ∀ k i j, G i j = sign k i * sign k j * G i j)
    (ht : ∀ t i j, G (translate t i) (translate t j) = G i j) :
    ∀ i j, G i j = if i = j then G 0 0 else 0 := by
  intro i j
  by_cases h : i = j
  · subst j
    obtain ⟨t,ht0⟩ := translation_transitive 0 i
    have hh := ht t 0 0
    simpa [ht0] using hh
  · have hh := hs i i j
    simp [sign,h] at hh
    rw [if_neg h]
    linarith

#print axioms source_arity
#print axioms difference_selects_code
#print axioms translation_preserves_affine
#print axioms translation_transitive
#print axioms not_full_permutation_symmetry
#print axioms word_rule
#print axioms word_coord_reduced
#print axioms residue_exists
#print axioms rule_residue
#print axioms lift_iff_rule
#print axioms inverse_left
#print axioms target_iff_rule
#print axioms inverse_right
#print axioms exact_integer_image
#print axioms norm_transport
#print axioms sign_residue
#print axioms metric_uniform
end ROVGRID.E8LogicalReconstruction
