import ROVGRID_GeometryExtension
import ROVGRID_GenesisGeometry

/- ROVGRID_GenesisDNA | Lab | a3be82be248b937b1d915fc4948cf07b28b7a508 | ROVGRID_GenesisDNA.lean | historical check 50660816358 -/
section
namespace ROVGRID.GenesisDNA
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- A=0, C=1, G=2, T=3; the involution models A/T and C/G.
abbrev Base := Fin 4
abbrev Position := Fin 3
abbrev Pair := Base × Base
abbrev Word4 := Pair × Pair
abbrev Word5 := Word4 × Base
abbrev Codon := Base × Base × Base

def complement (b : Base) : Base :=
  ⟨3 - b.val, by have h := b.isLt; omega⟩

theorem complement_involutive (b : Base) :
    complement (complement b) = b := by
  apply Fin.ext
  change 3 - (3 - b.val) = b.val
  have h := b.isLt
  omega

theorem complement_no_fixed (b : Base) : complement b ≠ b := by
  intro h
  have hv := congrArg Fin.val h
  change 3 - b.val = b.val at hv
  have hb := b.isLt
  omega

def rcPair (p : Pair) : Pair :=
  (complement p.2, complement p.1)

theorem rcPair_involutive (p : Pair) : rcPair (rcPair p) = p := by
  rcases p with ⟨a,b⟩
  simp [rcPair, complement_involutive]

def rcWord (w : Word4) : Word4 := (rcPair w.2, rcPair w.1)

theorem rcWord_involutive (w : Word4) : rcWord (rcWord w) = w := by
  rcases w with ⟨a,b⟩
  simp [rcWord, rcPair_involutive]

-- Base-four encoding of two-base blocks into the existing Fin 16 grid.
def pairCode (p : Pair) : Fin 16 :=
  ⟨4*p.1.val + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega⟩

theorem pairCode_injective : Function.Injective pairCode := by
  intro p q h
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  have hv := congrArg Fin.val h
  change 4*a.val+b.val = 4*c.val+d.val at hv
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  apply Prod.ext
  · apply Fin.ext
    change a.val = c.val
    omega
  · apply Fin.ext
    change b.val = d.val
    omega

theorem pairCode_surjective : Function.Surjective pairCode := by
  intro i
  have hi := i.isLt
  refine ⟨(⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩), ?_⟩
  apply Fin.ext
  change 4*(i.val / 4) + i.val % 4 = i.val
  omega

-- Conjugacy: reverse-complement is exactly coordinate exchange after relabeling.
def key (w : Word4) : Fin 16 × Fin 16 :=
  (pairCode w.1, pairCode (rcPair w.2))

theorem key_rc (w : Word4) :
    key (rcWord w) = ((key w).2, (key w).1) := by
  simp [key, rcWord, rcPair_involutive]

theorem key_injective : Function.Injective key := by
  intro x y h
  have ha := pairCode_injective (congrArg Prod.fst h)
  have hb := pairCode_injective (congrArg Prod.snd h)
  have hc : x.2 = y.2 := by
    have hh := congrArg rcPair hb
    simpa only [rcPair_involutive] using hh
  exact Prod.ext ha hc

theorem key_surjective : Function.Surjective key := by
  intro p
  obtain ⟨a,ha⟩ := pairCode_surjective p.1
  obtain ⟨b,hb⟩ := pairCode_surjective p.2
  refine ⟨(a,rcPair b), ?_⟩
  simp [key, rcPair_involutive, ha, hb]

def canonical (w : Word4) : Fin 16 × Fin 16 :=
  (min (key w).1 (key w).2, max (key w).1 (key w).2)

theorem canonical_rc (w : Word4) : canonical (rcWord w) = canonical w := by
  unfold canonical
  rw [key_rc]
  exact Prod.ext (min_comm _ _) (max_comm _ _)

theorem canonical_mem (w : Word4) :
    canonical w ∈ ROVGRID.GeometryExtension.representatives := by
  simp only [canonical, ROVGRID.GeometryExtension.representatives,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact le_trans (min_le_left _ _) (le_max_left _ _)

theorem canonical_surj (p : Fin 16 × Fin 16)
    (hp : p ∈ ROVGRID.GeometryExtension.representatives) :
    ∃ w : Word4, canonical w = p := by
  have h : p.1 ≤ p.2 := by simpa [ROVGRID.GeometryExtension.representatives] using hp
  obtain ⟨w,hw⟩ := key_surjective p
  refine ⟨w, ?_⟩
  simp [canonical, hw, min_eq_left h, max_eq_right h]

theorem canonical_complete (x y : Word4) :
    canonical x = canonical y ↔ x = y ∨ x = rcWord y := by
  constructor
  · intro h
    have hs := congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    change min (key x).1 (key x).2 = min (key y).1 (key y).2 at hs
    change max (key x).1 (key x).2 = max (key y).1 (key y).2 at ht
    by_cases hx : (key x).1 ≤ (key x).2
    · by_cases hy : (key y).1 ≤ (key y).2
      · left
        apply key_injective
        exact Prod.ext (by simpa [min_eq_left hx, min_eq_left hy] using hs)
          (by simpa [max_eq_right hx, max_eq_right hy] using ht)
      · right
        apply key_injective
        rw [key_rc]
        have hy' := le_of_not_ge hy
        exact Prod.ext (by simpa [min_eq_left hx, min_eq_right hy'] using hs)
          (by simpa [max_eq_right hx, max_eq_left hy'] using ht)
    · have hx' := le_of_not_ge hx
      by_cases hy : (key y).1 ≤ (key y).2
      · right
        apply key_injective
        rw [key_rc]
        exact Prod.ext (by simpa [max_eq_left hx', max_eq_right hy] using ht)
          (by simpa [min_eq_right hx', min_eq_left hy] using hs)
      · left
        apply key_injective
        have hy' := le_of_not_ge hy
        exact Prod.ext (by simpa [max_eq_left hx', max_eq_left hy'] using ht)
          (by simpa [min_eq_right hx', min_eq_right hy'] using hs)
  · rintro (rfl | h)
    · rfl
    · rw [h, canonical_rc]

def fixedWords : Finset Word4 :=
  Finset.univ.filter (fun w => rcWord w = w)

theorem fixed_card : fixedWords.card = 16 := by decide

theorem word5_card : Fintype.card Word5 = 1024 := by
  norm_num [Word5, Word4, Pair, Base, Fintype.card_prod]

theorem orbit_representative_card :
    ROVGRID.GeometryExtension.representatives.card = 136 :=
  ROVGRID.GeometryExtension.representative_card

theorem dna_residual :
    Fintype.card Word5 - ROVGRID.GeometryExtension.representatives.card = 888 := by
  rw [word5_card, orbit_representative_card]

-- A label describes a position and a pair of distinct bases, not a
-- particular codon. Unoriented pairs are represented by a < b.
abbrev MutationLabel := Position × Base × Base
def unorderedLabels : Finset MutationLabel :=
  Finset.univ.filter (fun p => p.2.1 < p.2.2)
def directedLabels : Finset MutationLabel :=
  Finset.univ.filter (fun p => p.2.1 ≠ p.2.2)

theorem unordered_card : unorderedLabels.card = 18 := by decide
theorem directed_card : directedLabels.card = 36 := by decide

def siteChoices (b : Base) : Finset Base :=
  Finset.univ.filter (fun c => c ≠ b)

theorem site_choices_card (b : Base) : (siteChoices b).card = 3 := by
  fin_cases b <;> decide

theorem codon_card : Fintype.card Codon = 64 := by
  norm_num [Codon, Base, Fintype.card_prod]

def hamming (x y : Codon) : ℕ :=
  (if x.1 = y.1 then 0 else 1) +
  (if x.2.1 = y.2.1 then 0 else 1) +
  (if x.2.2 = y.2.2 then 0 else 1)

def neighbors (x : Codon) : Finset Codon :=
  Finset.univ.filter (fun y => hamming x y = 1)

theorem neighbor_card (x : Codon) : (neighbors x).card = 9 := by
  rcases x with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

-- The cross and substitution spaces have equal sizes under these definitions;
-- equality of cardinality is not a biochemical or spatial mechanism.
theorem cross_dna_bridge :
    Fintype.card (ROVGRID.GenesisGeometry.AxisCross 3) = 1 + unorderedLabels.card ∧
    Fintype.card (ROVGRID.GenesisGeometry.AxisCross 6) = 1 + directedLabels.card ∧
    Fintype.card (ROVGRID.GenesisGeometry.AxisCross 12) = 1 + 2*directedLabels.card := by
  norm_num [ROVGRID.GenesisGeometry.cross_card, unordered_card, directed_card]

theorem combined_closure :
    (1 + directedLabels.card) * (1 + 2*directedLabels.card) =
      (1 + directedLabels.card) + 3 *
        (Fintype.card Word5 - ROVGRID.GeometryExtension.representatives.card) ∧
    (1 + directedLabels.card) * (1 + 2*directedLabels.card) = 2701 := by
  rw [dna_residual, directed_card]
  norm_num

#print axioms complement_involutive
#print axioms key_rc
#print axioms canonical_complete
#print axioms canonical_surj
#print axioms fixed_card
#print axioms dna_residual
#print axioms neighbor_card
#print axioms cross_dna_bridge
#print axioms combined_closure
end ROVGRID.GenesisDNA
end
