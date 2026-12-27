import ROVGRID_ParityLock

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/GlueBridge.lean -/
section
/-! ROVGRID 1.2: finite glue certificate for complementary affine cuts.
This module imports the original code and Gram form. It does not assert a
canonical identification with a lattice-shell orbit space. -/
namespace ROVGRID.GlueBridge
open ROVGRID.AffineCubeE8 ROVGRID.ParityLock
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def words : Finset ℕ := code.toFinset.image Fin.val

def fullWord : ℕ := binary ^ Fintype.card (Fin 8) - source

def cuts : Finset (Fin 256) :=
  code.toFinset.filter (fun h => weight h = Fintype.card (Fin 8) / binary)

def splitCode (h : Fin 256) : Finset ℕ :=
  {0, h.val, Nat.xor h.val fullWord, fullWord}

def glueClass (h : Fin 256) (c : ℕ) : Finset ℕ :=
  (splitCode h).image (fun b => Nat.xor c b)

def glueClasses (h : Fin 256) : Finset (Finset ℕ) :=
  words.image (glueClass h)

-- Independent finite certificates in the original affine code.
theorem cuts_card : cuts.card = 14 := by decide +kernel

theorem words_card : words.card = 16 := by decide +kernel

theorem split_subset : ∀ h : Fin 256, h ∈ cuts → splitCode h ⊆ words := by
  decide +kernel

theorem split_card : ∀ h : Fin 256, h ∈ cuts → (splitCode h).card = 4 := by
  decide +kernel

theorem glue_card : ∀ h : Fin 256, h ∈ cuts →
    (glueClasses h).card = binary ^ binary := by
  decide +kernel

theorem glue_class_card : ∀ h : Fin 256, h ∈ cuts →
    ∀ c ∈ words, (glueClass h c).card = (splitCode h).card := by
  -- Use a bounded finite variable in the kernel certificate.
  have cert : ∀ h : Fin 256, h ∈ cuts → ∀ c : Fin 256,
      c.val ∈ words → (glueClass h c.val).card = (splitCode h).card := by
    decide +kernel
  intro h hh c hc
  have hb : c < 256 := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hc
    exact hx ▸ x.isLt
  exact cert h hh ⟨c, hb⟩ hc

theorem zero_class_mem (h : Fin 256) (_hh : h ∈ cuts) :
    glueClass h 0 ∈ glueClasses h := by
  apply Finset.mem_image.mpr
  exact ⟨0, by decide +kernel, rfl⟩

-- A concrete product of the old parity states and derived glue classes.
-- The product is a construction, not an assertion that it is forced.
def parityPoints : Finset ℕ := Finset.range (binary ^ Fintype.card (Fin 8))

def singularPoints : Finset ℕ := parityPoints.filter (fun x => gramQ x = 0)

def carrier (h : Fin 256) : Finset (ℕ × Finset ℕ) :=
  parityPoints.product (glueClasses h)

def zeroSector (h : Fin 256) : Finset (ℕ × Finset ℕ) :=
  singularPoints.product {glueClass h 0}

def remainder (h : Fin 256) : Finset (ℕ × Finset ℕ) :=
  carrier h \ zeroSector h

theorem parity_card : parityPoints.card = 256 := by decide +kernel

theorem singular_card : singularPoints.card = 136 := by decide +kernel

theorem carrier_card (h : Fin 256) (hh : h ∈ cuts) :
    (carrier h).card = 1024 := by
  rw [carrier, Finset.product_eq_sprod, Finset.card_product, parity_card, glue_card h hh]; decide

theorem zeroSector_card (h : Fin 256) : (zeroSector h).card = 136 := by
  simp [zeroSector, singular_card]

theorem zeroSector_subset (h : Fin 256) (hh : h ∈ cuts) :
    zeroSector h ⊆ carrier h := by
  intro x hx
  rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
  apply Finset.mem_product.mpr
  refine ⟨(Finset.mem_filter.mp hx1).1, ?_⟩
  have he : x.2 = glueClass h 0 := Finset.mem_singleton.mp hx2
  rw [he]
  exact zero_class_mem h hh

theorem remainder_card (h : Fin 256) (hh : h ∈ cuts) :
    (remainder h).card = 888 := by
  rw [remainder, Finset.card_sdiff_of_subset (zeroSector_subset h hh),
      carrier_card h hh, zeroSector_card]

#print axioms cuts_card
#print axioms glue_card
#print axioms carrier_card
#print axioms remainder_card
end ROVGRID.GlueBridge
end
