import GlueClosureBridge

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/GlueNonSplit.lean -/
section
/-! ROVGRID 1.2. Test the doubling map in the natural lifted quotient.
The carrier labels are coordinates of a set of representatives; its natural
addition has a carry term and is not the elementary abelian product law.
The finite certificates below concern the doubling map, not a complete
construction of the lattice quotient as a Lean additive group. -/
namespace ROVGRID.GlueNonSplit
open ROVGRID.AffineCubeE8 ROVGRID.ParityLock ROVGRID.GlueBridge
open ROVGRID.GlueClosureBridge
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev State := ℕ × Finset ℕ

def neutral (h : Fin 256) : State := (0, glueClass h 0)

-- If a representative is low + 2*high, doubling gives 2*low modulo 2L.
def doubleLabel (h : Fin 256) (x : State) : State :=
  (0, glueClass h (residueWord x.1))

-- The low-coordinate kernel is the preimage of the neutral glue class.
theorem neutral_label_iff : ∀ h : Fin 256, h ∈ cuts →
    ∀ x : Fin 256,
      (glueClass h (residueWord x.val) = glueClass h 0) ↔
        residueWord x.val ∈ splitCode h := by
  decide +kernel

def killedByDouble (h : Fin 256) : Finset State :=
  (compatibleZero h).product (glueClasses h)

theorem killed_card (h : Fin 256) (hh : h ∈ cuts) :
    (killedByDouble h).card = 256 := by
  rw [killedByDouble, Finset.product_eq_sprod, Finset.card_product, compatible_zero_card h hh,
    glue_card h hh]
  decide

def survivesDouble (h : Fin 256) : Finset State :=
  (carrier h) \ killedByDouble h

theorem killed_subset (h : Fin 256) : killedByDouble h ⊆ carrier h := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx1).1, hx2⟩

theorem survives_card (h : Fin 256) (hh : h ∈ cuts) :
    (survivesDouble h).card = 768 := by
  rw [survivesDouble, Finset.card_sdiff_of_subset (killed_subset h),
    carrier_card h hh, killed_card h hh]

-- General obstruction, with no ROVGRID-specific numbers or constants.
theorem no_injective_additive_map_to_double_zero
    {A B : Type*} [AddGroup A] [AddGroup B]
    (f : A →+ B) (hB : ∀ b : B, b + b = 0)
    (x : A) (hx : x + x ≠ 0) : ¬ Function.Injective f := by
  intro hi
  apply hx
  apply hi
  rw [map_add, hB, map_zero]

#print axioms neutral_label_iff
#print axioms killed_card
#print axioms survives_card
#print axioms no_injective_additive_map_to_double_zero
end ROVGRID.GlueNonSplit
end
