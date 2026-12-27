import GlueBridge
import RovGrid12Closure

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/GlueClosureBridge.lean -/
section
/-! The carrier cardinality is taken from the earlier glue certificate.
    Compatibility of the two quotient labels is tested separately. -/
namespace ROVGRID.GlueClosureBridge
open ROVGRID.AffineCubeE8 ROVGRID.ParityLock ROVGRID.GlueBridge
open ROVGRID.RationalGlueClosure
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The total is an output of the carrier construction, not an input number. -/
def CarrierClosure (h : Fin 256) (a : ℚ) (p q : ℕ) (k : ℚ) : Prop :=
  GenClosure a p q k ∧ FitsTotal (carrier h).card a p q k

theorem carrier_closure_iff (h : Fin 256) (hh : h ∈ cuts)
    (a : ℚ) (p q : ℕ) (k : ℚ) (hp : Fold p) (hq : Fold q) :
    CarrierClosure h a p q k ↔ a=3/2 ∧ p=2 ∧ q=4 ∧ k=2 := by
  unfold CarrierClosure
  rw [carrier_card h hh]
  exact lattice_closure_iff a p q k hp hq

/-- Map basis coordinates of L/2L to the binary Construction A residue. -/
def residueWord (x : ℕ) : ℕ :=
  ∑ j : Fin 8, ((∑ i : Fin 8, M i j * (bit x i.val : ℤ)) % 2).toNat * 2^j.val

/-- The zero glue condition for the SAME lattice vector. -/
def compatibleZero (h : Fin 256) : Finset ℕ :=
  parityPoints.filter (fun x => residueWord x ∈ splitCode h)

def compatibleSingular (h : Fin 256) : Finset ℕ :=
  (compatibleZero h).filter (fun x => gramQ x = 0)

theorem compatible_zero_card : ∀ h : Fin 256, h ∈ cuts →
    (compatibleZero h).card = 64 := by decide +kernel

theorem compatible_singular_card : ∀ h : Fin 256, h ∈ cuts →
    (compatibleSingular h).card = 40 := by decide +kernel

#print axioms carrier_closure_iff
#print axioms compatible_zero_card
#print axioms compatible_singular_card
end ROVGRID.GlueClosureBridge
end
