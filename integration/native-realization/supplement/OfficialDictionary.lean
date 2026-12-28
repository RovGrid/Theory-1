import NormBridge

namespace ROVGRID.OfficialDictionary
open ROVGRID.SpectralGeometricBridge ROVGRID.TensorSpectralBridge
open ROVGRID.SimultaneousBridge ROVGRID.GridWordBridge ROVGRID.NormBridge

-- Integer-coordinate restriction of the coefficient definitions in
-- DynamicClosureSpectrum and DynamicNestedClosure, at frozen commit 535d2a1.
abbrev Official (m : Nat) := Fin (4^m) → Fin (4^m) → Fin 4 → Int

def fromOfficial (m : Nat) (f : Official m) : C m :=
  fun a b k => f (encode m a) (encode m b) (digit k)

def toOfficial (m : Nat) (f : C m) : Official m :=
  fun a b k => f (decode m a) (decode m b) (undigit k)

theorem from_to (m : Nat) (f : C m) : fromOfficial m (toOfficial m f) = f := by
  funext a b k
  simp [fromOfficial,toOfficial,decode_encode,undigit_digit]

theorem to_from (m : Nat) (f : Official m) : toOfficial m (fromOfficial m f) = f := by
  funext a b k
  simp [fromOfficial,toOfficial,encode_decode,digit_undigit]

theorem digit_zero (k : Q4) : digit k = 0 ↔ k = z := by
  obtain ⟨a,b⟩ := k; cases a <;> cases b <;> decide

-- Exactly 8 P on the original index set and restricted to integer coefficients
-- (the frozen P is (f(a,b,0)+f(b,a,0))/2 on the central constant direction).
def sourceB (m : Nat) (f : Official m) : Official m :=
  fun a b k => if k=0 then 4*(f a b k + f b a k) else 0

def sourceH2 (f : Official 2) : Official 2 :=
  fun a b k => (15-4*((sourceBlockWeight a:Int)+(sourceBlockWeight b:Int)+
      (if k=0 then 0 else 1))) * f a b k

theorem B_dictionary (m : Nat) (f : Official m) :
    fromOfficial m (sourceB m f) = contrastClosure (fromOfficial m f) := by
  funext a b k
  simp [fromOfficial,sourceB,contrastClosure,digit_zero]

theorem H2_dictionary (f : Official 2) :
    fromOfficial 2 (sourceH2 f) = H 2 (fromOfficial 2 f) := by
  funext a b k
  rw [H_matches_source_at_level_two]
  simp [fromOfficial,sourceH2,digit_zero]

def officialToGrid (m : Nat) (f : Official m) : Grid (4^m) :=
  toGrid m (fromOfficial m f)

theorem sourceB_is_gridD4 (m : Nat) (f : Official m) :
    officialToGrid m (sourceB m f) = gridD4 (4^m) (officialToGrid m f) := by
  simp only [officialToGrid,B_dictionary]
  exact (actual_d4 m (fromOfficial m f)).symm

theorem sourceH2_is_gridHamming (f : Official 2) :
    officialToGrid 2 (sourceH2 f) = gridHamming 2 (officialToGrid 2 f) := by
  simp only [officialToGrid,H2_dictionary]
  exact (actual_hamming 2 (fromOfficial 2 f)).symm

-- At the exact level-two coefficient structure of the frozen 1.1 source,
-- the one common map intertwines both operators.
theorem same_map_at_frozen_level (f : Official 2) :
    officialToGrid 2 (sourceB 2 f) = gridD4 16 (officialToGrid 2 f) ∧
    officialToGrid 2 (sourceH2 f) = gridHamming 2 (officialToGrid 2 f) :=
  ⟨sourceB_is_gridD4 2 f,sourceH2_is_gridHamming f⟩

#print axioms from_to
#print axioms to_from
#print axioms digit_zero
#print axioms B_dictionary
#print axioms H2_dictionary
#print axioms sourceB_is_gridD4
#print axioms sourceH2_is_gridHamming
#print axioms same_map_at_frozen_level
end ROVGRID.OfficialDictionary
