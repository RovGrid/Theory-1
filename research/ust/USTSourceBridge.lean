import Mathlib
import UST
import ScaledCodec
import LocalDimension
import VesselCore
import HexOverlap
import SourceFirst

/-! Source bridge, independent of JavaScript execution.
The source-side conditions are preserved, not inferred from scaling.
CRT is linked to its defining residue specification, not asserted to be
an existing named ROVGRID declaration. -/
namespace RovGrid.UST
theorem source_add (x y : Int) : evalOp .add x y=x+y := rfl
theorem source_mul (x y : Int) : evalOp .mul x y=x*y := rfl

theorem source_growth (A m I : Int)
    (hI : 2*(I-1)=m*A*(A-1)) :
    m*evalOp .growth A 0=2*(I-1) := by
  unfold evalOp
  rw [hI]
  ring

theorem source_growth_balance (A m I : Int)
    (hI : 2*(I-1)=m*A*(A-1)) :
    m*evalOp .growth A 0-2*m*A=evalOp .balance A m ∧
    evalOp .balance A m=2*(I-1-m*A) := by
  constructor
  · unfold evalOp
    ring
  · have h := ROVGRID.Vessels.sector_balance_factor A m I hI
    unfold evalOp
    exact h.symm

theorem source_shell (x y : Int) :
    evalOp .shell x y=(x+1)^3-x^3 := by
  rw [ROVGRID.Vessels.cube_shell]
  unfold evalOp
  ring

theorem source_hex_shell (a : Nat) (y : Int) :
    evalOp .shell (a:Int) y=(ROVGRID.HexOverlap.hexCount a:Int) := by
  simp [evalOp,ROVGRID.HexOverlap.hexCount]

theorem source_balance (a m : Int) :
    evalOp .balance a m=m*ROVGRID.LocalDimension.psi a := by
  unfold evalOp ROVGRID.LocalDimension.psi
  ring

theorem source_sector (a m I B : Int) (hB : B=m*a)
    (hI : 2*(I-1)=m*a*(a-1)) :
    evalOp .balance a m=2*(I-1-B) := by
  rw [source_balance]
  exact (ROVGRID.LocalDimension.sectorBalance m a I B hB hI).symm

theorem source_overlap (a : Nat) (y : Int) :
    evalOp .overlap (a:Int) y=(ROVGRID.HexOverlap.commonCount a:Int) := by
  simp [evalOp,ROVGRID.HexOverlap.commonCount,pow_two]

theorem source_crt (x y : Int) :
    0≤evalOp .crt x y ∧ evalOp .crt x y<888 ∧
    evalOp .crt x y%24=x%24 ∧ evalOp .crt x y%37=y%37 := by
  let t : Int := 481*x+408*y
  change 0≤t%888 ∧ t%888<888 ∧ (t%888)%24=x%24 ∧ (t%888)%37=y%37
  have h24 : Int.ModEq 24 t x := Int.modEq_iff_dvd.mpr
    ⟨-(20*x+17*y),by dsimp [t]; ring⟩
  have h37 : Int.ModEq 37 t y := Int.modEq_iff_dvd.mpr
    ⟨-(13*x+11*y),by dsimp [t]; ring⟩
  have h1 := (Int.mod_modEq t 888).of_dvd (show (24:Int) ∣ 888 by decide)
  have h2 := (Int.mod_modEq t 888).of_dvd (show (37:Int) ∣ 888 by decide)
  exact ⟨by omega,by omega,h1.trans h24,h2.trans h37⟩

theorem source_crt_unique (x y z : Int) (hz0 : 0≤z) (hz1 : z<888)
    (hx : z%24=x%24) (hy : z%37=y%37) : z=evalOp .crt x y := by
  obtain ⟨hl,hu,h24,h37⟩ := source_crt x y
  have h1 : Int.ModEq 24 z (evalOp .crt x y) := hx.trans h24.symm
  have h2 : Int.ModEq 37 z (evalOp .crt x y) := hy.trans h37.symm
  obtain ⟨u,hu'⟩ := Int.modEq_iff_dvd.mp h1
  obtain ⟨v,hv'⟩ := Int.modEq_iff_dvd.mp h2
  have e : evalOp .crt x y-z=888*(13*u-20*v) := by omega
  omega

-- A verified arithmetic certificate yields an actual transported value.
-- This theorem does not assert that JS runtime execution is formalized.
theorem source_certificate_value (base level : Nat) (op : Op)
    (x y X Y Z : Int) (hc : check base level op x y X Y Z=true) :
    Z=scale base level*evalOp op x y :=
  ((check_sound base level op x y X Y Z).mp hc).2.2.2

#print axioms source_growth
#print axioms source_growth_balance
#print axioms source_shell
#print axioms source_hex_shell
#print axioms source_balance
#print axioms source_sector
#print axioms source_overlap
#print axioms source_crt
#print axioms source_crt_unique
#print axioms source_certificate_value
end RovGrid.UST
