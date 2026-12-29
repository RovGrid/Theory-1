import Axis
import SourceFirst
import Relations
namespace ROVGRID.NativeSelection
open Lean.Grind

-- Preserve the handoff declaration types, reuse the original model.
abbrev unit := SourceFirst.unit
abbrev pair := SourceFirst.pair
abbrev triple := SourceFirst.AAA
abbrev nativePsi := Relations.gap

theorem nativePsi_factor (x : Int) : nativePsi x = x*(x-(triple:Int)) := by
  simp [nativePsi,Relations.gap,Relations.unit,Relations.pair,triple,SourceFirst.unit,SourceFirst.pair,SourceFirst.AAA]
  grind

theorem nativePsi_bridge (x : Int) : nativePsi x = SourceFirst.psi x :=
  nativePsi_factor x

theorem nativePsi_select (x : Int) (hx : 0 < x) : nativePsi x = 0 ↔ x = (triple:Int) := by
  rw [nativePsi_bridge]
  exact SourceFirst.source_selection x hx

theorem first_iff_unique_orbit (r : Int) : Orbit.first r ↔ Orbit.one r :=
  (Orbit.minimal r).trans (Orbit.singleOrbit r).symm

theorem first_selects_radius (r : Int) (h : Orbit.first r) : r = (triple:Int) := by
  have e := (Orbit.minimal r).mp h
  simpa [triple,pair,unit,SourceFirst.unit,SourceFirst.pair,SourceFirst.AAA] using e

theorem radius_five_countermodel : Orbit.complete 5 ∧ ¬ Orbit.one 5 := by
  refine ⟨(Orbit.threshold 5).mpr (by decide), ?_⟩
  intro h; have e := (Orbit.singleOrbit 5).mp h; omega

theorem additive_relation (f : Int → Int → Int)
    (hadd : ∀ x x' y y', f (x+x') (y+y') = f x y + f x' y')
    (hl : ∀ x, f x 0 = x) (hr : ∀ y, f 0 y = y) :
    ∀ x y, f x y = x+y := by
  intro x y
  simpa [hl,hr] using hadd x 0 0 y

def transfer (x y : Int) : Int × Int × Int := (x,y,-x-y)
theorem transfer_preserves (x y : Int) :
    (transfer x y).1+(transfer x y).2.1+(transfer x y).2.2=0 := by
  simp [transfer]; omega

theorem transfer_complete (p : Int × Int × Int) :
    p.1+p.2.1+p.2.2=0 ↔ ∃ x y, transfer x y=p := by
  rcases p with ⟨a,b,c⟩
  constructor
  · intro h; change a+b+c=0 at h; exact ⟨a,b,by simp [transfer]; omega⟩
  · rintro ⟨x,y,h⟩; rw [← h]; exact transfer_preserves x y

abbrev point := Axis.point
abbrev face := Axis.face

theorem face_chart (r : Int) (p : Orbit.P) :
    face r p ↔ ∃ i, 0≤i ∧ i≤3*r ∧ p=point r i := Axis.chart r p

theorem overlap (r i : Int) (hr : 0<r) : Orbit.disk r (point r i) ↔ r≤i ∧ i≤2*r :=
  (Axis.contact r i hr).1

theorem contacts (r i : Int) (hr : 0<r) :
    (Orbit.disk r (point r i) ∧
      (¬ Orbit.disk r (point r (i-1)) ∨ ¬ Orbit.disk r (point r (i+1)))) ↔
    i=r ∨ i=2*r :=
  (Axis.contact r i hr).2.symm.trans (Axis.geometry r i hr).1

theorem reflection (r i : Int) : point r (3*r-i) = (r,(point r i).2.2,(point r i).2.1) := by
  simp [point,Axis.point]; omega

-- Formula readouts. Their orbit interpretation is proved in ReflectionBridge.
def free (r : Nat) := 3*r-1
def gCycles (r : Nat) := (free r+1)/2
def lCycles (r : Nat) := 2*((r+1)/2)+r/2
def q (r : Nat) := 2^(free r-1)+2^(gCycles r-1)
def l (r : Nat) := 2^(free r-1)+2^(lCycles r-1)
def gap (r : Nat) := l r-q r

theorem even_gap (t : Nat) (ht : t>0) : gap (2*t)=0 := by
  have e : gCycles (2*t)=lCycles (2*t) := by unfold gCycles lCycles free; omega
  simp [gap,l,q,e]

theorem odd_gap (t : Nat) : gap (2*t+1)=2^(3*t) := by
  have g : gCycles (2*t+1)-1=3*t := by unfold gCycles free; omega
  have a : lCycles (2*t+1)-1=3*t+1 := by unfold lCycles; omega
  unfold gap l q
  rw [g,a,Nat.pow_succ]
  omega

theorem pow_bound (t : Nat) (ht : 2≤t) : 6*t+2 < 2^(3*t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t=1
    · subst t; decide
    · have hh : 2≤t := by omega
      have b := ih hh
      rw [show 3*(t+1)=3*t+3 by omega, Nat.pow_add]
      omega

theorem gap_selection (r : Nat) (hr : 0<r) : gap r=free r ↔ r=triple := by
  constructor
  · intro h
    have parity : r=2*(r/2) ∨ r=2*(r/2)+1 := by omega
    rcases parity with e|e
    · have ht : 0<r/2 := by omega
      have z := even_gap (r/2) ht
      rw [← e] at z
      unfold free at h
      omega
    · have z := odd_gap (r/2)
      rw [← e] at z
      unfold free at h
      have hsmall : r/2 < 2 := by
        by_cases hn : r/2 < 2
        · exact hn
        · have b := pow_bound (r/2) (by omega)
          omega
      have t : r/2=0 ∨ r/2=1 := by omega
      rcases t with t|t
      · have rr : r=1 := by omega
        subst r
        have bad : gap 1 ≠ 3*1-1 := by decide
        exact False.elim (bad h)
      · have : r=3 := by omega
        simpa [triple,pair,unit,SourceFirst.unit,SourceFirst.pair,SourceFirst.AAA] using this
  · intro h; subst r; decide

theorem gap_is_consequence (r : Nat) (h : Orbit.first (r:Int)) : gap r=free r := by
  have e := (Orbit.minimal (r:Int)).mp h
  have n : r=triple := by simp [triple,SourceFirst.unit,SourceFirst.pair,SourceFirst.AAA]; omega
  exact (gap_selection r (by omega)).mpr n

theorem selected_readout (r : Nat) (h : Orbit.first (r:Int)) :
    2^(3*r+1)=1024 ∧ q r=136 ∧ l r=144 ∧ 2^(3*r+1)-q r=888 := by
  have e := (Orbit.minimal (r:Int)).mp h
  have n : r=3 := by omega
  subst r; decide

end ROVGRID.NativeSelection
