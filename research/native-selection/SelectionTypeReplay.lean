import UnifiedNative
open ROVGRID ROVGRID.NativeSelection
-- Exact handoff statements and definitional compatibility of reused definitions.
example (x : Int) : nativePsi x = x*(x-(unit:Int))-(pair:Int)*x := rfl
example (r i : Int) : point r i = (r,i-2*r,r-i) := rfl
example (r : Int) (p : Orbit.P) :
    face r p = (p.1=r ∧ p.1+p.2.1+p.2.2=0 ∧ p.2.1≤r ∧ p.2.2≤r) := rfl
example (x : Int) : nativePsi x = x*(x-(triple:Int)) := nativePsi_factor x
example (x : Int) : nativePsi x = SourceFirst.psi x := nativePsi_bridge x
example (x : Int) (hx : 0 < x) : nativePsi x = 0 ↔ x = (triple:Int) := nativePsi_select x hx
example (r : Int) : Orbit.first r ↔ Orbit.one r := first_iff_unique_orbit r
example (r : Int) (h : Orbit.first r) : r = (triple:Int) := first_selects_radius r h
example : Orbit.complete 5 ∧ ¬ Orbit.one 5 := radius_five_countermodel
example (f : Int → Int → Int)
    (hadd : ∀ x x' y y', f (x+x') (y+y') = f x y + f x' y')
    (hl : ∀ x, f x 0 = x) (hr : ∀ y, f 0 y = y) :
    ∀ x y, f x y = x+y := additive_relation f hadd hl hr
example (x y : Int) :
    (transfer x y).1+(transfer x y).2.1+(transfer x y).2.2=0 := transfer_preserves x y
example (p : Int × Int × Int) :
    p.1+p.2.1+p.2.2=0 ↔ ∃ x y, transfer x y=p := transfer_complete p
example (r : Int) (p : Orbit.P) :
    face r p ↔ ∃ i : Int, (0 ≤ i) ∧ (i ≤ 3 * r) ∧ p = point r i := face_chart r p
example (r i : Int) (hr : 0<r) : Orbit.disk r (point r i) ↔ (r ≤ i) ∧ (i ≤ 2 * r) := overlap r i hr
example (r i : Int) (hr : 0<r) :
    (Orbit.disk r (point r i) ∧
      (¬ Orbit.disk r (point r (i-1)) ∨ ¬ Orbit.disk r (point r (i+1)))) ↔
    i=r ∨ i=2*r := contacts r i hr
example (r i : Int) : point r (3*r-i) = (r,(point r i).2.2,(point r i).2.1) := reflection r i
example (t : Nat) (ht : t>0) : gap (2*t)=0 := even_gap t ht
example (t : Nat) : gap (2*t+1)=2^(3*t) := odd_gap t
example (t : Nat) (ht : 2≤t) : 6*t+2 < 2^(3*t) := pow_bound t ht
example (r : Nat) (hr : 0<r) : gap r=free r ↔ r=triple := gap_selection r hr
example (r : Nat) (h : Orbit.first (r:Int)) : gap r=free r := gap_is_consequence r h
example (r : Nat) (h : Orbit.first (r:Int)) :
    2^(3*r+1)=1024 ∧ q r=136 ∧ l r=144 ∧ 2^(3*r+1)-q r=888 := selected_readout r h
open ROVGRID.NativeSymmetry ROVGRID.PairSum
example (d r : Nat) (hd : 0<d)
    (R : Fin d → Fin d → Prop)
    (invariant : ∀ a b i j, R i j ↔ R (swap a b i) (swap a b j))
    (h : Function.Injective (@selectedSum d R) ∧ Function.Surjective (@selectedSum d R))
    (hr : Orbit.first (r:Int)) :
    d=SourceFirst.AAA ∧ r=SourceFirst.AAA ∧ Orbit.one (r:Int) ∧
    gap r=free r ∧ Five.H r=37 ∧ Five.S r=73 ∧ Five.H r*Five.S r=2701 ∧
    2^(3*r+1)=1024 ∧ q r=136 ∧ l r=144 ∧ 2^(3*r+1)-q r=888 :=
  NativeUnified.source_chain d r hd R invariant h hr
