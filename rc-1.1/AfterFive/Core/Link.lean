import Algebra
import Axis
import ROVGRID_AxisReverseComplement

namespace ROVGRID.Link
open AxisReverseComplement
def flatten (w : Word4) : Five.Word :=
  (w.a.1,w.a.2,w.b.1,w.b.2,w.c.1,w.c.2,w.d.1,w.d.2)
def pair (w : Five.Word) : Word4 :=
  let (a,b,c,d,e,f,g,h) := w
  ⟨(a,b),(c,d),(e,f),(g,h)⟩
def send (w : Word4) := flatten (enc w)
def back (w : Five.Word) := enc (pair w)
theorem inverse : (∀ w, back (send w) = w) ∧ (∀ v, send (back v) = v) := by
  constructor
  · exact enc_involutive
  · intro v
    unfold send back
    rw [enc_involutive]
    rfl
theorem intertwine (w : Word4) : send (rc w) = Five.whole (send w) := by
  unfold send
  rw [conjugacy]
  rfl

-- Split a ten-site assignment into its free sites and the two contact sites.
abbrev State := Five.Word × Symbol
def lift5 (w : Word5) : State := (send (dropCenter w),w.c)
def lower5 (s : State) : Word5 :=
  let w := back s.1
  ⟨w.a,w.b,s.2,w.c,w.d⟩
def action (g : Symbol → Symbol) (s : State) : State := (Five.whole s.1,g s.2)
theorem undo (w : Word5) : lower5 (lift5 w) = w := by
  unfold lower5 lift5
  simp only [inverse.1]
  rfl
theorem redo (s : State) : lift5 (lower5 s) = s := by
  change (send (back s.1),s.2) = s
  rw [inverse.2]
theorem forced (g : Symbol → Symbol) :
    (∀ w, lift5 (rc5 w) = action g (lift5 w)) ↔ g = comp := by
  constructor
  · intro h
    funext c
    exact (congrArg Prod.snd (h ⟨c,c,c,c,c⟩)).symm
  · rintro rfl w
    exact Prod.ext (intertwine (dropCenter w)) rfl
theorem obstruction (f : State → Word5)
    (h : ∀ s, f (action swap s) = rc5 (f s)) : False := by
  let z : State := ((false,false,false,false,false,false,false,false),(false,false))
  exact rc5_has_no_fixed (f z) (h z).symm
theorem counts (r : Nat) (h : Orbit.one (r:Int)) :
    Axis.capacity r = Review.total Review.periodicPair ∧
    Axis.Q = Review.total Review.exactPair ∧
    Axis.Q = (words4.filter (fun w => decide (wordVal w ≤ wordVal (rc w)))).length ∧
    Axis.L = Axis.Q+8 ∧ Axis.R r = 888 ∧
    Axis.R r = (Axis.free r).length*r*Five.H r := by
  have h1 := Axis.synthesis r h 2 (by decide)
  obtain ⟨_,_,_,_,_,_,m,q,l,res,t,_⟩ := h1
  exact ⟨m.trans Review.audit.2.2.2.symm,q.trans Review.audit.2.2.1.symm,
    q.trans four_orbit_representatives.symm,l,res,t⟩
end ROVGRID.Link
