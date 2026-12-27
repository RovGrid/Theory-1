import Main
namespace ROVGRID.Axis
open Five Orbit Lift Lean.Grind
set_option maxHeartbeats 12000000

-- Face x=r of the upper triangle. Parameter i=y+2r.
def point (r i : Int) : P := (r,i-2*r,r-i)
def face (r : Int) (p : P) : Prop :=
  p.1 = r ∧ p.1+p.2.1+p.2.2=0 ∧ p.2.1 ≤ r ∧ p.2.2 ≤ r
def marked (p : P) : Prop := p.2.1 = 0 ∨ p.2.2 = 0
theorem chart (r : Int) (p : P) :
    face r p ↔ ∃ i, 0 ≤ i ∧ i ≤ 3*r ∧ p = point r i := by
  rcases p with ⟨x,y,z⟩
  simp only [face,point,Prod.mk.injEq]
  constructor
  · intro h; exact ⟨y+2*r,by omega,by omega,by omega⟩
  · rintro ⟨i,h⟩; omega

theorem geometry (r i : Int) (hr : 0 < r) :
    (marked (point r i) ↔ i = r ∨ i = 2*r) ∧
    (point r i ∈ [point r r,point r (2*r)] ↔ marked (point r i)) ∧
    point r (3*r-i) = (r,(point r i).2.2,(point r i).2.1) ∧
    (∀ j, point r i = point r j → i = j) ∧ r ≠ 2*r := by
  simp [marked,point]
  grind

def indices (r : Nat) := List.range (3*r+1)
def free (r : Nat) := (indices r).filter fun i => !(i == r || i == 2*r)
theorem split3 :
    indices 3 = [0,1,2,3,4,5,6,7,8,9] ∧ free 3 = [0,1,2,4,5,7,8,9] := by decide

-- Reflection inside each of the three open runs, and reflection of the face.
def inside (w : Word) : Word :=
  let (a,b,c,d,e,f,g,h) := w
  (c,b,a,e,d,h,g,f)
def readAt (w : Word) (i : Nat) : Bool :=
  let (a,b,c,d,e,f,g,h) := w
  match i with
  | 0 => a | 1 => b | 2 => c | 4 => d | 5 => e | 7 => f | 8 => g | 9 => h
  | _ => false
def mirror (i : Nat) := if i < 3 then 2-i else if i < 6 then 9-i else 16-i
theorem actions (w : Word) (i : Nat) (hi : i ∈ free 3) :
    readAt (whole w) i = readAt w (9-i) ∧
    readAt (inside w) i = readAt w (mirror i) := by
  rw [split3.2] at hi
  simp at hi
  rcases hi with h|h|h|h|h|h|h|h <;> subst i <;> exact ⟨rfl,rfl⟩

theorem localCount :
    (∀ w, inside (inside w) = w) ∧
    fixed inside = 32 ∧ (reps inside).length = 144 ∧
    (reps inside).length = count blocks := by
  exact ⟨fun _ => rfl,by decide +kernel⟩

-- A chosen unit preimage supplies a reference orientation.
variable {K : Type} [Field K] [IsCharP K 0]
def signChoice (p : K × K) (b : Bool) := if b then opp p else p
theorem signBit (p q : K × K) (hp : mag p = 1) (hq : mag q = 1) :
    (sq p = sq q ↔ ∃ b, q = signChoice p b) ∧
    (∀ b c, signChoice p b = signChoice p c → b = c) := by
  have h := projection q p hq hp
  have ne := (projection p p hp hp).2.2.1
  constructor
  · rw [eq_comm,h.2.2.2]
    constructor
    · rintro (e|e)
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    · rintro ⟨b,e⟩; cases b
      · exact Or.inl e
      · exact Or.inr e
  · intro b c; cases b <;> cases c <;> simp [signChoice,ne,Ne.symm ne]

-- Exactly the endpoints of the common segment, in every positive radius.
theorem contact (r i : Int) (hr : 0 < r) :
    (disk r (point r i) ↔ r ≤ i ∧ i ≤ 2*r) ∧
    (marked (point r i) ↔ disk r (point r i) ∧
      (¬disk r (point r (i-1)) ∨ ¬disk r (point r (i+1)))) := by
  simp only [disk,point,marked]
  omega

def capacity (r : Nat) := 2^(indices r).length
def Q := (reps whole).length
def L := (reps inside).length
def R (r : Nat) := capacity r - Q
theorem synthesis (r : Nat) (h : one (r:Int)) (b : Nat) (hb : 2 ≤ b) :
    r = 3 ∧ H r = 37 ∧ S r = 73 ∧ H r * S r = 2701 ∧
    (indices r).length = 10 ∧ (free r).length = 8 ∧
    capacity r = 1024 ∧ Q = 136 ∧ L = Q + 8 ∧ R r = 888 ∧
    R r = (free r).length * r * H r ∧
    value b (enc b (R r)) = (free r).length * r * H r := by
  have g := ((growth r).2.2 h).2.2
  have t := (selection r).2.2.mp h
  have e : r = 3 := by omega
  subst r
  have q : Q = 136 := by
    have f := boundary.2.2.2.2.2.2
    exact f.1.trans f.2.2.1
  have l : L = 144 := localCount.2.2.1
  have v := (roundtrip b (R 3) hb).1
  rw [v]
  unfold R
  rw [q,l]
  exact ⟨rfl,g.1,g.2.1,g.2.2,by decide⟩

-- Symmetry alone allows the alternative pair 1,8.
def alternative (w : Word) : Word :=
  let (a,b,c,d,e,f,g,h) := w
  (a,g,f,e,d,c,b,h)
theorem control :
    (∀ w, alternative (alternative w) = w) ∧
    (reps alternative).length = 144 ∧
    (¬marked (point 3 1)) ∧ (¬marked (point 3 8)) := by
  refine ⟨fun _ => rfl,?_,by simp [marked,point],by simp [marked,point]⟩
  decide +kernel
#print axioms chart
#print axioms geometry
#print axioms contact
#print axioms actions
#print axioms signBit
#print axioms synthesis
#print axioms control
end ROVGRID.Axis

namespace ROVGRID.Axis
open Five Orbit
set_option maxHeartbeats 12000000
-- Remove i and 9-i. Run lengths i, 8-2i, i.
def flips (i : Nat) (w : Word) : Word :=
  let (a,b,c,d,e,f,g,h) := w
  match i with
  | 0 => whole w
  | 1 => alternative w
  | 2 => (b,a,f,e,d,c,h,g)
  | 3 => inside w
  | _ => (d,c,b,a,h,g,f,e)
theorem classify (i : Nat) (hi : i < 9-i) :
    ((reps (flips i)).length = 144 ↔ i = 1 ∨ i = 3) ∧
    ((reps (flips i)).length = 136 ↔ i = 0 ∨ i = 2 ∨ i = 4) ∧
    (marked (point 3 i) ↔ i = 3) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases e with h|h|h|h|h <;> subst i <;> unfold marked <;> decide +kernel
#print axioms classify
end ROVGRID.Axis
