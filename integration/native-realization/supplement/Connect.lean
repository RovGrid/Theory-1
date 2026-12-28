import LocalDimension
import ReversibleCreationSelection
namespace Generation
open ROVGRID.LocalDimension RovGrid.ReversibleCreationSelection Lean.Grind

def point (p : Nat × Nat) := (p.1,p.2-1)
def edge (p : Nat × Nat) := (p.1,p.2+1)
def legal (n : Nat) (p : Nat × Nat) := 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n
def cell (n : Nat) (p : Nat × Nat) := 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < n
theorem chart (n : Nat) (p : Nat × Nat) :
    (legal n p → cell n (point p) ∧ edge (point p) = p) ∧
    (cell n p → legal n (edge p) ∧ point (edge p) = p) := by
  rcases p with ⟨a,b⟩
  constructor
  · intro h
    change 1 ≤ a ∧ a < b ∧ b ≤ n at h
    refine ⟨by unfold cell point; dsimp; omega, ?_⟩
    change (a,b-1+1) = (a,b)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  · intro h
    change 1 ≤ a ∧ a ≤ b ∧ b < n at h
    refine ⟨by unfold legal edge; dsimp; omega, ?_⟩
    change (a,b+1-1) = (a,b)
    rfl

def meet (p q : Nat × Nat) := p ≠ q ∧
  (p.1=q.1 ∨ p.2=q.1 ∨ p.1=q.2 ∨ p.2=q.2)
def step (p q : Nat × Nat) := (p.1+1=q.1 ∧ p.2=q.2) ∨
  (p.1=q.1 ∧ p.2+1=q.2) ∨ (p.1+1=q.1 ∧ p.2+1=q.2)
def faithful (n : Nat) := ∀ p q, legal n p → legal n q →
  (meet p q ↔ step (point p) (point q) ∨ step (point q) (point p))
theorem geometry (n : Nat) (hn : 3 ≤ n) : faithful n ↔ n=3 := by
  constructor
  · intro h
    by_cases t : n=3
    · exact t
    have u := h (1,3) (2,4) (by unfold legal; simp; omega) (by unfold legal; simp; omega)
    exact False.elim ((by simp [meet,step,point] : ¬ (meet (1,3) (2,4) ↔ step (point (1,3)) (point (2,4)) ∨ step (point (2,4)) (point (1,3)))) u)
  · rintro rfl ⟨a,b⟩ ⟨c,d⟩
    simp only [legal,meet,step,point,ne_eq,Prod.mk.injEq]
    omega

theorem linked (n : Nat) (hn : 3 ≤ n) :
    faithful n ↔ rankCount n 1 = rankCount n 2 := by
  rw [geometry n hn,rank_one]
  cases n with
  | zero => omega
  | succ k =>
    have t := rank_two k
    constructor
    · intro h
      have : k = 2 := by omega
      subst k
      decide
    · intro h
      have u : 2*(k+1)=k*(k+1) := by omega
      have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) u
      omega

theorem realized (n : Nat) (hn : 3 ≤ n) (m I B : Int) (hm : 0<m)
    (hb : B=m*n) (hi : 2*(I-1)=m*n*(n-1)) :
    faithful n ↔ I-1=B := by
  rw [geometry n hn]
  have g := sectorBalance m n I B hb hi
  have p := positiveBalance n (by omega)
  constructor
  · intro e
    rw [p.mpr (by omega),Int.mul_zero] at g
    omega
  · intro e
    have z : m*psi n=0 := by omega
    have u := p.mp ((Int.mul_eq_zero.mp z).resolve_left (by omega))
    omega

-- A global integer shift of every edge suffices for arbitrary triangle data.
theorem triangle (a b c : Int) :
    ∃ x y z t : Int, 0≤t ∧ t<2 ∧ x+y+t=a ∧ x+z+t=b ∧ y+z+t=c := by
  let t := (a+b+c)%2
  exact ⟨(a+b-c-t)/2,(a+c-b-t)/2,(b+c-a-t)/2,t,by unfold t; omega⟩

-- Adjacent upper faces. A shared constant cannot repair differing parity.
theorem obstruction (x y c t : Int) :
    ¬ (2*x+c*t=1 ∧ 2*y+c*t=0) := by omega

#print axioms chart
#print axioms geometry
#print axioms linked
#print axioms realized
#print axioms triangle
#print axioms obstruction
end Generation

namespace Generation
-- Ordered edges 12,13,23
def encode (x y z t : Int) := (x+y+t,x+z+t,y+z+t)
def decode (a b c : Int) :=
  let t := (a+b+c)%2
  ((a+b-c-t)/2,(a+c-b-t)/2,(b+c-a-t)/2,t)
theorem exactCode (x y z t a b c : Int) :
    (encode x y z t = (a,b,c) ∧ 0≤t ∧ t<2) ↔
    decode a b c = (x,y,z,t) := by
  simp only [encode,decode,Prod.mk.injEq]
  omega
theorem rawFails (x y z t : Int) : encode x y z (2*t) ≠ (1,0,0) := by
  simp only [ne_eq,encode,Prod.mk.injEq]
  omega
-- Two distinct triangles witness incompatible parity regardless of offset.
theorem four (x y z w t : Int) :
    ¬ (x+y+t=0 ∧ x+z+t=1 ∧ y+z+t=0 ∧ x+w+t=0 ∧ y+w+t=0) := by omega
-- One completion label per common residual class, with abstract face data.
theorem noUniform (X Y : Type) (u : X → Y → Int)
    (S T : (Y → Int) → Int)
    (paired : ∀ x t, ∃ a b c : Int,
       S (fun y => u x y + t) = 2*a+c ∧ T (fun y => u x y+t) = 2*b+c)
    (test : ∃ f, S f = 1 ∧ T f = 0) :
    ¬ (∀ f : Y → Int, ∃ x t, (fun y => u x y + t) = f) := by
  rintro h
  obtain ⟨f,hf,hg⟩ := test
  obtain ⟨x,t,ht⟩ := h f
  obtain ⟨a,b,c,ha,hb⟩ := paired x t
  rw [ht,hf] at ha
  rw [ht,hg] at hb
  omega
#print axioms exactCode
#print axioms rawFails
#print axioms four
#print axioms noUniform
end Generation

namespace Generation
def Source := {p : Int × Int × Int × Int // 0 ≤ p.2.2.2 ∧ p.2.2.2 < 2}
def send (p : Source) := encode p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2
def receive (q : Int × Int × Int) : Source :=
  ⟨decode q.1 q.2.1 q.2.2, by simp only [decode]; omega⟩
theorem roundTrip : (∀ p, receive (send p) = p) ∧ (∀ q, send (receive q) = q) := by
  constructor
  · rintro ⟨⟨x,y,z,t⟩,h⟩
    apply Subtype.ext
    exact (exactCode x y z t (x+y+t) (x+z+t) (y+z+t)).mp ⟨rfl,h⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨x,y,z,t,ht,hu,h1,h2,h3⟩ := triangle a b c
    have eq : decode a b c = (x,y,z,t) :=
      (exactCode x y z t a b c).mp ⟨by simp [encode,h1,h2,h3],ht,hu⟩
    change encode (decode a b c).1 (decode a b c).2.1 (decode a b c).2.2.1 (decode a b c).2.2.2 = (a,b,c)
    rw [eq]
    simp [encode,h1,h2,h3]
#print axioms roundTrip
end Generation
