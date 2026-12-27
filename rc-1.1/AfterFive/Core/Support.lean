import Std
namespace ROVGRID.Lift
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0]
def sq (p : K × K) := (p.1^2-p.2^2, 2*p.1*p.2)
def mag (p : K × K) := p.1^2+p.2^2
def lift (p : K × K) := (p,sq p)
def opp (p : K × K) := (-p.1,-p.2)
omit [IsCharP K 0] in
theorem project (p : K × K) : (lift p).1 = p := rfl
omit [IsCharP K 0] in
theorem normLaw (p : K × K) : mag (sq p) = (mag p)^2 := by
  simp only [mag,sq]
  grind
omit [IsCharP K 0] in
theorem unitLaw (p : K × K) (h : mag p = 1) :
    mag (lift p).1 = 1 ∧ mag (lift p).2 = 1 ∧
    mag (lift p).1 + mag (lift p).2 = 2 := by
  unfold lift
  simp only [normLaw,h]
  grind
theorem fibers (p q : K × K) (h : mag p = mag q) :
    sq p = sq q ↔ p=q ∨ p=opp q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨a,b⟩
  simp only [sq,opp,mag,Prod.mk.injEq] at *
  constructor
  · rintro ⟨e,f⟩
    have u : (x-a)*(x+a)=0 := by grind
    have v : (y-b)*(y+b)=0 := by grind
    grind
  · grind
theorem oppositeDistinct (p : K × K) (h : mag p = 1) : p ≠ opp p := by
  rcases p with ⟨x,y⟩
  simp only [mag,opp] at *
  grind
#print axioms project
#print axioms normLaw
#print axioms unitLaw
#print axioms fibers
#print axioms oppositeDistinct
end ROVGRID.Lift

namespace ROVGRID.Orbit

abbrev P := Int × Int × Int
def disk (r : Int) (p : P) :=
  p.1+p.2.1+p.2.2=0 ∧ -r≤p.1 ∧ p.1≤r ∧ -r≤p.2.1 ∧ p.2.1≤r ∧ -r≤p.2.2 ∧ p.2.2≤r

def images (p : P) : List P :=
  let (x,y,z) := p
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x),
   (-x,-y,-z),(-x,-z,-y),(-y,-x,-z),(-y,-z,-x),(-z,-x,-y),(-z,-y,-x)]
def complete (r : Int) := ∃ p, disk r p ∧ (images p).Nodup
def first (r : Int) := complete r ∧ ∀ s, complete s → r ≤ s

theorem necessary (x y z : Int) (h : (images (x,y,z)).Nodup) :
    x≠y ∧ x≠z ∧ y≠z ∧ (x,y,z)≠(-x,-z,-y) ∧
    (x,y,z)≠(-z,-y,-x) ∧ (x,y,z)≠(-y,-x,-z) := by
  have n := (List.nodup_cons.mp h).1
  simp at n
  grind

theorem threshold (r : Int) : complete r ↔ 3 ≤ r := by
  constructor
  · rintro ⟨⟨x,y,z⟩,hp,hn⟩
    have h := necessary x y z hn
    simp only [disk] at hp
    have hx : x ≠ 0 := by intro he; apply h.2.2.2.1; exact Prod.ext (by simp; omega) (Prod.ext (by simp; omega) (by simp; omega))
    have hy : y ≠ 0 := by intro he; apply h.2.2.2.2.1; exact Prod.ext (by simp; omega) (Prod.ext (by simp; omega) (by simp; omega))
    have hz : z ≠ 0 := by intro he; apply h.2.2.2.2.2; exact Prod.ext (by simp; omega) (Prod.ext (by simp; omega) (by simp; omega))
    omega
  · intro hr
    exact ⟨(1,2,-3),by simp [disk]; omega,by decide +kernel⟩

theorem minimal (r : Int) : first r ↔ r=3 := by
  unfold first
  simp only [threshold]
  constructor
  · rintro ⟨lo,h⟩
    have := h 3 (by decide)
    omega
  · rintro rfl
    exact ⟨by decide,fun _ h => h⟩

def one (r : Int) := complete r ∧ ∀ p q, disk r p → disk r q →
  (images p).Nodup → (images q).Nodup → q ∈ images p
def pts := (List.range 7).flatMap fun (i : Nat) =>
  (List.range 7).map fun (j : Nat) =>
    let x := (i:Int)-3
    let y := (j:Int)-3
    (x,y,-x-y)
def candidates := pts.filter fun p => decide ((images p).Nodup ∧ -3≤p.2.2 ∧ p.2.2≤3)
theorem contains (p : P) (hp : disk 3 p) (hn : (images p).Nodup) :
    p ∈ candidates := by
  rcases p with ⟨x,y,z⟩
  simp only [disk] at hp
  rw [candidates,List.mem_filter]
  refine ⟨?_,decide_eq_true ⟨hn,hp.2.2.2.2.2⟩⟩
  simp [pts,List.mem_flatMap,List.mem_map]
  exact ⟨(x+3).toNat,by omega,(y+3).toNat,by omega,by omega,by omega,by omega⟩
set_option maxHeartbeats 4000000
theorem singleOrbit (r : Int) : one r ↔ r=3 := by
  constructor
  · rintro ⟨h,hall⟩
    have lo := (threshold r).mp h
    by_cases h4 : r≥4
    · have e := hall (1,2,-3) (1,3,-4) (by simp [disk]; omega)
        (by simp [disk]; omega) (by decide) (by decide)
      exact False.elim ((by decide : ((1,3,-4) : P) ∉ images (1,2,-3)) e)
    · omega
  · rintro rfl
    refine ⟨(threshold 3).mpr (by decide),?_⟩
    intro p q hp hq hn hm
    have test : ∀ a ∈ candidates, ∀ b ∈ candidates, b ∈ images a := by decide +kernel
    exact test p (contains p hp hn) q (contains q hq hm)
#print axioms contains
#print axioms singleOrbit
end ROVGRID.Orbit

namespace ROVGRID.Five
def enc (b n : Nat) : List Nat :=
  if _h : 2 ≤ b ∧ 0 < n then n%b :: enc b (n/b) else []
termination_by n
decreasing_by exact Nat.div_lt_self _h.2 _h.1
def value (b : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => d + b * value b ds
theorem roundtrip (b n : Nat) (hb : 2 ≤ b) :
    value b (enc b n) = n ∧ ∀ d ∈ enc b n, d < b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [enc]
    split
    · next h =>
      have t := ih (n/b) (Nat.div_lt_self h.2 hb)
      exact ⟨by rw [value,t.1,Nat.mod_add_div], by
        intro d hd
        rcases List.mem_cons.mp hd with e|e
        · subst d; exact Nat.mod_lt _ (by omega)
        · exact t.2 d e⟩
    · have : n = 0 := by omega
      simp [value,this]

def H (r : Nat) := 1 + ((List.range r).map (fun i => 6*(i+1))).sum
def wing (r : Nat) := ((List.range r).map (fun i => i+1)).sum
def S (r : Nat) := H r + 6 * wing r
theorem layers (r : Nat) : H r = 1+3*r*(r+1) ∧ 2*wing r=r*(r+1) := by
  unfold H wing
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    grind

abbrev Word := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool
def whole (w : Word) : Word :=
  let (a,b,c,d,e,f,g,h) := w
  (h,g,f,e,d,c,b,a)
def blocks (w : Word) : Word :=
  let (a,b,c,d,e,f,g,h) := w
  (c,b,a,f,e,d,h,g)
def bits := [false,true]
def words : List Word :=
  bits.flatMap fun a =>
  bits.flatMap fun b =>
  bits.flatMap fun c =>
  bits.flatMap fun d =>
  bits.flatMap fun e =>
  bits.flatMap fun f =>
  bits.flatMap fun g =>
  bits.flatMap fun h =>
  [(a,b,c,d,e,f,g,h)]
def fixed (f : Word → Word) := words.countP (fun w => w == f w)
def count (f : Word → Word) := (words.length + fixed f)/2
def residual (f : Word → Word) := 2^10 - count f
end ROVGRID.Five

namespace ROVGRID.Five
set_option maxHeartbeats 12000000
def code (w : Word) :=
  let (a,b,c,d,e,f,g,h) := w
  128*a.toNat+64*b.toNat+32*c.toNat+16*d.toNat+8*e.toNat+4*f.toNat+2*g.toNat+h.toNat
def reps (f : Word → Word) := words.filter fun w => decide (code w ≤ code (f w))
theorem codes : (words.map code).Nodup ∧ words.length = 256 := by decide +kernel
theorem coverage (w : Word) : w ∈ words := by
  have pair (x : Bool) : x ∈ bits := by cases x <;> decide
  rcases w with ⟨a,b,c,d,e,f,g,h⟩
  simp only [words,List.mem_flatMap]
  exact ⟨a,pair a,b,pair b,c,pair c,d,pair d,e,pair e,f,pair f,g,pair g,h,pair h,by simp⟩
def grid := (List.range 13).flatMap fun (i : Nat) =>
  (List.range 13).map fun (j : Nat) => ((i:Int)-6,(j:Int)-6)
def high (p : Int × Int) : Bool := decide (p.1 ≤ 3 ∧ p.2 ≤ 3 ∧ -p.1-p.2 ≤ 3)
def low (p : Int × Int) : Bool := high (-p.1,-p.2)
theorem box (x y : Int) :
    (x,y) ∈ grid ↔ -6 ≤ x ∧ x ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 := by
  simp [grid, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨i,hi,j,hj,hx,hy⟩
    omega
  · intro h
    exact ⟨(x+6).toNat,by omega,(y+6).toNat,by omega,by omega,by omega⟩
theorem grid_spec (x y : Int) :
    ((high (x,y) && low (x,y)) = true ↔ Orbit.disk 3 (x,y,-x-y)) ∧
    ((high (x,y) || low (x,y)) = true → (x,y) ∈ grid) := by
  rw [box]
  simp [high, low, Orbit.disk]
  omega
theorem exact_grid :
    grid.Nodup ∧ (grid.filter high).length = 55 ∧ (grid.filter low).length = 55 ∧
    (grid.filter fun p => high p && low p).length = 37 ∧
    (grid.filter fun p => high p || low p).length = 73 ∧
    (grid.filter fun p => high p && !low p).length = 18 ∧
    (grid.filter fun p => low p && !high p).length = 18 := by decide +kernel
end ROVGRID.Five
