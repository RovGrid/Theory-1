import Std

/- Source: rg_extract/ROVGRID-Geometry-Lab/Geometry.lean -/
section
-- Bezout

namespace ROVGRID.Bezout
open Lean.Grind
set_option maxHeartbeats 4000000

section Identities
variable {K : Type} [CommRing K]
def C (x : K) := (x-1)^6+(x-1)^3-2*(x*(x-1))^2
def E (x : K) := 3*((x+1)^5-(x-1)^3*(2*(x-1)^3+1)) -
  2*(x*(x-1))^2*((x*(x-1))^2+1)
def D (x : K) := x*(x-3)
def P (x : K) := 2*x^6-2*x^5+12*x^4-11*x^3+46*x^2-13*x+14
def U (x : K) := 2730*x^5-2990*x^4+15598*x^3-15341*x^2+59010*x-18008
def V (x : K) := 1365*x^3-4225*x^2+5329*x-2956

theorem factorC (x : K) : C x = D x*(x-1)^2*(x^2-x+1) := by
  unfold C D
  grind
theorem factorE (x : K) : E x = -(D x)*P x := by
  unfold E D P
  grind
theorem certificate (x : K) : U x*C x + V x*E x = 23376*D x := by
  unfold U V C E D
  grind
end Identities

section Selection
variable {K : Type} [Field K] [IsCharP K 0]
theorem closure (x : K) : (C x=0 ∧ E x=0) ↔ D x=0 := by
  constructor
  · intro h
    have t := certificate x
    rw [h.1,h.2] at t
    grind
  · intro h
    rw [factorC,factorE,h]
    grind
theorem solutions (x : K) : (C x=0 ∧ E x=0) ↔ x=0 ∨ x=3 := by
  rw [closure]
  unfold D
  grind
variable [LT K] [Std.Irrefl (α := K) (· < ·)]
theorem positive (x : K) (hx : 0<x) : (C x=0 ∧ E x=0) ↔ x=3 := by
  have nz : x≠0 := by
    intro h
    subst x
    exact Std.Irrefl.irrefl _ hx
  rw [solutions, or_iff_right nz]

theorem reconstruction (x : K) (hx : 0<x) (h : C x=0 ∧ E x=0) :
    let a := (x-1)^3
    let k := x*(x-1)
    let p := k^2+1
    let q := 2*k^2+1
    let r := 2*a^2+a+1
    let M := (x+1)^5
    let Q := a*(2*a+1)
    let R := M-Q
    x=3 ∧ a=8 ∧ k=6 ∧ p=37 ∧ q=73 ∧ r=137 ∧ M=1024 ∧ Q=136 ∧ R=888 ∧
    p*q=p+3*R := by
  have hx3 := (positive x hx).mp h
  subst x
  dsimp
  grind
end Selection
end ROVGRID.Bezout
namespace ROVGRID.Bezout
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
omit [IsCharP K 0] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem sos (x : K) : 4*P x =
  (2*x^3)^2+(2*x^2*(x-1))^2+11*(x*(2*x-1))^2+121*x^2+13*(2*x-1)^2+43 := by
  unfold P
  grind
omit [IsCharP K 0] in
theorem bound (x : K) : 43 ≤ 4*P x := by
  rw [sos]
  have sq (y : K) : 0 ≤ y^2 := OrderedRing.sq_nonneg
  have h1 := sq (2*x^3)
  have h2 := sq (2*x^2*(x-1))
  have h3 := sq (x*(2*x-1))
  have h4 := sq x
  have h5 := sq (2*x-1)
  grind
theorem onlyE (x : K) : E x=0 ↔ D x=0 := by
  have h := bound x
  rw [factorE]
  grind
end ROVGRID.Bezout

-- Selector
namespace ROVGRID.Cube
open Lean.Grind ROVGRID.Bezout
set_option maxHeartbeats 4000000

-- Dimension d. Vertices of a binary cube and signed coordinate facets.
def vertices (d : Nat) := 2^d
def facets (d : Nat) := 2*d
def tri (n : Nat) := n*(n+1)/2
def balance (d : Nat) := vertices d*(vertices d+1)=2*facets d^2

theorem twiceTri (n : Nat) : 2*tri n=n*(n+1) := by
  unfold tri
  have h : ∃ s, n*(n+1)=2*s := by
    by_cases e : n%2=0
    · refine ⟨(n/2)*(n+1), ?_⟩
      have hh : 2*(n/2)=n := by omega
      rw [← Nat.mul_assoc,hh]
    · refine ⟨n*((n+1)/2), ?_⟩
      have hh : 2*((n+1)/2)=n+1 := by omega
      rw [Nat.mul_left_comm,hh]
  obtain ⟨s,hs⟩ := h
  rw [hs]
  omega
theorem interpretation (d : Nat) : balance d ↔ tri (vertices d)=facets d^2 := by
  unfold balance
  rw [← twiceTri]
  omega

-- For d≥4, 2^d ≥ 4d. No search cutoff.
theorem growth (d : Nat) (h : d≥4) : 4*d ≤ vertices d := by
  unfold vertices
  obtain ⟨m,rfl⟩ : ∃ m, d=4+m := ⟨d-4, by omega⟩
  induction m with
  | zero => decide
  | succ n ih => rw [Nat.add_succ,Nat.pow_succ]; omega

theorem excess (d : Nat) (h : d≥4) : 2*facets d^2 < vertices d*(vertices d+1) := by
  have b := growth d h
  have m := Nat.mul_le_mul b b
  have t : 4*d*(4*d)=2*(2*facets d^2) := by unfold facets; grind
  rw [t] at m
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem dimension (d : Nat) : balance d ↔ d=3 := by
  by_cases h : d≥4
  · have m := excess d h
    unfold balance
    omega
  have t : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases t with rfl|rfl|rfl|rfl <;> unfold balance vertices facets <;> decide

-- Local rule for frames: two different axes, ordered, with no sign.
theorem frames (d : Nat) (h : d≥1) : d*(d-1)=facets d ↔ d=3 := by
  unfold facets
  rw [Nat.mul_comm 2 d]
  exact ⟨fun t => by have := Nat.mul_left_cancel h t; omega, by rintro rfl; decide⟩

section Bridge
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [IsCharP K 0]
theorem bridge (d : Nat) (x : K) (hx : x = Nat.cast d) (hd : d>0) :
    balance d ↔ C x=0 ∧ E x=0 := by
  rw [dimension,solutions]
  subst x
  constructor
  · rintro rfl; right; grind
  · rintro (h|h)
    · have := (IsCharP.natCast_eq_zero_iff (α:=K) 0 d).mp h
      omega
    · have he : Nat.cast d = (Nat.cast 3 : K) := h.trans (Semiring.natCast_eq_ofNat 3).symm
      have := (IsCharP.natCast_ext_iff (α:=K) 0).mp he
      omega
end Bridge
end ROVGRID.Cube

namespace ROVGRID.Cube
open Lean.Grind ROVGRID.Bezout
-- b symbols, a=b² points. All formulas are doubled to avoid truncated subtraction.
def slots (b : Nat) := b*(b*(b-1)/2)
def rows (b : Nat) := 2*b^2+b+1
def grid (b : Nat) := (2*(b-1))^2+1

theorem pairs (b : Nat) (h : 1≤b) : 2*slots b=b^2*(b-1) := by
  have w := twiceTri (b-1)
  unfold tri at w
  rw [Nat.sub_add_cancel h,Nat.mul_comm (b-1) b] at w
  unfold slots
  rw [Nat.mul_left_comm, w]
  grind

theorem linePartition (b : Nat) (h : 1≤b) :
    2*(slots b*(b+1))+b^2=b^4 := by
  rw [← Nat.mul_assoc, pairs b h]
  have eq : b-1+1=b := Nat.sub_add_cancel h
  generalize b-1=t at *
  rw [← eq]
  grind

theorem residual (b : Nat) (h : 1≤b) :
    b^5=tri (b^2)+slots b*rows b := by
  have w := twiceTri (b^2)
  have u := pairs b h
  have v : 2*(slots b*rows b) = b^2*(b-1)*rows b := by rw [← Nat.mul_assoc,u]
  have t : b^2*(b^2+1)+b^2*(b-1)*rows b = 2*b^5 := by
    unfold rows
    have eq : b-1+1=b := Nat.sub_add_cancel h
    generalize b-1=j at *
    rw [← eq]
    grind
  omega

theorem matchFactor (b : Int) :
    (2*(b-1))^2+1-(2*b^2+b+1)=(2*b-1)*(b-4) := by grind

theorem matchUnique (b : Nat) (hb : 2≤b) : rows b=grid b ↔ b=4 := by
  have e : b-1+1=b := Nat.sub_add_cancel (by omega)
  unfold rows grid
  generalize b-1=t at *
  rw [← e]
  have f : (2*t)^2+1+3*(2*t+1) = 2*(t+1)^2+(t+1)+1+t*(2*t+1) := by grind
  constructor
  · intro h
    have g : 3*(2*t+1)=t*(2*t+1) := by omega
    rw [Nat.mul_comm 3, Nat.mul_comm t (2*t+1)] at g
    have := Nat.mul_left_cancel (by omega) g
    omega
  · intro h
    have : t=3 := by omega
    subst t
    decide

theorem sameSelector (d : Nat) (h : d≥1) :
    (rows (d+1)=grid (d+1)) ↔ balance d := by
  rw [matchUnique (d+1) (by omega), dimension]
  omega

theorem counts (b : Nat) (h : 2≤b) (s : rows b=grid b) :
    b=4 ∧ b-1=3 ∧ tri (b^2)=136 ∧ slots b=24 ∧ rows b=37 ∧
    b^5=1024 ∧ slots b*rows b=888 ∧
    3*(slots b*rows b)=4*tri (tri (vertices (b-1))) ∧
    tri (2*rows b-1)=rows b+3*(slots b*rows b) := by
  have := (matchUnique b h).mp s
  subst b
  decide
end ROVGRID.Cube

namespace ROVGRID.Cube
-- Even-parity corners on a specified facet of a binary d-cube.
-- With one bit prescribed and d-2 free, the final bit is forced.
theorem facetCriterion (d : Nat) (hd : 2≤d) :
    2^(d-2)=2 ↔ d=3 := by
  constructor
  · intro h
    by_cases g : d=2
    · subst d; contradiction
    by_cases t : 4≤d
    · have p := Nat.pow_le_pow_right (show 0<2 by decide) (show 2≤d-2 by omega)
      omega
    omega
  · rintro rfl; decide

-- Dimension-free construction: completing bits with a parity bit.
def parity (l : List Bool) := l.foldr Bool.xor false
def closeBits (sign : Bool) (tail : List Bool) := sign :: (sign ^^ parity tail) :: tail
theorem parityComplete (sign : Bool) (tail : List Bool) (last : Bool) :
    parity (sign::last::tail)=false ↔ (sign::last::tail)=closeBits sign tail := by
  change (sign ^^ (last ^^ parity tail))=false ↔ _
  unfold closeBits
  cases sign <;> cases last <;> cases h : parity tail <;> simp

def lists : Nat → List (List Bool)
| 0 => [[]]
| n+1 => (lists n).flatMap (fun l => [false::l,true::l])
theorem binaryLength (n : Nat) : (lists n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have t (l : List (List Bool)) :
        (l.flatMap (fun a => [false::a,true::a])).length=l.length*2 := by
      induction l with
      | nil => rfl
      | cons a l hh => simp [hh]; omega
    rw [lists,t,ih,Nat.pow_succ]
theorem binaryAll (n : Nat) (l : List Bool) :
    l ∈ lists n ↔ l.length=n := by
  induction n generalizing l with
  | zero => simp [lists]
  | succ n ih =>
    cases l with
    | nil => simp [lists]
    | cons a l => cases a <;> simp [lists,ih]
end ROVGRID.Cube
namespace ROVGRID.Cube
theorem binaryDistinct (n : Nat) : (lists n).Nodup := by
  induction n with
  | zero => simp [lists]
  | succ n ih =>
    have t (l : List (List Bool)) (h : l.Nodup) :
        (l.flatMap (fun a => [false::a,true::a])).Nodup := by
      induction l with
      | nil => simp
      | cons a l hh =>
        have p := List.nodup_cons.mp h
        simp [p.1,hh p.2]
    exact t _ ih
def onFacet (d : Nat) (s : Bool) := (lists (d-2)).map (closeBits s)
theorem facetCount (d : Nat) (hd : d≥2) (s : Bool) :
    (onFacet d s).Nodup ∧ ((onFacet d s).length=2 ↔ d=3) := by
  constructor
  · have t (l : List (List Bool)) (h : l.Nodup) : (l.map (closeBits s)).Nodup := by
      induction l with
      | nil => simp
      | cons a l ih =>
        have p := List.nodup_cons.mp h
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih p.2⟩
        intro e
        obtain ⟨b,m,g⟩ := List.mem_map.mp e
        simp [closeBits] at g
        exact p.1 (g.2 ▸ m)
    exact t _ (binaryDistinct _)
  · simp [onFacet,binaryLength,facetCriterion d hd]
theorem facetAll (d : Nat) (hd : d≥2) (s t : Bool) (w : List Bool) :
    s::t::w ∈ onFacet d s ↔ (s::t::w).length=d ∧ parity (s::t::w)=false := by
  rw [parityComplete]
  simp [onFacet,binaryAll,closeBits]
  grind
end ROVGRID.Cube

-- Power
namespace ROVGRID.Cube
set_option maxHeartbeats 5000000
theorem oddDiv (s k : Nat) (o : s%2=1) (h : s ∣ 2^k) : s=1 := by
  have cop : s.Coprime 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec 2 s, o]
    simp
  exact (cop.pow_right k).eq_one_of_dvd h

theorem peel (k n u : Nat) (odd : u%2=1) (h : n*n=2^k*u) :
    ∃ t, t*t=u := by
  match k with
  | 0 => exact ⟨n, by simpa using h⟩
  | 1 =>
    have t := congrArg (· % 4) h
    rw [Nat.mul_mod n, Nat.mul_mod (2^1)] at t
    have : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases this with e|e|e|e <;> rw [e] at t <;> omega
  | j+2 =>
    have e : n%2=0 := by
      have t := congrArg (· % 2) h
      rw [Nat.mul_mod n, Nat.pow_succ] at t
      have g : 2^(j+1)*2*u=2*(2^(j+1)*u) := by grind
      rw [g] at t
      apply Classical.byContradiction; intro hn
      have w : n%2=1 := by omega
      rw [w] at t
      omega
    obtain ⟨m,hm⟩ : ∃ m, n=2*m := ⟨n/2,by omega⟩
    apply peel j m u odd
    apply Nat.mul_left_cancel (show 0<4 by decide)
    rw [hm,Nat.pow_add] at h
    grind

theorem consecutive (s k : Nat) (h : s*(s+1)=2^k) : s=1 := by
  by_cases he : s%2=1
  · exact oddDiv s k he (by rw [← h]; exact Nat.dvd_mul_right _ _)
  have v := oddDiv (s+1) k (by omega) (by rw [← h]; exact Nat.dvd_mul_left _ _)
  have p := Nat.pow_pos (n:=k) (show 0<2 by decide)
  have : s=0 := by omega
  subst s
  simp at h
  omega

theorem powerSquare (k n : Nat) (h : n*n=2^k*(2*2^k+1)) : 2^k=4 ∧ n=6 := by
  obtain ⟨t,ht⟩ := peel k n _ (by omega) h
  have e : t%2=1 := by
    have g := congrArg (· % 2) ht
    rw [Nat.mul_mod t] at g
    apply Classical.byContradiction; intro hn
    have w : t%2=0 := by omega
    rw [w] at g
    omega
  obtain ⟨s,hs⟩ : ∃ s, t=2*s+1 := ⟨t/2,by omega⟩
  rw [hs] at ht
  have g : (2*s+1)*(2*s+1)=4*(s*(s+1))+1 := by grind
  have f : 2^k=2*(s*(s+1)) := by omega
  cases k with
  | zero => simp at f; omega
  | succ j =>
    rw [Nat.pow_succ] at f
    have w := consecutive s j (by omega)
    subst s
    have h4 : 2^(j+1)=4 := by rw [Nat.pow_succ]; omega
    rw [h4] at h
    exact ⟨h4,Nat.mul_self_inj.mp h⟩
end ROVGRID.Cube
namespace ROVGRID.Cube
set_option maxHeartbeats 3000000
def admissible (b : Nat) := (∃ j : Nat, b=2^j) ∨ b%2=1

theorem squareFactors (b n : Nat) (hb : b>0) (h : n*n=b*(2*b+1)) :
    ∃ s t : Nat, b=s*s ∧ 2*b+1=t*t := by
  let g := b.gcd n
  let s := b/g
  let t := n/g
  have pos : 0<g := Nat.gcd_pos_of_pos_left n hb
  have bs : s*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_left b n)
  have nt : t*g=n := Nat.div_mul_cancel (Nat.gcd_dvd_right b n)
  have co : s.Coprime t := Nat.coprime_div_gcd_div_gcd pos
  have cg : g.Coprime (2*b+1) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec g,← bs]
    rw [← Nat.mul_assoc,Nat.mul_add_mod_self_right]
    exact (Nat.gcd_rec g 1).symm.trans (Nat.gcd_one_right g)
  have eq : g*t^2=s*(2*b+1) := by
    apply Nat.mul_right_cancel pos
    calc
      _ = t*g*(t*g) := by grind
      _ = b*(2*b+1) := by rw [nt,h]
      _ = s*(2*b+1)*g := by rw [← bs]; grind
  have sg := (co.pow_right 2).dvd_of_dvd_mul_right (show s ∣ g*t^2 by rw [eq]; exact Nat.dvd_mul_right _ _)
  have gs := cg.dvd_of_dvd_mul_right (show g ∣ s*(2*b+1) by rw [← eq]; exact Nat.dvd_mul_right _ _)
  have se := Nat.dvd_antisymm sg gs
  rw [se] at bs eq
  exact ⟨g,t,bs.symm,by rw [← Nat.mul_left_cancel pos eq]; grind⟩

theorem oddImpossible (b n : Nat) (hb : b%2=1) (h : n*n=b*(2*b+1)) :
    False := by
  obtain ⟨s,t,bs,ht⟩ := squareFactors b n (by omega) h
  have check (x : Nat) : x*x%4=0 ∨ x*x%4=1 := by
    rw [Nat.mul_mod]
    have e : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
    rcases e with g|g|g|g <;> rw [g] <;> decide
  have := check t
  omega

theorem anySquare (b n : Nat) (hb : admissible b) :
    rows b = 1+n*n ↔ b=4 ∧ n=6 := by
  constructor
  · intro h
    have eq : rows b=b*(2*b+1)+1 := by unfold rows; grind
    rw [eq] at h
    have t : n*n=b*(2*b+1) := by omega
    rcases hb with ⟨j,rfl⟩|odd
    · exact powerSquare j n t
    · exact False.elim (oddImpossible b n odd t)
  · rintro ⟨rfl,rfl⟩; decide

theorem counter : rows 144 = 1+204*204 ∧ rows 4900 = 1+6930*6930 := by decide

theorem pellStep (b n : Nat) (h : rows b=1+n*n) :
    rows (17*b+12*n+4) = 1+(24*b+17*n+6)*(24*b+17*n+6) := by
  unfold rows at *
  grind

theorem fullChain (b n : Nat) (hb : admissible b) (h : rows b=1+n*n) :
    let d := b-1
    let p := rows b
    let q := 2*p-1
    let R := slots b*p
    d=3 ∧ n=facets d ∧ balance d ∧ tri (vertices d)=n*n ∧
    p=37 ∧ q=73 ∧ R=888 ∧ tri (b^2)=136 ∧ b^5=R+tri (b^2) ∧
    3*R=4*tri (tri (vertices d)) ∧ p*q=p+3*R ∧ tri q=p*q := by
  obtain ⟨rfl,rfl⟩ := (anySquare b n hb).mp h
  unfold balance vertices facets
  decide
end ROVGRID.Cube

-- Shared
namespace ROVGRID.Cube
open Lean.Grind ROVGRID.Bezout
set_option maxHeartbeats 5000000

def edges (b : Nat) := b*(b-1)/2
def shared (b : Nat) := rows b = 1+edges b^2

theorem twiceEdges (b : Nat) (hb : 1≤b) : 2*edges b=b*(b-1) := by
  have w := twiceTri (b-1)
  unfold tri at w
  rw [Nat.sub_add_cancel hb,Nat.mul_comm (b-1) b] at w
  exact w

theorem triangleRows (b : Nat) : rows b = 1+tri (2*b) := by
  have w := twiceTri (2*b)
  have t : 2*b*(2*b+1)=2*(2*b^2+b) := by grind
  unfold rows
  omega

-- Signed defect, expressed additively over N to avoid truncated subtraction.
theorem defect (b : Nat) (hb : 1≤b) :
    4*edges b^2 + 4*b*(b+1)^2 =
    4*(2*b^2+b) + b*(b*(b+1)^2) := by
  have q := twiceEdges b hb
  have e : 4*edges b^2 = (b*(b-1))^2 := by rw [← q]; grind
  rw [e]
  have w : b-1+1=b := Nat.sub_add_cancel hb
  generalize b-1=t at *
  rw [← w]
  grind

theorem sharedUnique (b : Nat) (hb : 1≤b) : shared b ↔ b=4 := by
  constructor
  · intro h
    unfold shared rows at h
    have f := defect b hb
    rw [Nat.mul_assoc 4 b] at f
    have p : 0 < b*(b+1)^2 := Nat.mul_pos hb (Nat.pow_pos (by omega))
    apply Nat.mul_right_cancel p
    omega
  · rintro rfl
    unfold shared
    decide

-- Double counting: a slot and a different symbol encode two edges and an orientation.
theorem ratioLaw (b : Nat) (hb : 1≤b) :
    (b-1)*(slots b*rows b) = 2*edges b^2*rows b := by
  change (b-1)*(b*edges b*rows b) = _
  calc
    _ = (b*(b-1))*edges b*rows b := by grind
    _ = _ := by rw [← twiceEdges b hb]; grind

theorem generalNested (b : Nat) (hb : 1≤b) (h : shared b) :
    (b-1)*(slots b*rows b)=4*tri (tri (2*b)) := by
  have w := triangleRows b
  unfold shared at h
  have he : edges b^2=tri (2*b) := by omega
  rw [ratioLaw b hb,he,w]
  have v := twiceTri (tri (2*b))
  grind

theorem choose (b : Nat) (hb : 2≤b) :
    shared b ↔ balance (b-1) := by
  rw [sharedUnique b (by omega), dimension]
  omega

attribute [local instance] Semiring.natCast
theorem equivalence {K : Type} [Field K] [IsCharP K 0] (b : Nat) (hb : 2≤b) :
    shared b ↔ C (Nat.cast (b-1) : K)=0 ∧ E (Nat.cast (b-1) : K)=0 := by
  rw [choose b hb]
  exact bridge (b-1) _ rfl (by omega)

theorem numerical (b : Nat) (hb : 2≤b) (h : shared b) :
    let d := b-1
    let p := rows b
    let q := 2*p-1
    let R := slots b*p
    b=4 ∧ d=3 ∧ 2*b=vertices d ∧ edges b=facets d ∧
    edges b=d*(d-1) ∧ tri (2*b)=36 ∧ tri (tri (2*b))=666 ∧
    slots b=24 ∧ p=37 ∧ q=73 ∧ R=888 ∧ tri (b^2)=136 ∧
    b^5=1024 ∧ 3*R=4*666 ∧ p*q=2701 ∧ p*q=p+3*R := by
  have := (sharedUnique b (by omega)).mp h
  subst b
  decide

-- Alternative pair types give different answers.
theorem orderedControl : rows 4 ≠ 1+(4*(4-1))^2 ∧
    rows 4 ≠ 1+(tri 4)^2 ∧ rows 3 ≠ 1+(edges 3)^2 := by decide
end ROVGRID.Cube

namespace ROVGRID.Cube
open Lean.Grind ROVGRID.Bezout
-- Compare the new defect with the original polynomials without substituting the root.
variable {K : Type} [CommRing K]
def mismatch (b : K) := (b*(b-1))^2-4*b*(2*b+1)
theorem factorMismatch (b : K) : mismatch b=b*(b+1)^2*(b-4) := by
  unfold mismatch
  grind
theorem transport (x : K) :
    (x+1)*(x+2)^2*D x = x*mismatch (x+1) := by
  unfold D mismatch
  grind
theorem transferC (x : K) :
    (x+1)*(x+2)^2*C x=x*mismatch (x+1)*(x-1)^2*(x^2-x+1) := by
  rw [factorC]
  have h := transport x
  grind
theorem transferE (x : K) :
    (x+1)*(x+2)^2*E x= -(x*mismatch (x+1))*P x := by
  rw [factorE]
  have h := transport x
  grind
end ROVGRID.Cube

-- Chart
namespace ROVGRID.Chart
set_option maxHeartbeats 5000000
abbrev W := Nat × Nat × Nat × Nat × Nat
abbrev Slot := Nat × Nat × Nat
inductive Level where
 | center
 | short (l : Nat)
 | long (sign : Bool) (k l : Nat)
deriving DecidableEq
def wordOK (b : Nat) (w : W) :=
  let (i,j,c,k,l) := w
  i<b ∧ j<b ∧ c<b ∧ k<b ∧ l<b
def valid (b : Nat) (z : Slot × Level) : Prop :=
  let ((j,u,v),r) := z
  j<b ∧ u<v ∧ v<b ∧ match r with
    | .center => True
    | .short l => l<b
    | .long _ k l => k<b ∧ l<b
def pack (b : Nat) (w : W) : Option (Slot × Level) :=
  let (i,j,c,k,l) := w
  if c>0 then
    if i+c<b then some ((j,i,i+c),.long false k l)
    else some ((j,i+c-b,i),.long true k l)
  else if k<i then some ((j,k,i),.short l)
  else if k=i ∧ l<j then some ((i,l,j),.center)
  else none
def unpack (b : Nat) (z : Slot × Level) : W :=
  let ((j,u,v),r) := z
  match r with
  | .center => (j,v,0,j,u)
  | .short l => (v,j,0,u,l)
  | .long false k l => (u,j,v-u,k,l)
  | .long true k l => (v,j,b+u-v,k,l)

theorem kept (b i j c k l : Nat) :
    pack b (i,j,c,k,l)=none ↔ c=0 ∧ (i<k ∨ (i=k ∧ j≤l)) := by
  simp [pack]; grind

theorem forward (b : Nat) (w : W) (hw : wordOK b w) (z : Slot × Level)
    (hz : pack b w=some z) : valid b z ∧ unpack b z=w := by
  rcases w with ⟨i,j,c,k,l⟩
  simp [wordOK] at hw
  simp only [pack] at hz
  split at hz <;> split at hz
  all_goals try split at hz
  all_goals simp at hz
  all_goals subst z; simp [valid,unpack]; omega

theorem backward (b : Nat) (z : Slot × Level) (h : valid b z) :
    wordOK b (unpack b z) ∧ pack b (unpack b z)=some z := by
  rcases z with ⟨⟨j,u,v⟩,r⟩
  cases r with
  | center => simp [valid,wordOK,pack,unpack] at *; grind
  | short l => simp [valid,wordOK,pack,unpack] at *; grind
  | long s k l => cases s <;> simp [valid,wordOK,pack,unpack] at * <;> grind
end ROVGRID.Chart

-- Symmetry
namespace ROVGRID.Symmetry
set_option maxHeartbeats 10000000
abbrev Vertex := Bool × Bool × Bool
abbrev Face := Fin 3 × Bool
def turn (x : Vertex) : Vertex := (x.2.1,x.2.2,x.1)
def spin (y : Face) : Face := (y.1+1,y.2)
def spinPair (z : Face × Face) := (spin z.1,spin z.2)
theorem free : ∀ z : Face × Face, spinPair z≠z ∧
    spinPair (spinPair (spinPair z))=z := by
  have p : ∀ i : Fin 3, i+1 ≠ i ∧ i+1+1+1=i := by decide
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩
  simp [spinPair,spin,(p i).1,(p i).2,(p j).2]

-- Even on ordered inputs a putative equivariant function is impossible.
-- An unordered-pair map would lift to one by forgetting the input order.
theorem noMap (f : Vertex → Vertex → Face × Face) :
    ¬ (∀ x y, f (turn x) (turn y)=spinPair (f x y)) := by
  intro h
  let o : Vertex := (false,false,false)
  exact (free (f o o)).1 (h o o).symm

def label (z : Face × Face) : Fin 3 × Bool × Bool :=
  (z.2.1-z.1.1,z.1.2,z.2.2)
def equivalent (x y : Face × Face) : Bool :=
  decide (y=x ∨ y=spinPair x ∨ y=spinPair (spinPair x))
theorem classify : ∀ x y : Face × Face,
    label x=label y ↔ equivalent x y=true := by
  have p : ∀ i j k l : Fin 3, j-i=l-k ↔
    (k=i ∧ l=j) ∨ (k=i+1 ∧ l=j+1) ∨ (k=i+1+1 ∧ l=j+1+1) := by decide
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ ⟨⟨k,c⟩,⟨l,d⟩⟩
  simp [label,equivalent,spinPair,spin,p]
  grind

theorem onto (u : Fin 3 × Bool × Bool) :
    label ((0,u.2.1),(u.1,u.2.2))=u := by
  have p : ∀ i : Fin 3, i-0=i := by decide
  simp [label,p]

-- The distinguished row cannot be identified with an individual off-diagonal
-- pair in a way invariant under all permutations of the alphabet.
theorem noPairChoice (a b : Nat) (c : Nat) (hc : c≠a ∧ c≠b) :
    let swap := fun x : Nat => if x=a then c else if x=c then a else x
    (∀ x, swap (swap x)=x) ∧
    ¬ ((swap a=a ∧ swap b=b) ∨ (swap a=b ∧ swap b=a)) := by
  dsimp
  grind
end ROVGRID.Symmetry

-- Chain
namespace ROVGRID.Cube
open Lean.Grind ROVGRID.Bezout
set_option maxHeartbeats 5000000
def incident (d : Nat) := ∀ s, (onFacet d s).length=2
theorem choice (d : Nat) (hd : d≥2) :
    incident d ↔ d=3 := by
  constructor
  · intro h
    exact (facetCount d hd true).2.mp (h true)
  · exact fun h s => (facetCount d hd s).2.mpr h

attribute [local instance] Semiring.natCast
theorem main {K : Type} [Field K] [IsCharP K 0]
    (d : Nat) (hd : 2≤d) (x : K) (hx : x=Nat.cast d) :
    incident d ↔ C x=0 ∧ E x=0 := by
  rw [← bridge d x hx (by omega), choice d hd, dimension]

theorem incidenceToCounts (d : Nat) (hd : 2≤d) (h : incident d) :
    let b := 2^(d-1)
    let p := rows b
    let q := 2*p-1
    let R := slots b*p
    b=4 ∧ d=3 ∧ edges b=facets d ∧ tri (vertices d)=edges b^2 ∧
    shared b ∧ slots b=24 ∧ p=37 ∧ q=73 ∧ R=888 ∧
    tri (b^2)=136 ∧ b^5=1024 ∧ 3*R=4*tri (tri (vertices d)) ∧
    p*q=2701 ∧ p*q=p+3*R := by
  have e := (choice d hd).mp h
  subst d
  unfold shared
  decide

-- A pair of even vertices in dimension three determines one signed facet.
-- Codes 0,1,2,3 stand for 000,011,101,110.
def bit (v : Fin 4) (i : Fin 3) : Bool :=
  if i=0 then decide (v.val≥2) else if i=1 then decide (v.val%2=1)
  else decide (v.val=1 ∨ v.val=2)
def common (u v : Fin 4) := (List.finRange 3).filter (fun i => bit u i == bit v i)
theorem edgeFace : ∀ u v : Fin 4, u≠v → (common u v).length=1 := by decide +kernel
theorem faceEdge : ∀ i : Fin 3, ∀ s : Bool,
    ((List.finRange 4).filter (fun u => bit u i == s)).length=2 := by decide +kernel
theorem parityCheck : ∀ u : Fin 4, parity [bit u 0,bit u 1,bit u 2]=false := by decide
theorem distinctBits : ∀ u v : Fin 4, bit u 0=bit v 0 → bit u 1=bit v 1 → u=v := by decide
end ROVGRID.Cube

#print axioms ROVGRID.Bezout.factorC
#print axioms ROVGRID.Bezout.factorE
#print axioms ROVGRID.Bezout.certificate
#print axioms ROVGRID.Bezout.closure
#print axioms ROVGRID.Bezout.solutions
#print axioms ROVGRID.Bezout.positive
#print axioms ROVGRID.Bezout.reconstruction
#print axioms ROVGRID.Bezout.sos
#print axioms ROVGRID.Bezout.bound
#print axioms ROVGRID.Bezout.onlyE
#print axioms ROVGRID.Cube.twiceTri
#print axioms ROVGRID.Cube.interpretation
#print axioms ROVGRID.Cube.growth
#print axioms ROVGRID.Cube.excess
#print axioms ROVGRID.Cube.dimension
#print axioms ROVGRID.Cube.frames
#print axioms ROVGRID.Cube.bridge
#print axioms ROVGRID.Cube.pairs
#print axioms ROVGRID.Cube.linePartition
#print axioms ROVGRID.Cube.residual
#print axioms ROVGRID.Cube.matchFactor
#print axioms ROVGRID.Cube.matchUnique
#print axioms ROVGRID.Cube.sameSelector
#print axioms ROVGRID.Cube.counts
#print axioms ROVGRID.Cube.facetCriterion
#print axioms ROVGRID.Cube.parityComplete
#print axioms ROVGRID.Cube.binaryLength
#print axioms ROVGRID.Cube.binaryAll
#print axioms ROVGRID.Cube.binaryDistinct
#print axioms ROVGRID.Cube.facetCount
#print axioms ROVGRID.Cube.facetAll
#print axioms ROVGRID.Cube.oddDiv
#print axioms ROVGRID.Cube.peel
#print axioms ROVGRID.Cube.consecutive
#print axioms ROVGRID.Cube.powerSquare
#print axioms ROVGRID.Cube.squareFactors
#print axioms ROVGRID.Cube.oddImpossible
#print axioms ROVGRID.Cube.anySquare
#print axioms ROVGRID.Cube.counter
#print axioms ROVGRID.Cube.pellStep
#print axioms ROVGRID.Cube.fullChain
#print axioms ROVGRID.Cube.twiceEdges
#print axioms ROVGRID.Cube.triangleRows
#print axioms ROVGRID.Cube.defect
#print axioms ROVGRID.Cube.sharedUnique
#print axioms ROVGRID.Cube.ratioLaw
#print axioms ROVGRID.Cube.generalNested
#print axioms ROVGRID.Cube.choose
#print axioms ROVGRID.Cube.equivalence
#print axioms ROVGRID.Cube.numerical
#print axioms ROVGRID.Cube.orderedControl
#print axioms ROVGRID.Cube.factorMismatch
#print axioms ROVGRID.Cube.transport
#print axioms ROVGRID.Cube.transferC
#print axioms ROVGRID.Cube.transferE
#print axioms ROVGRID.Chart.kept
#print axioms ROVGRID.Chart.forward
#print axioms ROVGRID.Chart.backward
#print axioms ROVGRID.Symmetry.free
#print axioms ROVGRID.Symmetry.noMap
#print axioms ROVGRID.Symmetry.classify
#print axioms ROVGRID.Symmetry.onto
#print axioms ROVGRID.Symmetry.noPairChoice
#print axioms ROVGRID.Cube.choice
#print axioms ROVGRID.Cube.main
#print axioms ROVGRID.Cube.incidenceToCounts
#print axioms ROVGRID.Cube.edgeFace
#print axioms ROVGRID.Cube.faceEdge
#print axioms ROVGRID.Cube.parityCheck
#print axioms ROVGRID.Cube.distinctBits
end
