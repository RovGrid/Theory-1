import Lean

/- ROVGRID JUDGE historical audit: independently verified selected exact
   arithmetic consequences; graph topology and geometric identifications
   remain separate. Original 94 modules unchanged. -/
namespace ROVGRID.JudgeIndependent
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def gridValue (n q : Nat) := n*q*(q+1)^(n-1)

theorem grid_selector (n q : Nat) (hn : 0<n) (hq : 0<q) :
    gridValue n q = 54 ↔ (n=1 ∧ q=54) ∨ (n=3 ∧ q=2) := by
  constructor
  · intro h
    have hp : 0 < (q+1)^(n-1) := Nat.pow_pos (by omega)
    have hm := Nat.le_mul_of_pos_right (n*q) hp
    change n*q*(q+1)^(n-1) = 54 at h
    have hb : n*q ≤ 54 := by omega
    have hnb : n ≤ 54 := Nat.le_trans (Nat.le_mul_of_pos_right n hq) hb
    have hqb : q ≤ 54 := Nat.le_trans (Nat.le_mul_of_pos_left q hn) hb
    have cert : ∀ i j : Fin 55, 0<i.val → 0<j.val →
        gridValue i.val j.val=54 →
        (i.val=1 ∧ j.val=54) ∨ (i.val=3 ∧ j.val=2) := by decide +kernel
    exact cert ⟨n,by omega⟩ ⟨q,by omega⟩ hn hq (by simpa [gridValue] using h)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem half_row_selector (n : Nat) :
    n * 3^(n-1) = 3^n ↔ n=3 := by
  constructor
  · intro h
    have hn : 0 < n := by
      cases n with
      | zero => simp at h
      | succ n => omega
    have he : 3^n = 3^(n-1)*3 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp [Nat.pow_succ]
    rw [he, Nat.mul_comm (3^(n-1)) 3] at h
    exact Nat.mul_right_cancel (Nat.pow_pos (by decide)) h
  · rintro rfl
    decide

theorem complete_bipartite_selection (n : Nat) (hn : 0<n) :
    n^3 = 16*n^2 ↔ n=16 := by
  constructor
  · intro h
    have hn2 : 0 < n^2 := Nat.pow_pos hn
    have hh : n^2*n = n^2*16 := by grind
    exact Nat.mul_left_cancel hn2 hh
  · rintro rfl
    decide

theorem cycle_rank_binary_unique (r s : Nat) (hr : 0<r) (hs : 0<s) :
    (2^r-1)*(2^s-1)=889 ↔ (r=3 ∧ s=7) ∨ (r=7 ∧ s=3) := by
  constructor
  · intro h
    have hr2 : 2 ≤ 2^r := Nat.pow_le_pow_right (n:=2) (by decide) hr
    have hs2 : 2 ≤ 2^s := Nat.pow_le_pow_right (n:=2) (by decide) hs
    have hR := Nat.le_mul_of_pos_right (2^r-1) (by omega : 0<2^s-1)
    have hS := Nat.le_mul_of_pos_left (2^s-1) (by omega : 0<2^r-1)
    have hrl : r<10 := by
      by_cases hh : 10 ≤ r
      · have hm := Nat.pow_le_pow_right (n:=2) (by decide) hh
        omega
      · omega
    have hsl : s<10 := by
      by_cases hh : 10 ≤ s
      · have hm := Nat.pow_le_pow_right (n:=2) (by decide) hh
        omega
      · omega
    have cert : ∀ i j : Fin 10, 0<i.val → 0<j.val →
        (2^i.val-1)*(2^j.val-1)=889 →
        (i.val=3 ∧ j.val=7) ∨ (i.val=7 ∧ j.val=3) := by decide +kernel
    exact cert ⟨r,hrl⟩ ⟨s,hsl⟩ hr hs h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

def T (n : Rat) := n*(n+1)/2
def Tet (n : Rat) := n*(n+1)*(n+2)/6

theorem triangular_consecutive (n : Rat) : T n + T (n-1) = n^2 := by
  unfold T
  grind

theorem tetra_ratio (n : Rat) (hn : 0<n) : Tet n / T n = (n+2)/3 := by
  have h1 : n ≠ 0 := by grind
  have h2 : n+1 ≠ 0 := by grind
  have h : T n ≠ 0 := by unfold T; grind
  unfold Tet T at *
  grind

theorem tetra_select (n : Rat) (hn : 0<n) :
    Tet n=6*T n ↔ n=16 := by
  constructor
  · intro h
    have ht := tetra_ratio n hn
    have h1 : n ≠ 0 := by grind
    have h2 : n+1 ≠ 0 := by grind
    have hnonzero : T n ≠ 0 := by unfold T; grind
    rw [h] at ht
    grind
  · rintro rfl
    unfold T Tet
    grind

theorem tetra_values : T 16=136 ∧ Tet 16=816 := by unfold T Tet; grind

theorem shared_face_identity (S x y p : Int) :
    (p+x*(S-x))-(p+y*(S-y))=(x-y)*(S-x-y) := by grind

theorem shared_face_classification (S x y p : Int) (hne : x≠y) :
    p+x*(S-x)=p+y*(S-y) ↔ x+y=S := by
  constructor
  · intro h
    have hh : (x-y)*(S-x-y)=0 := by rw [← shared_face_identity S x y p]; omega
    rcases Int.mul_eq_zero.mp hh with hh|hh <;> omega
  · intro h
    grind

theorem cuboid_scaling (a b c t : Int) :
    (1+a*t)*(1+b*t)*(1+c*t)=
      1+(a+b+c)*t+(a*b+a*c+b*c)*t^2+a*b*c*t^3 := by grind

theorem cut_surface (a b c u : Int) :
    2*(a*b+a*u+b*u) + 2*(a*b+a*(c-u)+b*(c-u)) =
      2*(a*b+a*c+b*c) + 2*a*b := by grind

-- Integer ternary-grid coordinates are digit indices 0,1,2 (translations of -1,0,1).
def middleCount (i : Nat) : Nat :=
  ((List.range 3).filter fun k => (i / 3^k) % 3 == 1).length

def cubeLayer (k : Nat) : List Nat :=
  (List.range 27).filter fun i => middleCount i == k

def antipodalRepLayer (k : Nat) : List Nat :=
  (cubeLayer k).filter fun i => i < 26-i

theorem ternary_reflection : ∀ i : Fin 27,
    26-(26-i.val)=i.val ∧ middleCount (26-i.val)=middleCount i.val ∧
    (26-i.val=i.val ↔ i.val=13) := by decide +kernel

theorem ternary_layer_counts :
    (List.range 4).map (fun k => (cubeLayer k).length) = [8,12,6,1] := by decide +kernel

theorem ternary_antipodal_counts :
    (List.range 4).map (fun k => (antipodalRepLayer k).length) = [4,6,3,0] := by decide +kernel

theorem ternary_cumulative_container :
    let a := (antipodalRepLayer 0).length
    let b := a+(antipodalRepLayer 1).length
    let c := b+(antipodalRepLayer 2).length
    (a,b,c)=(4,10,13) ∧ (2*a,2*b,2*c)=(8,20,26) ∧
    2*a+2*b+2*c=54 ∧ 4*(a*b+a*c+b*c)=888 := by decide +kernel

#print axioms ternary_reflection
#print axioms ternary_layer_counts
#print axioms ternary_antipodal_counts
#print axioms ternary_cumulative_container

-- General polygonal count relation: the number of sectors is not fixed.
theorem sector_balance (m A : Rat) :
    2*(1+m*A*(A-1)/2-1-m*A)=m*A*(A-3) := by grind

theorem sector_selector (m A : Rat) (hm : 0<m) (ha : 0<A) :
    1+m*A*(A-1)/2-1=m*A ↔ A=3 := by
  constructor
  · intro h
    have hm0 : m ≠ 0 := by grind
    have ha0 : A ≠ 0 := by grind
    have hz : m*A*(A-3)=0 := by rw [← sector_balance]; grind
    grind
  · rintro rfl
    grind

-- Counts from the gate action, once the fixed-point data are established.
theorem gate_size_classification (k e s t : Int)
    (hfix : 3*e+2*s=3*k)
    (hcount : e+2*s+4*t=k*(2*k-1)) :
    2*s=3*(k-e) ∧ 2*t=k*(k-2)+e := by grind

-- Uniform alphabet index displacement. S and U denote original and rotated sums.
theorem nested_alphabet_conservation (k l L R S U d : Int)
    (h : U-S=k*(L-R)) :
    (U+(l-k)*L+d)-(S+(l-k)*R+d)=l*(L-R) := by grind

#print axioms sector_balance
#print axioms sector_selector
#print axioms gate_size_classification
#print axioms nested_alphabet_conservation

#print axioms grid_selector
#print axioms half_row_selector
#print axioms complete_bipartite_selection
#print axioms cycle_rank_binary_unique
#print axioms triangular_consecutive
#print axioms tetra_ratio
#print axioms tetra_select
#print axioms tetra_values
#print axioms shared_face_identity
#print axioms shared_face_classification
#print axioms cuboid_scaling
#print axioms cut_surface
end ROVGRID.JudgeIndependent
