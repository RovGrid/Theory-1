import Mathlib

/- ROVGRID_IntegralCuboidClosure | Lab | 4b3a11a915db7560391897a77cd7f43f21a91fa3 | ROVGRID_IntegralCuboidClosure.lean | historical check 49344500744 -/
section
namespace ROVGRID.IntegralCuboidClosure
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 4096

-- Explicit structural construction; no name or individual face is input.
def D : Nat := 1 + 3
def X : Nat := D^2
def Q : Nat := X + (X^2-X)/2
def M : Nat := D * X^2
def N : Nat := M-Q

theorem first_distinction : D=4 ∧ X=16 ∧ Q=136 ∧ M=1024 ∧ N=888 := by decide

def admissible (a b c : Nat) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a*b+a*c+b*c=N

-- Unordered cuboids are represented by their sorted positive dimensions.
def triples : List (Nat × Nat × Nat) :=
  [(1,6,126),(2,2,221),(3,10,66),(3,20,36),
   (4,4,109),(5,6,78),(6,6,71),(6,8,60),
   (6,15,38),(6,16,36),(6,22,27),(8,9,48),
   (8,20,26),(9,10,42),(10,16,28),(12,12,31)]

theorem finite_bounds (a b c : Nat) (h : admissible a b c) :
    a ≤ 17 ∧ b ≤ 29 := by
  rcases h with ⟨ha,hab,hbc,h⟩
  change a*b+a*c+b*c=888 at h
  have h1 : a*a ≤ a*b := Nat.mul_le_mul_left a hab
  have h2 : a*a ≤ a*c := Nat.mul_le_mul_left a (le_trans hab hbc)
  have h3 : a*a ≤ b*c := Nat.mul_le_mul hab (le_trans hab hbc)
  have h4 : b*b ≤ b*c := Nat.mul_le_mul_left b hbc
  constructor
  · by_contra hh
    have h5 : 18 ≤ a := by omega
    have h6 : 18*18 ≤ a*a := Nat.mul_le_mul h5 h5
    omega
  · by_contra hh
    have h5 : 30 ≤ b := by omega
    have h6 : 30*30 ≤ b*b := Nat.mul_le_mul h5 h5
    omega

-- Only a and b require enumeration; c remains an arbitrary natural.
theorem classification_forward (a b c : Nat) (h : admissible a b c) :
    (a,b,c) ∈ triples := by
  obtain ⟨haBound,hbBound⟩ := finite_bounds a b c h
  rcases h with ⟨ha,hab,hbc,h⟩
  change a*b+a*c+b*c=888 at h
  interval_cases a <;> interval_cases b <;>
    simp [triples] <;> omega

theorem listed_certificate (a b c : Nat) (h : (a,b,c) ∈ triples) :
    admissible a b c ∧ 54 ≤ a+b+c ∧
    ((a+b+c=54) ↔ (a=8 ∧ b=20 ∧ c=26) ∨ (a=10 ∧ b=16 ∧ c=28)) := by
  simp only [triples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals (rcases h with ⟨rfl,rfl,rfl⟩; norm_num [admissible, N, M, Q, X, D])

theorem complete_classification (a b c : Nat) :
    admissible a b c ↔ (a,b,c) ∈ triples :=
  ⟨classification_forward a b c, fun h => (listed_certificate a b c h).1⟩

theorem exactly_sixteen : triples.length=16 ∧ triples.Nodup := by decide

theorem minimum_sum (a b c : Nat) (h : admissible a b c) :
    54 ≤ a+b+c :=
  (listed_certificate a b c (classification_forward a b c h)).2.1

theorem minimum_classification (a b c : Nat) (h : admissible a b c) :
    (a+b+c=54) ↔ (a=8 ∧ b=20 ∧ c=26) ∨ (a=10 ∧ b=16 ∧ c=28) :=
  (listed_certificate a b c (classification_forward a b c h)).2.2

theorem no_sum_52_or_53 (a b c : Nat) (h : admissible a b c) :
    a+b+c ≠ 52 ∧ a+b+c ≠ 53 := by
  have hh := minimum_sum a b c h
  omega

theorem minimum_attained : admissible 8 20 26 ∧ admissible 10 16 28 ∧
    (8+20+26 : Nat)=54 ∧ (10+16+28 : Nat)=54 := by
  norm_num [admissible, N, M, Q, X, D]

theorem minimal_frame_and_face (a b c : Nat) (h : admissible a b c)
    (hm : a+b+c=54) : 4*(a+b+c)=216 ∧ a*b=160 := by
  rcases (minimum_classification a b c h).mp hm with hh|hh
  all_goals (rcases hh with ⟨rfl,rfl,rfl⟩; decide)

theorem volume_minimum (a b c : Nat) (h : admissible a b c)
    (hm : a+b+c=54) : 4160 ≤ a*b*c := by
  rcases (minimum_classification a b c h).mp hm with hh|hh
  all_goals (rcases hh with ⟨rfl,rfl,rfl⟩; decide)

theorem lexicographic_unique (a b c : Nat) (h : admissible a b c)
    (hm : a+b+c=54) :
    (a*b*c ≤ 4160) ↔ a=8 ∧ b=20 ∧ c=26 := by
  rcases (minimum_classification a b c h).mp hm with hh|hh
  all_goals (rcases hh with ⟨rfl,rfl,rfl⟩; decide)

theorem selected_invariants :
    (8*20 : Nat)=160 ∧ (8*26 : Nat)=208 ∧ (20*26 : Nat)=520 ∧
    (160+208+520 : Nat)=N ∧ (10*16*28-8*20*26 : Nat)=320 := by decide

-- The minimum holds for arbitrary positive dimensions, not just sorted ones.
theorem global_minimum (a b c : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : a*b+a*c+b*c=N) : 54 ≤ a+b+c := by
  have ord : (a≤b ∧ b≤c) ∨ (a≤c ∧ c≤b) ∨
      (b≤a ∧ a≤c) ∨ (b≤c ∧ c≤a) ∨ (c≤a ∧ a≤b) ∨
      (c≤b ∧ b≤a) := by omega
  rcases ord with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact minimum_sum a b c ⟨ha,h1,h2,h⟩
  · have hh : a*c+a*b+c*b=N := by simpa [Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    have hh' := minimum_sum a c b ⟨ha,h1,h2,hh⟩
    omega
  · have hh : b*a+b*c+a*c=N := by simpa [Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    have hh' := minimum_sum b a c ⟨hb,h1,h2,hh⟩
    omega
  · have hh : b*c+b*a+c*a=N := by simpa [Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    have hh' := minimum_sum b c a ⟨hb,h1,h2,hh⟩
    omega
  · have hh : c*a+c*b+a*b=N := by simpa [Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    have hh' := minimum_sum c a b ⟨hc,h1,h2,hh⟩
    omega
  · have hh : c*b+c*a+b*a=N := by simpa [Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h
    have hh' := minimum_sum c b a ⟨hc,h1,h2,hh⟩
    omega

#print axioms first_distinction
#print axioms finite_bounds
#print axioms classification_forward
#print axioms listed_certificate
#print axioms complete_classification
#print axioms exactly_sixteen
#print axioms minimum_sum
#print axioms minimum_classification
#print axioms no_sum_52_or_53
#print axioms minimum_attained
#print axioms minimal_frame_and_face
#print axioms volume_minimum
#print axioms lexicographic_unique
#print axioms selected_invariants
#print axioms global_minimum

end ROVGRID.IntegralCuboidClosure
end
