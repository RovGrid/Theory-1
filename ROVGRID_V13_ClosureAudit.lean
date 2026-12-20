import Mathlib
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace ROVGRID.V13Audit

theorem shell_identity (n : ℤ) : (n+1)^3-n^3=3*n^2+3*n+1 := by ring

theorem cyclotomic_factor (n b : ℤ) :
    b^2+b+1-3*(3*n^2+3*n+1)=(b-3*n-1)*(b+3*n+2) := by ring

theorem radix_anchor (n b : ℤ) (hn : 0 ≤ n) (hb : 0 < b)
    (h : b^2+b+1=3*(3*n^2+3*n+1)) : b=3*n+1 := by
  have hz := cyclotomic_factor n b
  rw [h, sub_self] at hz
  rcases mul_eq_zero.mp hz.symm with h1 | h2
  · omega
  · omega

theorem finite_boxes : ∀ a : Fin 19, ∀ b : Fin 55,
    let c := 54-a.val-b.val
    0 < a.val → a.val ≤ b.val → b.val ≤ c →
    a.val+b.val+c=54 →
    a.val*b.val+a.val*c+b.val*c=888 →
    (a.val=8 ∧ b.val=20 ∧ c=26) ∨
    (a.val=10 ∧ b.val=16 ∧ c=28) := by decide

theorem classify_boxes (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a+b+c=54) (hp : a*b+a*c+b*c=888) :
    (a=8 ∧ b=20 ∧ c=26) ∨ (a=10 ∧ b=16 ∧ c=28) := by
  have ha' : a < 19 := by omega
  have hb' : b < 55 := by omega
  have hc : 54-a-b=c := by omega
  simpa [hc] using finite_boxes ⟨a,ha'⟩ ⟨b,hb'⟩ ha hab (by simpa [hc] using hbc) (by simpa [hc] using hs) (by simpa [hc] using hp)

def reverse3 (n : ℕ) := (n%10)*100+(n/10%10)*10+n/100
def eval3 (n b : ℕ) := (n/100)*b*b+(n/10%10)*b+n%10
def legal3 (n b : ℕ) : Bool := decide (2 ≤ b ∧ n/100 < b ∧ n/10%10 < b ∧ n%10 < b)
def radixMatches (f : List ℕ) (v : ℕ) := f.map fun n =>
  (List.range 23).filter fun b => legal3 n b && decide (eval3 n b=v)

theorem reverse_selector : reverse3 160+reverse3 208+reverse3 520=888 ∧
    reverse3 160+reverse3 280+reverse3 448=987 := by decide

theorem radix_selector :
    ([160,208,520].map (radixMatches [160,208,520])) =
      [[[10],[],[]],[[],[10],[]],[[20],[16],[10]]] ∧
    ([160,280,448].map (radixMatches [160,280,448])) =
      [[[10],[],[]],[[14],[10],[]],[[],[],[10]]] := by decide

theorem base_bound (v b d e f : ℕ) (hv : v ≤ 520) (hd : 0 < d)
    (h : d*b*b+e*b+f=v) : b < 23 := by
  by_contra! hbad
  have hh : 1 ≤ d := by omega
  have hbb : 529 ≤ b*b := by nlinarith
  have hmul := Nat.mul_le_mul_right (b*b) hh
  nlinarith

theorem binary_isolation :
    (520:ℕ) &&& 160 = 0 ∧ (520:ℕ) &&& 208 = 0 ∧
    (160:ℕ) &&& 208 = 128 ∧
    (448:ℕ) &&& 160 = 128 ∧ (448:ℕ) &&& 280 = 256 ∧
    (160:ℕ) &&& 280 = 0 := by decide

theorem grouped_counterexample : (280:ℕ) &&& (160+448)=0 := by decide

theorem bindu :
    (888:ℕ) &&& 136=8 ∧ (888:ℕ) ^^^ 136=1008 ∧
    (888:ℕ) ||| 136=1016 ∧ (111:ℕ) &&& 17=1 ∧
    (520:ℕ) &&& 136=8 ∧ (160:ℕ) &&& 136=128 ∧
    (208:ℕ) &&& 136=128 ∧ (520:ℕ) ^^^ 512=8 := by decide

theorem complement_and_scale :
    1023-888=135 ∧ 135+1=136 ∧ 888+136=1024 ∧
    520/8=65 ∧ 160/8=20 ∧ 208/8=26 ∧
    65+20+26=111 ∧ 136/8=17 ∧ 1024/8=128 ∧
    111+17=128 := by decide

def pat (x y z i : ℕ) : ℕ :=
  (if x.testBit i then 4 else 0)+(if y.testBit i then 2 else 0)+(if z.testBit i then 1 else 0)
def truthOutput (x y z t : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc i => acc + if t.testBit (pat x y z i) then 2^i else 0) 0
def outputCount (x y z : ℕ) : ℕ :=
  ((List.range 256).map (truthOutput x y z)).eraseDups.length
theorem boolean_counts : outputCount 160 208 520=32 ∧ outputCount 160 280 448=64 := by decide

theorem letter_matrix :
  70+40+10+400=520 ∧ 40+10+10+100=160 ∧ 200+6+2=208 ∧
  70+40+200=310 ∧ 40+10+6=56 ∧ 10+10+2=22 ∧ 400+100=500 ∧
  310+56+22+500=888 ∧ 13+650+220+5=888 ∧
  7+4+1+4=16 ∧ 4+1+1+1=7 ∧ 2+6+2=10 ∧ 16+7+10=33 := by decide

theorem bilingual_values :
  1+13+9+20=43 ∧ 13+9+11+5=38 ∧ 18+15+22=55 ∧
  1+30+9+100=140 ∧ 30+9+10+5=54 ∧ 80+50+700=830 ∧
  43+38+55=136 ∧ 140+54+830=1024 ∧
  1024-136=520+160+208 := by decide

theorem projections_and_faces :
  4^3-3^3=37 ∧ 1+6+12+18=37 ∧ 6^2+1=37 ∧
  4*(8+20+26)=216 ∧ 6*(37-1)=216 ∧ 6^3=216 ∧
  8*20+8*26+20*26=888 ∧ 24*37=888 ∧ 8*20*26=4160 := by decide

#print axioms shell_identity
#print axioms cyclotomic_factor
#print axioms radix_anchor
#print axioms finite_boxes
#print axioms classify_boxes
#print axioms reverse_selector
#print axioms radix_selector
#print axioms base_bound
#print axioms binary_isolation
#print axioms grouped_counterexample
#print axioms bindu
#print axioms complement_and_scale
#print axioms boolean_counts
#print axioms letter_matrix
#print axioms bilingual_values
#print axioms projections_and_faces
end ROVGRID.V13Audit

namespace ROVGRID.V13Chain
theorem triangular_inverse (n : ℚ) (hn : 0 ≤ n) (h : n*(n+1)/2=136) : n=16 := by
  have hp : (n-16)*(n+17)=0 := by nlinarith
  rcases mul_eq_zero.mp hp with h1 | h2 <;> linarith

theorem radix_triangle (d : ℕ) : d*(2*d)+d = d*(2*d+1) := by ring

theorem radix_triangle_exact (d : ℤ) :
    2*(d*(2*d)+d)=(2*d)*(2*d+1) := by ring

theorem face_radix_factor (b : ℤ) :
    b^2+6*b-520=(b-20)*(b+26) := by ring

theorem face_radix_factor2 (b : ℤ) :
    2*b^2+8-520=2*(b-16)*(b+16) := by ring

theorem radix_unique_160 (b : ℤ) (hb : 0 < b) (h : b^2+6*b=520) : b=20 := by
  have hh := face_radix_factor b
  rw [h,sub_self] at hh
  rcases mul_eq_zero.mp hh.symm with h1 | h2 <;> linarith

theorem radix_unique_208 (b : ℤ) (hb : 0 < b) (h : 2*b^2+8=520) : b=16 := by
  have hh := face_radix_factor2 b
  rw [h,sub_self] at hh
  rcases mul_eq_zero.mp hh.symm with h0 | h0
  · norm_num at h0
  · rcases mul_eq_zero.mp h0 with h1 | h2 <;> linarith

theorem reversal_selects (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hs : a+b+c=54) (hp : a*b+a*c+b*c=888)
    (hr : V13Audit.reverse3 (a*b)+V13Audit.reverse3 (a*c)+V13Audit.reverse3 (b*c)=888) :
    a=8 ∧ b=20 ∧ c=26 := by
  rcases V13Audit.classify_boxes a b c ha hab hbc hs hp with h | ⟨rfl,rfl,rfl⟩
  · exact h
  · have hf := V13Audit.reverse_selector.2
    omega

theorem core_values_not_sufficient :
    (10:ℕ)+16+28=54 ∧ 10*16+10*28+16*28=888 ∧
    V13Audit.reverse3 (10*16)+V13Audit.reverse3 (10*28)+V13Audit.reverse3 (16*28)≠888 := by decide

theorem low_bit_normalization :
    (888:ℕ)/8=111 ∧ 136/8=17 ∧ (111:ℕ) &&& 17=1 ∧
    17/10+17%10=8 ∧ V13Audit.eval3 88 16=136 := by decide

#print axioms triangular_inverse
#print axioms radix_triangle
#print axioms radix_triangle_exact
#print axioms face_radix_factor
#print axioms face_radix_factor2
#print axioms radix_unique_160
#print axioms radix_unique_208
#print axioms reversal_selects
#print axioms core_values_not_sufficient
#print axioms low_bit_normalization
end ROVGRID.V13Chain
