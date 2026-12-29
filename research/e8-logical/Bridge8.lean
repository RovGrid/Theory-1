import Lean
namespace Bridge8
open Lean.Grind
variable {I : Type} [DecidableEq I]
def flip (i : I) (x : I → Int) (j : I) := if j=i then -x j else x j
def axis (i : I) (t : Int) (j : I) := if j=i then t else 0

theorem extract (L : (I → Int) → Prop)
    (sub : ∀ x y, L x → L y → L (fun j => x j - y j))
    (sym : ∀ i x, L x → L (flip i x))
    (i : I) (x : I → Int) (hx : L x) :
    L (axis i (2*x i)) := by
  have e : axis i (2*x i) = fun j => x j - flip i x j := by
    funext j
    by_cases h : j=i
    · subst j; simp [axis,flip]; omega
    · simp [axis,flip,h]
  rw [e]
  exact sub x _ hx (sym i x hx)

theorem lift (L : (I → Int) → Prop)
    (sub : ∀ x y, L x → L y → L (fun j => x j - y j))
    (sym : ∀ i x, L x → L (flip i x))
    (primitive : ∀ i t, ∃ x, L x ∧ x i=t)
    (l : List I) (x y : I → Int) (hx : L x)
    (par : ∀ i, x i % 2 = y i % 2)
    (outside : ∀ i, i ∉ l → x i = y i) : L y := by
  induction l generalizing x with
  | nil =>
    have e : x=y := funext fun i => outside i (by simp)
    exact e ▸ hx
  | cons i l ih =>
    obtain ⟨v,hv,eq⟩ := primitive i ((x i - y i)/2)
    have h := extract L sub sym i v hv
    apply ih _ (sub x _ hx h)
    · intro j
      by_cases e : j=i
      · subst j; simp [axis,eq]; have := par i; omega
      · simpa [axis,e] using par j
    · intro j hj
      by_cases e : j=i
      · subst j; simp [axis,eq]; have := par i; omega
      · simpa [axis,e] using outside j (by simp [e,hj])

-- Matrix entry formulation, over an ordered coefficient ring.
omit [DecidableEq I] in
theorem metric {R : Type} [CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (g : I → I → R) (diag : ∀ i j, g i i = g j j)
    (sign : ∀ i j, i ≠ j → g i j = -g i j)
    (o i j : I) : (i=j → g i j=g o o) ∧ (i≠j → g i j=0) := by
  constructor
  · rintro rfl; exact diag i o
  · intro h
    have := sign i j h
    grind

-- Four pairs in address order. Target coordinates are doubled.
def parity (a b c d e f g h : Int) : Prop :=
  (a+b)%2=(c+d)%2 ∧ (a+b)%2=(e+f)%2 ∧ (a+b)%2=(g+h)%2 ∧
  (a+c+e+g)%2=0
def target (a b c d e f g h : Int) : Prop :=
  a%2=b%2 ∧ a%2=c%2 ∧ a%2=d%2 ∧ a%2=e%2 ∧
  a%2=f%2 ∧ a%2=g%2 ∧ a%2=h%2 ∧ (a+b+c+d+e+f+g+h)%4=0
theorem pairNorm (x y : Int) : (x+y)^2+(x-y)^2=2*(x^2+y^2) := by grind
theorem image (a b c d e f g h : Int) :
    parity a b c d e f g h ↔ target (a+b) (a-b) (c+d) (c-d) (e+f) (e-f) (g+h) (g-h) := by
  unfold parity target
  omega
theorem undo (a b : Int) (h : a%2=b%2) : (a+b)/2+(a-b)/2=a ∧ (a+b)/2-(a-b)/2=b := by omega
theorem redo (a b : Int) : ((a+b)+(a-b))/2=a ∧ ((a+b)-(a-b))/2=b := by omega
theorem onto (a b c d e f g h : Int) (ht : target a b c d e f g h) :
    ∃ u v w x y z r s : Int, parity u v w x y z r s ∧
      u+v=a ∧ u-v=b ∧ w+x=c ∧ w-x=d ∧ y+z=e ∧ y-z=f ∧ r+s=g ∧ r-s=h := by
  refine ⟨(a+b)/2,(a-b)/2,(c+d)/2,(c-d)/2,(e+f)/2,(e-f)/2,(g+h)/2,(g-h)/2,?_⟩
  rw [image]
  have ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := ht
  obtain ⟨a1,a2⟩ := undo a b h1
  obtain ⟨b1,b2⟩ := undo c d (h2.symm.trans h3)
  obtain ⟨c1,c2⟩ := undo e f (h4.symm.trans h5)
  obtain ⟨d1,d2⟩ := undo g h (h6.symm.trans h7)
  simp only [a1,a2,b1,b2,c1,c2,d1,d2,ht, and_self]
#print axioms extract
#print axioms lift
#print axioms metric
#print axioms pairNorm
#print axioms image
#print axioms onto
#print axioms undo
#print axioms redo
end Bridge8

namespace Bridge8
variable {I : Type} [DecidableEq I]
theorem scaled (L : (I → Int) → Prop)
    (sub : ∀ x y, L x → L y → L (fun j => x j - y j))
    (sym : ∀ i x, L x → L (flip i x))
    (m : Int) (odd : m%2=1)
    (rangeEq : ∀ i t, (∃ x, L x ∧ x i=t) ↔ ∃ b, t=m*b)
    (l : List I) (all : ∀ i, i ∈ l) (y : I → Int) :
    L (fun i => m*y i) ↔ ∃ z, L z ∧ ∀ i, z i %2=y i %2 := by
  have modEq (t : Int) : (m*t)%2=t%2 := by
    rw [Int.mul_emod,odd,Int.one_mul,Int.emod_emod]
  let S := fun x : I → Int => L (fun j => m*x j)
  have div (x : I → Int) (hx : L x) : ∃ z : I → Int, ∀ i, x i=m*z i := by
    exact Classical.axiomOfChoice (fun i => (rangeEq i (x i)).mp ⟨x,hx,rfl⟩)
  constructor
  · intro h
    exact ⟨_,h,fun i => modEq (y i)⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨x,ex⟩ := div z hz
    have subS : ∀ a b, S a → S b → S (fun i => a i-b i) := by
      intro a b ha hb
      unfold S at *
      simp only [Int.mul_sub]
      exact sub _ _ ha hb
    have symS : ∀ i a, S a → S (flip i a) := by
      intro i a ha
      have e : (fun j => m*flip i a j) = flip i (fun j => m*a j) := by
        funext j
        by_cases t : j=i <;> simp [flip,t,Int.mul_neg]
      unfold S
      rw [e]
      exact sym i _ ha
    have prim : ∀ i t, ∃ a, S a ∧ a i=t := by
      intro i t
      obtain ⟨v,hv,hi⟩ := (rangeEq i (m*t)).mpr ⟨t,rfl⟩
      obtain ⟨w,ew⟩ := div v hv
      refine ⟨w,?_,?_⟩
      · unfold S
        rw [← funext ew]
        exact hv
      · have mn : m≠0 := by omega
        exact Int.eq_of_mul_eq_mul_left mn ((ew i).symm.trans hi)
    apply lift S subS symS prim l x y
    · unfold S
      rw [← funext ex]
      exact hz
    · intro i
      rw [← h i,ex,modEq]
    · exact fun i hi => (hi (all i)).elim
#print axioms scaled
end Bridge8
