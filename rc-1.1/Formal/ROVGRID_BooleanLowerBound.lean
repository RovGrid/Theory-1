import Mathlib

/- ROVGRID_BooleanLowerBound | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_BooleanLowerBound.lean | historical check 49104890823 -/
section
/-! A direct fourth-difference obstruction to weight 136 on the binary
ten-cube. This route avoids importing the Reed–Muller weight-gap theorem.
All claims in this file remain subject to the CI kernel check. -/
namespace ROVGRID.BooleanLowerBound
open BigOperators
abbrev Cube := Fin 10 → ZMod 2
noncomputable section

theorem card_cube : Fintype.card Cube = 1024 := by
  norm_num [Cube, Fintype.card_fun]

theorem self_add (a : Cube) : a+a=0 := by
  funext i
  exact (show ∀ z : ZMod 2, z+z=0 by decide) (a i)

def sgn (z : ZMod 2) : ℤ := if z=0 then 1 else -1
theorem sgn_add (x y : ZMod 2) : sgn (x+y)=sgn x*sgn y := by
  revert x y
  decide
theorem sgn_cases (x : ZMod 2) : sgn x=1 ∨ sgn x = -1 := by
  revert x
  decide
theorem sgn_opp (x y : ZMod 2) (h : x+y=1) : sgn x = -sgn y := by
  revert x y
  decide
theorem sgn_lower (x y : ZMod 2) : sgn x+sgn y-1 ≤ sgn (x+y) := by
  revert x y
  decide

def D (f : Cube → ZMod 2) (a : Cube) (x : Cube) : ZMod 2 := f (x+a)+f x
def W (f : Cube → ZMod 2) : ℤ := ∑ x : Cube, sgn (f x)
def weight (f : Cube → ZMod 2) : ℤ := ∑ x : Cube, if f x=0 then 0 else 1

theorem sum_shift (h : Cube → ℤ) (a : Cube) :
    (∑ x : Cube, h (x+a)) = ∑ x : Cube, h x := by
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem W_weight (f : Cube → ZMod 2) : W f=1024-2*weight f := by
  have h (x : Cube) : sgn (f x) = 1-2*(if f x=0 then 0 else 1) := by
    unfold sgn
    split_ifs <;> norm_num
  unfold W weight
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem W_square (f : Cube → ZMod 2) :
    W f*W f = ∑ a : Cube, W (D f a) := by
  calc
    W f*W f = ∑ x : Cube, ∑ y : Cube, sgn (f y)*sgn (f x) := by
      unfold W
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
    _ = ∑ x : Cube, ∑ a : Cube, sgn (f (x+a))*sgn (f x) := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [add_comm x] using (sum_shift (fun y => sgn (f y)*sgn (f x)) x).symm
    _ = ∑ a : Cube, W (D f a) := by
      rw [Finset.sum_comm]
      simp only [W,D,sgn_add]

theorem W_lower (f : Cube → ZMod 2) (a : Cube) :
    2*W f-1024 ≤ W (D f a) := by
  have hs := Finset.sum_le_sum
    (s := (Finset.univ : Finset Cube))
    (fun x _ => sgn_lower (f (x+a)) (f x))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_shift (fun x => sgn (f x)) a] at hs
  simp only [Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at hs
  change W f+W f-1024 ≤ W (D f a) at hs
  omega

theorem affine_W (f : Cube → ZMod 2)
    (h : ∀ a x y, D f a x = D f a y) :
    W f = 1024 ∨ W f = 0 ∨ W f = -1024 := by
  by_cases hc : ∀ x, f x = f 0
  · have he : W f = 1024 * sgn (f 0) := by
      simp [W,hc]
    rcases sgn_cases (f 0) with h1|h1
    · left; rw [he,h1]; norm_num
    · right; right; rw [he,h1]; norm_num
  · push Not at hc
    obtain ⟨a,ha⟩ := hc
    have h1 : f a+f 0=1 :=
      (show ∀ u v : ZMod 2, u ≠ v → u+v=1 by decide) _ _ ha
    have hd (x : Cube) : f (x+a)+f x=1 := by
      change D f a x=1
      rw [h a x 0]
      simpa [D] using h1
    have hn (x : Cube) : sgn (f (x+a)) = -sgn (f x) :=
      sgn_opp _ _ (hd x)
    have hs := sum_shift (fun x => sgn (f x)) a
    simp_rw [hn, Finset.sum_neg_distrib] at hs
    right; left
    unfold W
    omega

theorem even_period_sum (h : Cube → ℤ) (a : Cube) (ha : a≠0)
    (hp : ∀ x, h (x+a)=h x) :
    ∃ k : ℤ, (∑ x : Cube, h x)=2*k := by
  have ex : ∃ i : Fin 10, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    apply ha
    funext i
    exact hn i
  obtain ⟨i,hi⟩ := ex
  have hai : a i=1 := (show ∀ z : ZMod 2, z≠0 → z=1 by decide) _ hi
  have flip : ∀ z : ZMod 2, z+1=0 ↔ z≠0 := by decide
  have hs := sum_shift (fun x => if x i=0 then h x else 0) a
  have he : (∑ x : Cube, if x i≠0 then h x else 0) =
      ∑ x : Cube, if x i=0 then h x else 0 := by
    simpa only [Pi.add_apply,hai,flip,hp] using hs
  refine ⟨∑ x : Cube, if x i=0 then h x else 0, ?_⟩
  calc
    (∑ x : Cube, h x) = ∑ x : Cube,
        ((if x i=0 then h x else 0)+(if x i≠0 then h x else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x i=0 <;> simp [hx]
    _ = _ := by rw [Finset.sum_add_distrib, he]; ring

theorem quadratic_square_period (g : Cube → ZMod 2) (a : Cube) (ha : a≠0)
    (hp : ∀ x, g (x+a)=g x)
    (hq : ∀ b c x y, D (D g b) c x = D (D g b) c y) :
    ∃ k : ℤ, W g*W g=2048*k := by
  let h (b : Cube) : ℤ := W (D g b) / 1024
  have hv (b : Cube) : W (D g b)=1024*h b := by
    dsimp [h]
    rcases affine_W (D g b) (hq b) with hh|hh|hh <;> rw [hh] <;> norm_num
  have hper (b : Cube) : h (b+a)=h b := by
    have hD : D g (b+a)=D g b := by
      funext x
      simp only [D,← add_assoc,hp]
    simp only [h,hD]
  obtain ⟨k,hk⟩ := even_period_sum h a ha hper
  refine ⟨k,?_⟩
  rw [W_square]
  simp_rw [hv]
  rw [← Finset.mul_sum,hk]
  ring

theorem small_quadratic_W (g : Cube → ZMod 2) (a : Cube) (ha : a≠0)
    (hp : ∀ x, g (x+a)=g x)
    (hq : ∀ b c x y, D (D g b) c x = D (D g b) c y)
    (hl : 480 ≤ W g) : W g=512 ∨ W g=1024 := by
  by_cases hh : 512 < W g
  · have hv (b : Cube) : W (D g b)=1024 := by
      rcases affine_W (D g b) (hq b) with hv|hv|hv
      · exact hv
      · have hb := W_lower g b; omega
      · have hb := W_lower g b; omega
    have hs := W_square g
    simp only [hv,Finset.sum_const,Finset.card_univ,card_cube,nsmul_eq_mul,Nat.cast_ofNat] at hs
    have hz : (W g-1024)*(W g+1024)=0 := by nlinarith [hs]
    rcases mul_eq_zero.mp hz with hz|hz
    · right; omega
    · omega
  · obtain ⟨k,hk⟩ := quadratic_square_period g a ha hp hq
    have hm : (W g*W g)%2048=0 := by rw [hk]; omega
    have cert : ∀ t : Fin 33, ((480+(t.val:ℤ))*(480+(t.val:ℤ)))%2048=0 →
        480+(t.val:ℤ)=512 := by decide +kernel
    let t : Fin 33 := ⟨(W g-480).toNat,by omega⟩
    have ht : 480+(t.val:ℤ)=W g := by dsimp [t]; omega
    left
    have hc := cert t (by rwa [ht])
    simpa only [ht] using hc

def Cubic (f : Cube → ZMod 2) : Prop :=
  ∀ a b c d x, D (D (D (D f a) b) c) d x=0

theorem no_cubic_weight_136 (f : Cube → ZMod 2)
    (hc : Cubic f) (hw : weight f=136) : False := by
  have hW : W f=752 := by rw [W_weight,hw]; norm_num
  have hv (a : Cube) : W (D f a)=512 ∨ W (D f a)=1024 := by
    by_cases ha : a=0
    · subst a
      have hd : D f 0 = fun _ => 0 := by
        funext x
        simpa [D] using (show ∀ z : ZMod 2,z+z=0 by decide) (f x)
      right
      simp [hd,W,sgn]
    · have hp (x : Cube) : D f a (x+a)=D f a x := by
        simp only [D,add_assoc,self_add,add_zero]
        exact add_comm _ _
      have hq (b c x y : Cube) : D (D (D f a) b) c x =
          D (D (D f a) b) c y := by
        have hs := hc a b c (y+x) x
        change D (D (D f a) b) c (x+(y+x))+
          D (D (D f a) b) c x=0 at hs
        have he : x+(y+x)=y := by
          calc
            x+(y+x)=y+(x+x) := by ac_rfl
            _=y := by rw [self_add,add_zero]
        rw [he] at hs
        exact (show ∀ u v : ZMod 2,u+v=0 → v=u by decide) _ _ hs
      exact small_quadratic_W (D f a) a ha hp hq (by have h := W_lower f a; omega)
  let h (a : Cube) : ℤ := W (D f a)/512
  have hh (a : Cube) : W (D f a)=512*h a := by
    dsimp [h]
    rcases hv a with hh|hh <;> rw [hh] <;> norm_num
  have hs := W_square f
  simp_rw [hh] at hs
  rw [← Finset.mul_sum,hW] at hs
  omega

-- Every degree-at-most-three polynomial is a linear combination of
-- triple products of coordinates or the constant 1 (repetitions allowed).
def coord (i : Option (Fin 10)) (x : Cube) : ZMod 2 :=
  i.elim 1 (fun j => x j)
abbrev Term := Option (Fin 10) × Option (Fin 10) × Option (Fin 10)
def cubicPoly (coeff : Term → ZMod 2) (x : Cube) : ZMod 2 :=
  ∑ t : Term, coeff t * coord t.1 x * coord t.2.1 x * coord t.2.2 x

set_option linter.unusedSimpArgs false in
theorem cubicPoly_is_cubic (coeff : Term → ZMod 2) : Cubic (cubicPoly coeff) := by
  intro a b c d x
  simp only [D,cubicPoly,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t _
  rcases t with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [coord,Pi.add_apply] <;> ring_nf <;>
    simp only [show (16 : ZMod 2) = 0 by decide, show (8 : ZMod 2) = 0 by decide,
      show (4 : ZMod 2) = 0 by decide, show (2 : ZMod 2) = 0 by decide,
      mul_zero, zero_mul, add_zero, zero_add]

theorem no_degree_three_polynomial (coeff : Term → ZMod 2) :
    weight (cubicPoly coeff) ≠ 136 := by
  intro h
  exact no_cubic_weight_136 _ (cubicPoly_is_cubic coeff) h

#print axioms no_cubic_weight_136
#print axioms cubicPoly_is_cubic
#print axioms no_degree_three_polynomial
end
end ROVGRID.BooleanLowerBound
end
