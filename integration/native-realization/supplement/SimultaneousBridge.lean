import TensorSpectralBridge

namespace ROVGRID.SimultaneousBridge
open ROVGRID.SpectralGeometricBridge ROVGRID.TensorSpectralBridge

theorem Fourier_swap (n m : Nat) (f : Word n → Word m → Int)
    (x : Word n) (y : Word m) :
    Fourier n (fun a => Fourier m (f a) y) x =
      Fourier m (fun b => Fourier n (fun a => f a b) x) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k,x⟩ := x
    change walsh (fun a => Fourier n (fun u => Fourier m (f (a,u)) y) x) k =
      Fourier m (fun b => walsh (fun a => Fourier n (fun u => f (a,u) b) x) k) y
    rw [Fourier_walsh_swap]
    congr 1
    funext a
    exact ih (fun u => f (a,u)) x

theorem Fourier_adjacency_swap (n m : Nat) (f : Word n → Word m → Int)
    (x : Word n) (y : Word m) :
    Fourier n (fun a => adjacency m (f a) y) x =
      adjacency m (fun b => Fourier n (fun a => f a b) x) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k,x⟩ := x
    change walsh (fun a => Fourier n (fun u => adjacency m (f (a,u)) y) x) k =
      adjacency m (fun b => walsh (fun a => Fourier n (fun u => f (a,u) b) x) k) y
    rw [adjacency_walsh_swap]
    congr 1
    funext a
    exact ih (fun u => f (a,u)) x

abbrev C (m : Nat) := Coeff (Word m)

def rightW (m : Nat) (f : C m) : C m := fun a b k => Fourier m (fun v => f a v k) b
def leftW (m : Nat) (f : C m) : C m := fun a b k => Fourier m (fun u => f u b k) a
def U (m : Nat) (f : C m) : C m := leftW m (rightW m (bridge f))
def V (m : Nat) (f : C m) : C m := bridge (rightW m (leftW m f))

def outerW (m : Nat) (f : C m) : C m := leftW m (rightW m f)

theorem outer_swap (m : Nat) (f : C m) (a b : Word m) (k : Q4) :
    outerW m (fun u v c => f v u c) a b k = outerW m f b a k :=
  Fourier_swap m m (fun u v => f v u k) a b

theorem Fourier_zero (m : Nat) (x : Word m) :
    Fourier m (fun _ => 0) x = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [Fourier, ih, walsh]

theorem outer_preserves_closure (m : Nat) (f : C m) :
    outerW m (contrastClosure f) = contrastClosure (outerW m f) := by
  funext a b k
  by_cases hk : k = z
  · simp only [outerW,leftW,rightW,contrastClosure,hk,ite_true, Fourier_smul, Fourier_add]
    congr 1
    congr 1
    exact Fourier_swap m m (fun u v => f v u z) a b
  · simp [outerW,leftW,rightW,contrastClosure,hk,Fourier_zero]

theorem U_d4 (m : Nat) (f : C m) :
    U m (d4sum f) = contrastClosure (U m f) := by
  change outerW m (bridge (d4sum f)) = contrastClosure (outerW m (bridge f))
  rw [d4_operator_bridge,outer_preserves_closure]

def scalar {m : Nat} (r : Int) (f : C m) : C m := fun a b k => r * f a b k

theorem bridge_scale (m : Nat) (r : Int) (f : C m) :
    bridge (scalar r f) = scalar r (bridge f) := by
  funext a b k
  exact walsh_smul r (f a b) k

theorem right_scale (m : Nat) (r : Int) (f : C m) :
    rightW m (scalar r f) = scalar r (rightW m f) := by
  funext a b k
  exact Fourier_smul m r (fun v => f a v k) b

theorem left_scale (m : Nat) (r : Int) (f : C m) :
    leftW m (scalar r f) = scalar r (leftW m f) := by
  funext a b k
  exact Fourier_smul m r (fun u => f u b k) a

theorem bridge_twice (m : Nat) (f : C m) : bridge (bridge f) = scalar 4 f := by
  funext a b k
  exact bridge_square f a b k

theorem right_twice (m : Nat) (f : C m) :
    rightW m (rightW m f) = scalar ((4:Int)^m) f := by
  funext a b k
  exact Fourier_square m (fun j => f a j k) b

theorem left_twice (m : Nat) (f : C m) :
    leftW m (leftW m f) = scalar ((4:Int)^m) f := by
  funext a b k
  exact Fourier_square m (fun j => f j b k) a

theorem VU (m : Nat) (f : C m) :
    V m (U m f) = scalar ((4:Int)^m) (scalar ((4:Int)^m) (scalar 4 f)) := by
  simp only [V,U,left_twice,right_scale,right_twice,bridge_scale,bridge_twice]

theorem UV (m : Nat) (f : C m) :
    U m (V m f) = scalar 4 (scalar ((4:Int)^m) (scalar ((4:Int)^m) f)) := by
  simp only [V,U,bridge_twice,right_scale,right_twice,left_scale,left_twice]

def plus {m : Nat} (f g : C m) : C m := fun a b k => f a b k + g a b k
def dl (m : Nat) (f : C m) : C m := fun a b k => eigSum m a * f a b k
def dr (m : Nat) (f : C m) : C m := fun a b k => eigSum m b * f a b k
def dc (m : Nat) (f : C m) : C m := fun a b k => eigen k * f a b k
def al (m : Nat) (f : C m) : C m := fun a b k => adjacency m (fun v => f v b k) a
def ar (m : Nat) (f : C m) : C m := fun a b k => adjacency m (fun v => f a v k) b
def ac (m : Nat) (f : C m) : C m := fun a b k => localAdj (f a b) k

def H (m : Nat) (f : C m) : C m := plus (plus (dl m f) (dr m f)) (dc m f)
def G (m : Nat) (f : C m) : C m := plus (plus (al m f) (ar m f)) (ac m f)

theorem bridge_plus (m : Nat) (f g : C m) :
    bridge (plus f g) = plus (bridge f) (bridge g) := by
  funext a b k
  exact walsh_add (f a b) (g a b) k

theorem right_plus (m : Nat) (f g : C m) :
    rightW m (plus f g) = plus (rightW m f) (rightW m g) := by
  funext a b k
  exact Fourier_add m (fun v => f a v k) (fun v => g a v k) b

theorem left_plus (m : Nat) (f g : C m) :
    leftW m (plus f g) = plus (leftW m f) (leftW m g) := by
  funext a b k
  exact Fourier_add m (fun v => f v b k) (fun v => g v b k) a

theorem bridge_dl (m : Nat) (f : C m) :
    bridge (dl m f) = dl m (bridge f) := by
  funext a b k
  exact walsh_smul (eigSum m a) (f a b) k

theorem bridge_dr (m : Nat) (f : C m) :
    bridge (dr m f) = dr m (bridge f) := by
  funext a b k
  exact walsh_smul (eigSum m b) (f a b) k

theorem bridge_dc (m : Nat) (f : C m) :
    bridge (dc m f) = ac m (bridge f) := by
  funext a b k
  exact local_spectral_bridge (f a b) k

theorem right_dl (m : Nat) (f : C m) :
    rightW m (dl m f) = dl m (rightW m f) := by
  funext a b k
  exact Fourier_smul m (eigSum m a) (fun v => f a v k) b

theorem right_dr (m : Nat) (f : C m) :
    rightW m (dr m f) = ar m (rightW m f) := by
  funext a b k
  exact Fourier_adjacency m (fun v => f a v k) b

theorem right_ac (m : Nat) (f : C m) :
    rightW m (ac m f) = ac m (rightW m f) := by
  funext a b k
  simp only [rightW,ac,localAdj,sum4,Int.sub_eq_add_neg,Fourier_add,Fourier_neg]

theorem left_dl (m : Nat) (f : C m) :
    leftW m (dl m f) = al m (leftW m f) := by
  funext a b k
  exact Fourier_adjacency m (fun v => f v b k) a

theorem left_ar (m : Nat) (f : C m) :
    leftW m (ar m f) = ar m (leftW m f) := by
  funext a b k
  exact Fourier_adjacency_swap m m (fun u v => f u v k) a b

theorem left_ac (m : Nat) (f : C m) :
    leftW m (ac m f) = ac m (leftW m f) := by
  funext a b k
  simp only [leftW,ac,localAdj,sum4,Int.sub_eq_add_neg,Fourier_add,Fourier_neg]

theorem U_H (m : Nat) (f : C m) :
    U m (H m f) = G m (U m f) := by
  simp only [U,H,G,bridge_plus,bridge_dl,bridge_dr,bridge_dc,
    right_plus,right_dl,right_dr,right_ac,left_plus,left_dl,left_ar,left_ac]

theorem H_formula (m : Nat) (f : C m) (a b : Word m) (k : Q4) :
    H m f a b k = (3*(2*(m:Int)+1) -
      4*(weight m a + weight m b + (if k=z then 0 else 1))) * f a b k := by
  simp only [H,plus,dl,dr,dc, eigSum_formula, ← Int.add_mul, eigen]
  split <;> congr 1 <;> omega

-- In the same coordinates U carries the geometric group average to B=8P
-- and carries the diagonal spectral generator to Hamming adjacency.
theorem simultaneous (m : Nat) (f : C m) :
    U m (d4sum f) = contrastClosure (U m f) ∧
    U m (H m f) = G m (U m f) ∧
    V m (U m f) = scalar ((4:Int)^m) (scalar ((4:Int)^m) (scalar 4 f)) :=
  ⟨U_d4 m f, U_H m f, VU m f⟩

#print axioms Fourier_swap
#print axioms Fourier_adjacency_swap
#print axioms U_d4
#print axioms VU
#print axioms UV
#print axioms U_H
#print axioms H_formula
#print axioms simultaneous
end ROVGRID.SimultaneousBridge
