import GridWordBridge

namespace ROVGRID.NormBridge
open ROVGRID.SpectralGeometricBridge ROVGRID.TensorSpectralBridge
open ROVGRID.SimultaneousBridge ROVGRID.GridWordBridge

def sq (x : Int) : Int := x*x

theorem walsh_parseval (f : Q4 → Int) :
    sum4 (fun q => sq (walsh f q)) = 4 * sum4 (fun q => sq (f q)) := by
  simp [sum4, walsh, sq]
  grind

def wordSum : (n : Nat) → (Word n → Int) → Int
  | 0, f => f ()
  | n+1, f => sum4 (fun a => wordSum n (fun x => f (a,x)))

theorem wordSum_add (n : Nat) (f g : Word n → Int) :
    wordSum n (fun x => f x + g x) = wordSum n f + wordSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wordSum, ih, sum4]; omega

theorem wordSum_scale (n : Nat) (r : Int) (f : Word n → Int) :
    wordSum n (fun x => r*f x) = r*wordSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum, ih, sum4, Int.mul_add]

theorem wordSum_sum4 (n : Nat) (f : Q4 → Word n → Int) :
    wordSum n (fun x => sum4 (fun a => f a x)) =
      sum4 (fun a => wordSum n (f a)) := by
  simp only [sum4,wordSum_add]

theorem wordSum_swap (n m : Nat) (f : Word n → Word m → Int) :
    wordSum n (fun x => wordSum m (f x)) =
      wordSum m (fun y => wordSum n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [wordSum_sum4]
    congr 1
    funext a
    exact ih (fun x => f (a,x))

def normWord (n : Nat) (f : Word n → Int) : Int := wordSum n (fun x => sq (f x))

theorem Fourier_parseval (n : Nat) (f : Word n → Int) :
    normWord n (Fourier n f) = (4:Int)^n * normWord n f := by
  induction n with
  | zero => simp [normWord,wordSum,Fourier]
  | succ n ih =>
    let g : Q4 → Word n → Int := fun a => Fourier n (fun y => f (a,y))
    change sum4 (fun a => wordSum n (fun x => sq (walsh (fun b => g b x) a))) =
      (4:Int)^(n+1) * sum4 (fun a => wordSum n (fun x => sq (f (a,x))))
    rw [← wordSum_sum4]
    have h : (fun x => sum4 (fun a => sq (walsh (fun b => g b x) a))) =
        fun x => 4 * sum4 (fun a => sq (g a x)) := by
      funext x; exact walsh_parseval (fun b => g b x)
    rw [h,wordSum_scale,wordSum_sum4]
    have h2 : (fun a => wordSum n (fun x => sq (g a x))) =
        fun a => (4:Int)^n * wordSum n (fun x => sq (f (a,x))) := by
      funext a
      exact ih (fun y => f (a,y))
    rw [h2]
    simp [sum4, Int.pow_succ, Int.mul_add, Int.mul_assoc, Int.mul_comm]

def normCoeff (m : Nat) (f : C m) : Int :=
    wordSum m (fun a => wordSum m (fun b => sum4 (fun k => sq (f a b k))))

theorem central_parseval (m : Nat) (f : C m) :
    normCoeff m (bridge f) = 4 * normCoeff m f := by
  unfold normCoeff
  simp only [bridge, walsh_parseval, wordSum_scale]

theorem right_parseval (m : Nat) (f : C m) :
    normCoeff m (rightW m f) = (4:Int)^m * normCoeff m f := by
  have h (a : Word m) :
      wordSum m (fun b => sum4 (fun k => sq (rightW m f a b k))) =
        (4:Int)^m * wordSum m (fun b => sum4 (fun k => sq (f a b k))) := by
    rw [wordSum_sum4,wordSum_sum4]
    have hp : (fun k => wordSum m (fun b => sq (rightW m f a b k))) =
        fun k => (4:Int)^m * wordSum m (fun b => sq (f a b k)) := by
      funext k
      exact Fourier_parseval m (fun b => f a b k)
    rw [hp]
    simp [sum4,Int.mul_add]
  unfold normCoeff
  simp only [h,wordSum_scale]

theorem normCoeff_swap (m : Nat) (f : C m) :
    normCoeff m (fun a b k => f b a k) = normCoeff m f := by
  unfold normCoeff
  exact wordSum_swap m m (fun a b => sum4 (fun k => sq (f b a k)))

theorem left_parseval (m : Nat) (f : C m) :
    normCoeff m (leftW m f) = (4:Int)^m * normCoeff m f := by
  have h := right_parseval m (fun a b k => f b a k)
  change normCoeff m (fun a b k => leftW m f b a k) =
    (4:Int)^m * normCoeff m (fun a b k => f b a k) at h
  simpa only [normCoeff_swap] using h

theorem full_parseval (m : Nat) (f : C m) :
    normCoeff m (U m f) = (4:Int)^(2*m+1) * normCoeff m f := by
  simp only [U,left_parseval,right_parseval,central_parseval]
  rw [Int.pow_succ,show 2*m=m+m by omega, Int.pow_add]
  ac_rfl

#print axioms walsh_parseval
#print axioms Fourier_parseval
#print axioms central_parseval
#print axioms right_parseval
#print axioms left_parseval
#print axioms full_parseval
end ROVGRID.NormBridge
