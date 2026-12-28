import SpectralGeometricBridge

namespace ROVGRID.TensorSpectralBridge
open ROVGRID.SpectralGeometricBridge

-- Quaternary word coordinates of arbitrary length, not a finite test of m.
def Word : Nat → Type
  | 0 => Unit
  | n+1 => Q4 × Word n

def Fourier : (n : Nat) → (Word n → Int) → Word n → Int
  | 0, f, x => f x
  | n+1, f, x => walsh (fun a => Fourier n (fun y => f (a,y)) x.2) x.1

def eigSum : (n : Nat) → Word n → Int
  | 0, _ => 0
  | n+1, x => eigen x.1 + eigSum n x.2

def diagonal (n : Nat) (f : Word n → Int) (x : Word n) : Int := eigSum n x * f x

-- Every edge changes exactly one quaternary coordinate, to any other value.
def adjacency : (n : Nat) → (Word n → Int) → Word n → Int
  | 0, _, _ => 0
  | n+1, f, x =>
      localAdj (fun a => f (a,x.2)) x.1 +
      adjacency n (fun y => f (x.1,y)) x.2

theorem Fourier_add (n : Nat) (f g : Word n → Int) (x : Word n) :
    Fourier n (fun y => f y + g y) x = Fourier n f x + Fourier n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Fourier, ih, walsh_add]

theorem Fourier_neg (n : Nat) (f : Word n → Int) (x : Word n) :
    Fourier n (fun y => -f y) x = -Fourier n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Fourier, ih, walsh_neg]

theorem Fourier_smul (n : Nat) (r : Int) (f : Word n → Int) (x : Word n) :
    Fourier n (fun y => r * f y) x = r * Fourier n f x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Fourier, ih, walsh_smul]

theorem adjacency_add (n : Nat) (f g : Word n → Int) (x : Word n) :
    adjacency n (fun y => f y + g y) x = adjacency n f x + adjacency n g x := by
  induction n with
  | zero => simp [adjacency]
  | succ n ih =>
    simp only [adjacency, ih, localAdj, sum4]
    omega

theorem adjacency_neg (n : Nat) (f : Word n → Int) (x : Word n) :
    adjacency n (fun y => -f y) x = -adjacency n f x := by
  induction n with
  | zero => simp [adjacency]
  | succ n ih =>
    simp only [adjacency, ih, localAdj, sum4]
    omega

theorem Fourier_walsh_swap (n : Nat) (f : Q4 → Word n → Int) (k : Q4) (x : Word n) :
    Fourier n (fun y => walsh (fun a => f a y) k) x =
      walsh (fun a => Fourier n (f a) x) k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh, Fourier_add, Fourier_neg]

theorem adjacency_walsh_swap (n : Nat) (f : Q4 → Word n → Int) (k : Q4) (x : Word n) :
    adjacency n (fun y => walsh (fun a => f a y) k) x =
      walsh (fun a => adjacency n (f a) x) k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh, adjacency_add, adjacency_neg]

theorem Fourier_square (n : Nat) (f : Word n → Int) (x : Word n) :
    Fourier n (Fourier n f) x = (4:Int)^n * f x := by
  induction n with
  | zero => simp [Fourier]
  | succ n ih =>
    obtain ⟨k,x⟩ := x
    change walsh (fun a => Fourier n (fun y =>
      walsh (fun b => Fourier n (fun u => f (b,u)) y) a) x) k =
      (4:Int)^(n+1) * f (k,x)
    calc
      _ = walsh (fun a => walsh (fun b => Fourier n
          (Fourier n (fun u => f (b,u))) x) a) k := by
        congr 1
        funext a
        exact Fourier_walsh_swap n (fun b => Fourier n (fun u => f (b,u))) a x
      _ = walsh (walsh (fun b => (4:Int)^n * f (b,x))) k := by
        simp only [ih]
      _ = 4 * ((4:Int)^n * f (k,x)) := walsh_square _ _
      _ = _ := by simp [Int.pow_succ, Int.mul_assoc, Int.mul_comm]

theorem Fourier_adjacency (n : Nat) (f : Word n → Int) (x : Word n) :
    Fourier n (diagonal n f) x = adjacency n (Fourier n f) x := by
  induction n with
  | zero => simp [Fourier,diagonal,eigSum,adjacency]
  | succ n ih =>
    obtain ⟨k,x⟩ := x
    let g : Q4 → Int := fun a => Fourier n (fun y => f (a,y)) x
    change walsh (fun a => Fourier n (fun y =>
      (eigen a + eigSum n y) * f (a,y)) x) k =
      localAdj (walsh g) k + adjacency n (fun y =>
        walsh (fun a => Fourier n (fun u => f (a,u)) y) k) x
    have hf : (fun a => Fourier n (fun y =>
        (eigen a + eigSum n y) * f (a,y)) x) =
        (fun a => eigen a * g a +
          adjacency n (Fourier n (fun y => f (a,y))) x) := by
      funext a
      simp only [Int.add_mul, Fourier_add, Fourier_smul, g]
      exact congrArg (fun v => eigen a * Fourier n (fun y => f (a,y)) x + v)
        (ih (fun y => f (a,y)) x)
    rw [hf, walsh_add, local_spectral_bridge, ← adjacency_walsh_swap]

def weight : (n : Nat) → Word n → Int
  | 0, _ => 0
  | n+1, x => (if x.1 = z then 0 else 1) + weight n x.2

theorem eigSum_formula (n : Nat) (x : Word n) :
    eigSum n x = 3*(n:Int)-4*weight n x := by
  induction n with
  | zero => simp [eigSum,weight]
  | succ n ih =>
    obtain ⟨k,x⟩ := x
    simp only [eigSum,weight,ih,eigen]
    split <;> omega

#print axioms Fourier_add
#print axioms Fourier_neg
#print axioms Fourier_smul
#print axioms adjacency_add
#print axioms adjacency_neg
#print axioms Fourier_walsh_swap
#print axioms adjacency_walsh_swap
#print axioms Fourier_square
#print axioms Fourier_adjacency
#print axioms eigSum_formula
end ROVGRID.TensorSpectralBridge
