import Std
namespace ROVGRID.Spirit
def R (n x : Int) := 2*n+1-x
def H (n x : Int) := if x≤n then x+n else x-n
theorem conserved (n x : Int) (a : 1≤x) (b : x≤2*n) :
    R n (R n x)=x ∧ H n (H n x)=x ∧ R n (H n x)=H n (R n x) ∧
    x+R n x+H n x+R n (H n x)=4*n+2 := by
  unfold H R
  grind
theorem burnside (n : Int) :
    n*(2*n-1)+n+n+n=2*(n*(n+1)) := by grind
theorem equalSteps (n u d : Int) :
    (u+d+9*n)-(u+d)=(u+10*d)-(u+d+9*n) ↔ d=2*n := by omega
theorem encoding (n u d : Int) (hn : 0<n) (hu : 0≤u) :
    (d=2*n ∧ 4*(u+d)^2+(u+d+9*n)^2=4*(9*n)^2) ↔
    ∃ k : Int, 0<k ∧ n=5*k ∧ d=10*k ∧ u=17*k := by
  constructor
  · rintro ⟨e,h⟩
    have z : (5*(u+d)-27*n)*(u+d+9*n)=0 := by grind
    rcases Int.mul_eq_zero.mp z with q|q
    · exact ⟨n/5,by omega⟩
    · omega
  · rintro ⟨k,h,rfl,rfl,rfl⟩
    constructor <;> grind
theorem mod9 (q d : Nat) : (d*10^q)%9=(9*q+d)%9 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    omega
theorem crt (x y : Nat) :
    (481*x+408*y)%888%24=x%24 ∧ (481*x+408*y)%888%37=y%37 := by omega
theorem inverse (z : Nat) : (481*(z%24)+408*(z%37))%888=z%888 := by omega
theorem face (a b c : Int) :
    (a*b)*(a*c)=a^2*(b*c) ∧ (a*b)*(b*c)=b^2*(a*c) ∧
    (a*c)*(b*c)=c^2*(a*b) := by grind
theorem roots (x : Int) : x^3-54*x^2+888*x-4160=0 ↔ x=8 ∨ x=20 ∨ x=26 := by
  rw [show x^3-54*x^2+888*x-4160=(x-8)*(x-20)*(x-26) by grind]
  simp only [Int.mul_eq_zero]
  omega
theorem weights (a d : Int) :
    (a-(a+2*d))*(a-(a+3*d))=6*d^2 ∧
    ((a+2*d)-a)*((a+2*d)-(a+3*d))= -2*d^2 ∧
    ((a+3*d)-a)*((a+3*d)-(a+2*d))=3*d^2 ∧
    (-2*d^2)*(3*d^2)+(6*d^2)*(3*d^2)+(6*d^2)*(-2*d^2)=0 := by grind
end ROVGRID.Spirit
