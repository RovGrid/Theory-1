import Std

namespace ROVGRID.SpectralGeometricBridge

abbrev Q4 := Bool × Bool
def z : Q4 := (false, false)
def sum4 (f : Q4 → Int) : Int :=
  f (false,false) + f (false,true) + f (true,false) + f (true,true)

def walsh (f : Q4 → Int) (k : Q4) : Int :=
  f (false,false) +
    (if k.2 then -f (false,true) else f (false,true)) +
    (if k.1 then -f (true,false) else f (true,false)) +
    (if Bool.xor k.1 k.2 then -f (true,true) else f (true,true))

def eigen (k : Q4) : Int := if k = z then 3 else -1
def localAdj (f : Q4 → Int) (k : Q4) : Int := sum4 f - f k

theorem walsh_add (f g : Q4 → Int) (k : Q4) :
    walsh (fun a => f a + g a) k = walsh f k + walsh g k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh] <;> omega

theorem walsh_neg (f : Q4 → Int) (k : Q4) :
    walsh (fun a => -f a) k = -walsh f k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh] <;> omega

theorem walsh_smul (r : Int) (f : Q4 → Int) (k : Q4) :
    walsh (fun a => r * f a) k = r * walsh f k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh, Int.mul_add, Int.mul_neg]

theorem walsh_square (f : Q4 → Int) (k : Q4) :
    walsh (walsh f) k = 4 * f k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh] <;> omega

theorem walsh_injective : Function.Injective walsh := by
  intro f g h
  funext k
  have hh := congrArg (fun w => walsh w k) h
  rw [walsh_square, walsh_square] at hh
  omega

-- Exact unnormalized Fourier conjugacy for a single quaternary direction.
theorem local_spectral_bridge (f : Q4 → Int) (k : Q4) :
    walsh (fun a => eigen a * f a) k = localAdj (walsh f) k := by
  obtain ⟨a,b⟩ := k
  cases a <;> cases b <;> simp [walsh, eigen, z, localAdj, sum4] <;> omega

-- Radii a,b and the two signs k are the coordinates of a folded even square.
-- Each of the two independent reflections changes one sign; the third
-- generator swaps (a,s) with (b,t).
abbrev Coeff (α : Type) := α → α → Q4 → Int

def d4sum {α : Type} (f : Coeff α) : Coeff α :=
  fun a b _ => sum4 (f a b) + sum4 (f b a)

def contrastClosure {α : Type} (f : Coeff α) : Coeff α :=
  fun a b k => if k = z then 4 * (f a b k + f b a k) else 0

def bridge {α : Type} (f : Coeff α) : Coeff α :=
  fun a b => walsh (f a b)

theorem bridge_square {α : Type} (f : Coeff α) (a b : α) (k : Q4) :
    bridge (bridge f) a b k = 4 * f a b k := walsh_square (f a b) k

theorem bridge_injective {α : Type} : Function.Injective (bridge : Coeff α → Coeff α) := by
  intro f g h
  funext a b k
  have hh := congrArg (fun w => bridge w a b k) h
  rw [bridge_square, bridge_square] at hh
  omega

theorem d4_operator_bridge {α : Type} (f : Coeff α) :
    bridge (d4sum f) = contrastClosure (bridge f) := by
  funext a b k
  obtain ⟨s,t⟩ := k
  cases s <;> cases t <;>
    simp [bridge, d4sum, contrastClosure, walsh, z, sum4] <;> omega

-- Moving from a radius and a sign to an ordinary even-grid coordinate.
def unfoldCoord (N : Nat) (a : Fin N) (s : Bool) : Fin (N+N) :=
  if s then ⟨N+N-1-a.val, by omega⟩ else ⟨a.val, by omega⟩

def foldRadius (N : Nat) (x : Fin (N+N)) : Fin N :=
  if h : x.val < N then ⟨x.val, h⟩ else ⟨N+N-1-x.val, by omega⟩

def foldSign (N : Nat) (x : Fin (N+N)) : Bool := decide (N ≤ x.val)

theorem fold_unfold_radius (N : Nat) (a : Fin N) (s : Bool) :
    foldRadius N (unfoldCoord N a s) = a := by
  cases s
  · apply Fin.ext
    simp [unfoldCoord, foldRadius, a.isLt]
  · apply Fin.ext
    simp [unfoldCoord, foldRadius]
    split <;> simp <;> omega

theorem fold_unfold_sign (N : Nat) (a : Fin N) (s : Bool) :
    foldSign N (unfoldCoord N a s) = s := by
  cases s <;> simp [foldSign, unfoldCoord] <;> omega

theorem unfold_fold (N : Nat) (x : Fin (N+N)) :
    unfoldCoord N (foldRadius N x) (foldSign N x) = x := by
  apply Fin.ext
  by_cases h : x.val < N
  · have h' : ¬ N ≤ x.val := by omega
    simp [unfoldCoord, foldRadius, foldSign, h, h']
  · have h' : N ≤ x.val := by omega
    simp [unfoldCoord, foldRadius, foldSign, h, h']
    omega

def reflect (N : Nat) (x : Fin (N+N)) : Fin (N+N) :=
  ⟨N+N-1-x.val, by omega⟩

theorem reflection_is_sign_flip (N : Nat) (a : Fin N) (s : Bool) :
    reflect N (unfoldCoord N a s) = unfoldCoord N a (!s) := by
  apply Fin.ext
  cases s <;> simp [reflect, unfoldCoord] <;> omega

-- The scaled orbit sum in actual ordinary grid coordinates.
abbrev Grid (N : Nat) := Fin (N+N) → Fin (N+N) → Int

def gridTransport (N : Nat) (f : Grid N) : Coeff (Fin N) :=
  fun a b k => f (unfoldCoord N a k.1) (unfoldCoord N b k.2)

def gridRecover (N : Nat) (f : Coeff (Fin N)) : Grid N :=
  fun x y => f (foldRadius N x) (foldRadius N y) (foldSign N x,foldSign N y)

theorem transport_inverse (N : Nat) (f : Grid N) :
    gridRecover N (gridTransport N f) = f := by
  funext x y
  simp [gridRecover,gridTransport,unfold_fold]

theorem recover_inverse (N : Nat) (f : Coeff (Fin N)) :
    gridTransport N (gridRecover N f) = f := by
  funext a b k
  obtain ⟨s,t⟩ := k
  simp [gridRecover,gridTransport,fold_unfold_radius,fold_unfold_sign]

def gridD4 (N : Nat) (f : Grid N) : Grid N :=
  fun x y =>
    f x y + f x (reflect N y) +
    f (reflect N x) y + f (reflect N x) (reflect N y) +
    f y x + f y (reflect N x) +
    f (reflect N y) x + f (reflect N y) (reflect N x)

theorem grid_transport_d4 (N : Nat) (f : Grid N) :
    gridTransport N (gridD4 N f) = d4sum (gridTransport N f) := by
  funext a b k
  obtain ⟨s,t⟩ := k
  cases s <;> cases t <;>
    simp [gridTransport,gridD4,d4sum,sum4,reflection_is_sign_flip] <;> omega

theorem exact_geometric_conjugacy (N : Nat) (f : Grid N) :
    bridge (gridTransport N (gridD4 N f)) =
      contrastClosure (bridge (gridTransport N f)) := by
  rw [grid_transport_d4,d4_operator_bridge]

-- For integer data the unnormalized transform has an inverse after scaling
-- by four; over the rationals this gives an actual linear conjugacy.
theorem exact_geometric_reconstruction_scaled (N : Nat) (f : Grid N) (x y : Fin (N+N)) :
    gridRecover N (bridge (bridge (gridTransport N f))) x y = 4 * f x y := by
  simp [gridRecover, bridge_square, gridTransport, unfold_fold]

#print axioms walsh_square
#print axioms local_spectral_bridge
#print axioms d4_operator_bridge
#print axioms grid_transport_d4
#print axioms exact_geometric_conjugacy
#print axioms exact_geometric_reconstruction_scaled

end ROVGRID.SpectralGeometricBridge
