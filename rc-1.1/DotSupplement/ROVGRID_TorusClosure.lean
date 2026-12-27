import Std
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
namespace ROVGRID.TorusClosure

-- Exact canonical representatives in a 16 x 16 x 4 address space.
def address (x y : Nat) : Nat := 64 * min x y + 4 * max x y
def selected (i : Nat) : Bool := (i % 4 == 0) && (i / 64 ≤ (i / 4) % 16)
def selectedAddresses : List Nat := (List.range 1024).filter selected
def complementaryAddresses : List Nat := (List.range 1024).filter fun i => !selected i

theorem canonical_swap (x y : Nat) : address x y = address y x := by
  simp [address, Nat.min_comm, Nat.max_comm]

theorem canonical_representative (x y : Nat) (hx : x < 16) (hy : y < 16) :
    address x y < 1024 ∧ selected (address x y) = true := by
  unfold address selected
  by_cases h : x ≤ y
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · have h' : y ≤ x := by omega
    rw [Nat.min_eq_right h', Nat.max_eq_left h']
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

theorem sorted_representative_unique (x y x' y' : Nat)
    (hxy : x ≤ y) (hxy' : x' ≤ y') (hy : y < 16) (hy' : y' < 16)
    (h : address x y = address x' y') : x = x' ∧ y = y' := by
  simp only [address, Nat.min_eq_left hxy, Nat.max_eq_right hxy,
    Nat.min_eq_left hxy', Nat.max_eq_right hxy'] at h
  omega

theorem canonical_counts :
    selectedAddresses.length = 136 ∧ complementaryAddresses.length = 888 ∧
    (List.range 1024).length = selectedAddresses.length + complementaryAddresses.length := by
  decide +kernel

-- General reversible torus algebra. The identities supply explicit
-- divisibility witnesses, not just enumeration of selected coordinates.
def p (h : Int) := 2*h+1
def q (h : Int) := 4*h+1
def period (h : Int) := p h*q h
def restore (h x y : Int) := 2*q h*x - 8*p h*y

theorem period_polynomial (h : Int) : period h = 8*h^2+6*h+1 := by
  unfold period p q
  grind

theorem torus_coprime_witness (h : Int) : 2*p h-q h=1 := by simp [p,q]; omega
theorem step_coprime_witnesses (h : Int) : p h-2*h=1 ∧ q h-4*h=1 := by constructor <;> simp [p,q] <;> omega

theorem restore_forward (h n u v : Int) :
  restore h (h*n-p h*u) (h*n-q h*v) - n = period h * (-n-2*u+8*v) := by
  unfold restore period p q
  grind

theorem restore_backward_p (h x y : Int) :
  h*restore h x y-x = p h*((4*h-1)*x-8*h*y) := by
  unfold restore p q
  grind

theorem restore_backward_q (h x y : Int) :
  h*restore h x y-y = q h*(2*h*x-q h*y) := by
  unfold restore p q
  grind

theorem generator_selection (A h : Int) (hA : 0<A)
    (h1 : 2*h+1=3*A^2+3*A+1) (h2 : 2*h+1=4*A^2+1) :
    A=3 ∧ h=18 := by
  have hz : A*(A-3)=0 := by grind
  rcases Int.mul_eq_zero.mp hz with e|e <;> omega

theorem selected_torus : p 18=37 ∧ q 18=73 ∧ period 18=2701 := by decide

def phase (n : Int) : Int × Int := ((18*n)%37, (18*n)%73)
def recover (x y : Int) : Int := (146*x-296*y)%2701

theorem exact_inverse (n : Int) : recover (phase n).1 (phase n).2 = n%2701 := by
  unfold recover phase
  omega

theorem exact_surjective (x y : Int) (hx : 0≤x ∧ x<37) (hy : 0≤y ∧ y<73) :
    phase (recover x y) = (x,y) := by
  unfold phase recover
  congr 1 <;> omega

theorem first_return (n : Int) : phase n = (0,0) ↔ n%2701=0 := by
  constructor
  · intro h
    have e := exact_inverse n
    rw [h] at e
    simpa [recover] using e.symm
  · intro h
    have e := exact_surjective 0 0 (by decide) (by decide)
    unfold phase at *
    congr 1 <;> omega

theorem first_positive_return (n : Int) (hn : 0<n) (hc : phase n=(0,0)) : 2701≤n := by
  have h := (first_return n).mp hc
  omega

theorem phase_injective_residue (n m : Int) (h : phase n=phase m) : n%2701=m%2701 := by
  rw [← exact_inverse n, ← exact_inverse m, h]

-- Capacity: exact discrete state count; no logarithm or physical axiom.
def capacity (q N d : Nat) : Nat := q^(N^d)
theorem capacity_zero_dimension (q N : Nat) : capacity q N 0 = q := by simp [capacity]
theorem capacity_scale_ratio (q N d : Nat) (L eps scale : Int) (h : L=eps*N) :
    scale*L=(scale*eps)*N ∧ capacity q N d = q^(N^d) := by
  constructor
  · rw [h]; grind
  · rfl

-- A finite reversible example need not have a single orbit.
def update (x : Bool × Bool) := (!x.1,x.2)
theorem update_involution (x : Bool × Bool) : update (update x) = x := by
  cases x with | mk a b => cases a <;> cases b <;> decide

def iterate (n : Nat) (x : Bool × Bool) : Bool × Bool :=
  match n with | 0 => x | n+1 => update (iterate n x)
theorem second_invariant (n : Nat) (x : Bool × Bool) : (iterate n x).2=x.2 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [iterate,update] using ih
theorem multiple_orbits (n : Nat) : iterate n (false,false) ≠ (false,true) := by
  intro h
  have e := second_invariant n (false,false)
  rw [h] at e
  contradiction

-- The earlier verified global cuboid minimization is retained. This
-- separate certificate checks the two exact minimizing cases.
theorem twin_volumes :
  (8*20+8*26+20*26 : Nat)=888 ∧
  (10*16+10*28+16*28 : Nat)=888 ∧
  (8+20+26 : Nat)=54 ∧ (10+16+28 : Nat)=54 ∧
  (8*20*26 : Nat)=4160 ∧ (10*16*28 : Nat)=4480 ∧ (4160:Nat)<4480 := by decide


-- Independent finite certificate for positive *sorted* integer boxes.
def boxOK (a b c : Nat) : Prop :=
  0<a ∧ a≤b ∧ b≤c ∧ a*b+a*c+b*c=888
def derivedThird (a b : Nat) : Nat := (888-a*b)/(a+b)
theorem box_bounds (a b c : Nat) (h : boxOK a b c) : a≤17 ∧ b≤29 := by
  rcases h with ⟨ha,hab,hbc,he⟩
  have h1 : a*a≤a*b := Nat.mul_le_mul_left a hab
  have h2 : a*a≤a*c := Nat.mul_le_mul_left a (Nat.le_trans hab hbc)
  have h3 : a*a≤b*c := Nat.mul_le_mul hab (Nat.le_trans hab hbc)
  have h4 : b*b≤b*c := Nat.mul_le_mul_left b hbc
  constructor
  · by_cases hh : a≤17
    · exact hh
    · have h5 : 18≤a := by omega
      have h6 : 18*18≤a*a := Nat.mul_le_mul h5 h5
      omega
  · by_cases hh : b≤29
    · exact hh
    · have h5 : 30≤b := by omega
      have h6 : 30*30≤b*b := Nat.mul_le_mul h5 h5
      omega

theorem box_third (a b c : Nat) (h : boxOK a b c) : derivedThird a b=c := by
  rcases h with ⟨ha,hab,hbc,he⟩
  have hz : (a+b)*c=888-a*b := by rw [Nat.add_mul]; omega
  unfold derivedThird
  rw [←hz, Nat.mul_div_cancel_left c (by omega)]

-- The bound is general; only the two remaining free coordinates are enumerated.
theorem box_certificate : ∀ a : Fin 18, ∀ b : Fin 30,
    let c := derivedThird a.val b.val
    boxOK a.val b.val c →
    54≤a.val+b.val+c ∧ ((a.val+b.val+c=54) ↔
      ((a.val,b.val,c) = (8,20,26) ∨ (a.val,b.val,c)=(10,16,28))) := by
  unfold boxOK
  decide +kernel

theorem box_minimum_classification (a b c : Nat) (h : boxOK a b c) :
    54≤a+b+c ∧ (a+b+c=54 ↔ (a,b,c)=(8,20,26) ∨ (a,b,c)=(10,16,28)) := by
  obtain ⟨ha,hb⟩ := box_bounds a b c h
  have e := box_third a b c h
  have cert := box_certificate ⟨a,by omega⟩ ⟨b,by omega⟩
  simp only at cert
  rw [e] at cert
  exact cert h

theorem box_lexicographic_unique (a b c : Nat) (h : boxOK a b c)
    (hs : a+b+c=54) :
    a*b*c≤4160 ↔ (a,b,c)=(8,20,26) := by
  have e := (box_minimum_classification a b c h).2.mp hs
  rcases e with e|e
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    decide
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    decide


-- Explicit independent-coordinate enumeration for the capacity law.
def words (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | n+1 => (List.finRange q).flatMap fun x => (words q n).map (x :: ·)

theorem map_constant_sum {T : Type} (xs : List T) (c : Nat) :
    (xs.map (fun _ => c)).sum=xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem words_length (q n : Nat) : (words q n).length=q^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp [words, List.length_flatMap, map_constant_sum, ih, Nat.pow_succ, Nat.mul_comm]

theorem grid_cell_count (N d : Nat) : (words N d).length=N^d := words_length N d
theorem grid_configuration_count (q N d : Nat) :
    (words q (words N d).length).length = capacity q N d := by
  rw [words_length, words_length]
  rfl

def phase888 (n : Int) : Int × Int := ((18*n)%37,(18*n)%24)
theorem phase888_period (n : Int) : phase888 n=(0,0) ↔ n%148=0 := by
  unfold phase888
  simp only [Prod.mk.injEq]
  omega

theorem phase888_minimum (n : Int) (hn : 0<n) (h : phase888 n=(0,0)) : 148≤n := by
  have e := (phase888_period n).mp h
  omega

theorem torus_partition_arithmetic : (37*73 : Nat)=37+3*(37*24) ∧
  37*24=888 ∧ 888=6*148 := by decide

end ROVGRID.TorusClosure
