import Mathlib

/- WitnessAndTriangle | Lab | 42d2d72eaff9cb4ba9c9b56638afc50b41a49dc1 | discovery/symlean/Discovery.lean (two ordinary Lean namespaces) | historical check 49247428488 (historical SymLean); local Mathlib port -/
section
namespace TriangularClosure
def M (a : ℝ) : ℝ := 2*a^3+1
def D (a : ℝ) : ℝ := 2*a^2
noncomputable def T (n : ℝ) : ℝ := n*(n+1)/2

theorem center_factor (a : ℝ) :
    2*(T (a^2+1)-M a) = a^2*(a-3)*(a-1) := by
  unfold T M
  ring

theorem gap_factor (a : ℝ) :
    2*(T ((a+1)^2)-T (a^2+1)-a^4) =
      -2*a*(a-3)*(a^2+a+1) := by
  unfold T
  ring

theorem difference_factor (a : ℝ) :
    2*((M a)^2-(D a)^2-T (M a+D a)) =
      2*a^2*(a-3)*(2*a^3+2*a^2+1) := by
  unfold M D T
  ring

theorem sum_factor (a : ℝ) :
    2*((M a)^2+(D a)^2-T (a^4)-T (2*a+1)) =
      -a*(a-3)*(a^6+3*a^5+a^4+3*a^3+2*a^2-2*a-2) := by
  unfold M D T
  ring

theorem lower_triangle_factor (a : ℝ) :
    2*(T (M a-D a)-(M a-D a)*(D a+1)) =
      2*a^2*(a-3)*(2*a^3-2*a^2+1) := by
  unfold M D T
  ring

theorem sum_difference_gap (a : ℝ) :
    ((M a)^2+(D a)^2)-((M a)^2-(D a)^2) = 8*a^4 := by
  unfold M D
  ring

theorem progression_first (k : ℝ) :
    T (9*k+1) = 1+27*(3*k^2+k)/2 := by
  unfold T
  ring

theorem progression_second (k : ℝ) :
    T (9*k+7) = 1+27*(3*k^2+5*k+2)/2 := by
  unfold T
  ring

theorem selected_values :
    M 3=55 ∧ D 3=18 ∧ M 3-D 3=37 ∧ M 3+D 3=73 ∧
    T 10=55 ∧ T 16=136 ∧ T 37=703 ∧ T 73=2701 ∧
    (M 3)^2-(D 3)^2=2701 ∧ (M 3)^2+(D 3)^2=3349 ∧
    T 81+T 7=3349 ∧ (17:ℝ)*197=3349 := by
  norm_num [M,D,T]

#print axioms center_factor
#print axioms gap_factor
#print axioms difference_factor
#print axioms sum_factor
#print axioms lower_triangle_factor
#print axioms sum_difference_gap
#print axioms progression_first
#print axioms progression_second
#print axioms selected_values
end TriangularClosure



-- Universal finite-state witness model. These are mathematical definitions,
-- not assertions that this model is the physical universe.
namespace UniversalWitnessClosure

set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Minimal distinction: a distinguished origin and three other states.
def bitPairs : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

theorem one_three :
    bitPairs.length = 4 ∧
    (bitPairs.filter (fun x => decide (x = (false,false)))).length = 1 ∧
    (bitPairs.filter (fun x => decide (x ≠ (false,false)))).length = 3 := by
  decide

-- Internal reversible recording, parameterized by an arbitrary channel.
def toggle (c w : Bool) : Bool := if c then !w else w

theorem toggle_twice (c w : Bool) : toggle c (toggle c w) = w := by
  cases c <;> cases w <;> rfl

def record {X : Type} (c : X → Bool) (s : X × Bool) : X × Bool :=
  (s.1, toggle (c s.1) s.2)

theorem record_involutive {X : Type} (c : X → Bool) :
    Function.Involutive (record c) := by
  intro s
  rcases s with ⟨x,w⟩
  change (x, toggle (c x) (toggle (c x) w)) = (x,w)
  rw [toggle_twice]

theorem record_injective {X : Type} (c : X → Bool) :
    Function.Injective (record c) :=
  (record_involutive c).injective

theorem record_preserves_source {X : Type} (c : X → Bool) (s : X × Bool) :
    (record c s).1 = s.1 := rfl

theorem blank_witness_reads {X : Type} (c : X → Bool) (x : X) :
    (record c (x,false)).2 = c x := by
  change toggle (c x) false = c x
  cases c x <;> rfl

-- A many-to-one readout cannot recover distinctions it discards.
theorem no_recovery_of_collision {X Y : Type} (c : X → Y)
    (x y : X) (hxy : x ≠ y) (hc : c x = c y) :
    ¬ (∃ r : Y → X, Function.LeftInverse r c) := by
  rintro ⟨r,hr⟩
  apply hxy
  calc
    x = r (c x) := (hr x).symm
    _ = r (c y) := congrArg r hc
    _ = y := hr y

-- Construct complementary idempotent operators from a specified channel mask.
def project {X : Type} (p : X → Bool) (f : X → ℚ) : X → ℚ :=
  fun x => if p x then f x else 0

theorem projection_idempotent {X : Type} (p : X → Bool) (f : X → ℚ) :
    project p (project p f) = project p f := by
  funext x
  cases h : p x <;> simp [project,h]

theorem complementary_annihilation {X : Type} (p : X → Bool) (f : X → ℚ) :
    project p (project (fun x => !p x) f) = fun _ => 0 := by
  funext x
  cases h : p x <;> simp [project,h]

theorem complementary_reconstruction {X : Type} (p : X → Bool) (f : X → ℚ) :
    (fun x => project p f x + project (fun y => !p y) f x) = f := by
  funext x
  cases h : p x <;> simp [project,h]

-- This is a pointwise quadratic identity, not a physical energy law.
theorem quadratic_partition {X : Type} (p : X → Bool) (f : X → ℚ) (x : X) :
    (project p f x)^2 + (project (fun y => !p y) f x)^2 = (f x)^2 := by
  cases h : p x <;> simp [project,h]

theorem project_additive {X : Type} (p : X → Bool) (f g : X → ℚ) :
    project p (fun x => f x + g x) =
      fun x => project p f x + project p g x := by
  funext x
  cases h : p x <;> simp [project,h]

-- ROVGRID finite realization with a specified gate and triangular ordering.
def configs : List (ℕ × ℕ × ℕ) :=
  (List.range 4).flatMap fun g =>
    (List.range 16).flatMap fun i =>
      (List.range 16).map fun j => (g,i,j)

def visible (s : ℕ × ℕ × ℕ) : Bool :=
  decide (s.1 = 0 ∧ s.2.1 ≤ s.2.2)

theorem selected_partition :
    configs.length = 1024 ∧
    (configs.filter visible).length = 136 ∧
    (configs.filter (fun x => !visible x)).length = 888 := by
  decide

theorem triangular_bridge :
    (4:ℝ)*16^2 = 1024 ∧
    TriangularClosure.T 16 = 136 ∧
    4*16^2-TriangularClosure.T 16 = 888 := by
  norm_num [TriangularClosure.T]

-- An explicit non-identifiability test: two reversible laws, same readout.
def readout (s : Bool × Bool) : Bool := s.1
def hiddenFlip (s : Bool × Bool) : Bool × Bool := (s.1,!s.2)

theorem hidden_flip_involutive : Function.Involutive hiddenFlip := by
  intro s
  rcases s with ⟨x,y⟩
  cases y <;> rfl

theorem hidden_flip_invisible (s : Bool × Bool) :
    readout (hiddenFlip s) = readout s := rfl

theorem hidden_flip_distinct : hiddenFlip ≠ id := by
  intro h
  have hh := congrFun h (false,false)
  simp [hiddenFlip] at hh

theorem readout_collision :
    ¬ Function.Injective readout := by
  intro h
  have hh : ((false,false) : Bool × Bool) = (false,true) := h rfl
  exact Bool.noConfusion (congrArg Prod.snd hh)

#print axioms one_three
#print axioms toggle_twice
#print axioms record_involutive
#print axioms record_injective
#print axioms record_preserves_source
#print axioms blank_witness_reads
#print axioms no_recovery_of_collision
#print axioms projection_idempotent
#print axioms complementary_annihilation
#print axioms complementary_reconstruction
#print axioms quadratic_partition
#print axioms project_additive
#print axioms selected_partition
#print axioms triangular_bridge
#print axioms hidden_flip_involutive
#print axioms hidden_flip_invisible
#print axioms hidden_flip_distinct
#print axioms readout_collision
end UniversalWitnessClosure
end
