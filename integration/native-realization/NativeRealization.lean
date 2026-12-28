import Std

/-! ROVGRID: information, form, realization. The source-to-form map is
not assumed injective. Time-indexed types allow changing infrastructure.
No new dimension selection or physical assertion. -/
namespace ROVGRID.NativeRealization

def unit : Nat := Nat.succ Nat.zero

def trajectory {X : Nat → Type} (step : (t : Nat) → X t → X (t+1))
    (initial : X 0) : (t : Nat) → X t
  | 0 => initial
  | t+1 => step t (trajectory step initial t)

theorem realization_all_time {X Y : Nat → Type}
    (A : (t : Nat) → X t → X (t+1))
    (B : (t : Nat) → Y t → Y (t+1))
    (form : (t : Nat) → X t → Y t)
    (commutes : ∀ t x, form (t+1) (A t x) = B t (form t x))
    (x : X 0) (t : Nat) :
    form t (trajectory A x t) = trajectory B (form 0 x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [trajectory]
    rw [commutes, ih]

theorem reconstruction_all_time {X Y : Nat → Type}
    (A : (t : Nat) → X t → X (t+1))
    (B : (t : Nat) → Y t → Y (t+1))
    (form : (t : Nat) → X t → Y t)
    (recover : (t : Nat) → Y t → X t)
    (left : ∀ t x, recover t (form t x) = x)
    (commutes : ∀ t x, form (t+1) (A t x) = B t (form t x))
    (x : X 0) (t : Nat) :
    recover t (trajectory B (form 0 x) t) = trajectory A x t := by
  rw [← realization_all_time A B form commutes x t, left]

theorem necessary_fiber_compatibility {X Y Z W : Type}
    (A : X → Z) (f : X → Y) (g : Z → W) (B : Y → W)
    (commutes : ∀ x, g (A x) = B (f x)) (x z : X)
    (h : f x = f z) : g (A x) = g (A z) := by
  calc
    g (A x) = B (f x) := commutes x
    _ = B (f z) := congrArg B h
    _ = g (A z) := (commutes z).symm

-- Relative advancement uses a representative with third coordinate zero.
abbrev Relative := Int × Int
abbrev Transfer := Int × Int × Int
def toForm (p : Relative) : Transfer := (p.1-p.2, p.2, -p.1)
def toInformation (p : Transfer) : Relative := (p.1+p.2.1,p.2.1)
def zeroSum (p : Transfer) : Prop := p.1+p.2.1+p.2.2=0
theorem form_zero_sum (p : Relative) : zeroSum (toForm p) := by
  simp [zeroSum,toForm] <;> omega
theorem recover_information (p : Relative) : toInformation (toForm p)=p := by
  rcases p with ⟨u,v⟩
  simp [toInformation,toForm] <;> omega
theorem recover_form (p : Transfer) (hp : zeroSum p) : toForm (toInformation p)=p := by
  rcases p with ⟨x,y,z⟩
  simp [zeroSum] at hp
  simp [toInformation,toForm] <;> omega
def addRelative (p q : Relative) : Relative := (p.1+q.1,p.2+q.2)
def addTransfer (p q : Transfer) : Transfer :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)
theorem preserves_step (p q : Relative) :
    toForm (addRelative p q)=addTransfer (toForm p) (toForm q) := by
  simp [toForm,addRelative,addTransfer] <;> omega
def relativeMoves : List Relative :=
  [(1,0),(0,1),(-1,-1),(-1,0),(0,-1),(1,1)]
def transferMoves : List Transfer :=
  [(1,0,-1),(-1,1,0),(0,-1,1),(-1,0,1),(1,-1,0),(0,1,-1)]
theorem move_dictionary : relativeMoves.map toForm = transferMoves := by decide
def advance (p : Relative) (steps : List Relative) : Relative :=
  steps.foldl addRelative p
def transfer (p : Transfer) (steps : List Transfer) : Transfer :=
  steps.foldl addTransfer p
theorem path_dictionary (p : Relative) (steps : List Relative) :
    toForm (advance p steps)=transfer (toForm p) (steps.map toForm) := by
  induction steps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [advance,transfer,List.foldl_cons,List.map_cons]
    rw [← preserves_step]
    exact ih (addRelative p q)

-- Reconstruct the overlap at every nonnegative integer radius.
def hex (a : Int) (p : Relative) : Prop :=
  -a ≤ p.1 ∧ p.1 ≤ a ∧ -a ≤ p.2 ∧ p.2 ≤ a ∧
  -a ≤ p.1+p.2 ∧ p.1+p.2 ≤ a
def overlap (a : Int) (p : Relative) : Prop :=
  hex a p ∧ hex a (p.1-a,p.2)
def address (p : Relative) : Relative := (p.1,p.1+p.2)
def fromAddress (p : Relative) : Relative := (p.1,p.2-p.1)
def squareAddress (a : Int) (p : Relative) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ a ∧ 0 ≤ p.2 ∧ p.2 ≤ a
theorem overlap_address_iff (a : Int) (p : Relative) :
    overlap a p ↔ squareAddress a (address p) := by
  rcases p with ⟨x,y⟩
  simp [overlap,hex,squareAddress,address] <;> omega
theorem overlap_inverse (p : Relative) : fromAddress (address p)=p := by
  rcases p with ⟨x,y⟩
  simp [fromAddress,address] <;> omega
theorem address_inverse (p : Relative) : address (fromAddress p)=p := by
  rcases p with ⟨x,y⟩
  simp [fromAddress,address] <;> omega
theorem address_realization (a : Int) (p : Relative) (h : squareAddress a p) :
    overlap a (fromAddress p) := by
  rw [overlap_address_iff,address_inverse]
  exact h

-- The product must retain distinguishing observations.
def occupied (n : Nat) : Bool := decide (0<n)
def threshold (q n : Nat) : Bool := decide (q≤n)
theorem support_loses_threshold (q : Nat) (hq : 2≤q) :
    ¬ ∃ f : Bool → Bool, ∀ n, f (occupied n)=threshold q n := by
  rintro ⟨f,h⟩
  have h1 := h 1
  have hq' := h q
  have hpos : 0<q := by omega
  have hnot : ¬ q≤1 := by omega
  simp [occupied,threshold,hpos,hnot] at h1 hq'
  simp_all

#print axioms realization_all_time
#print axioms reconstruction_all_time
#print axioms necessary_fiber_compatibility
#print axioms recover_information
#print axioms recover_form
#print axioms preserves_step
#print axioms move_dictionary
#print axioms path_dictionary
#print axioms overlap_address_iff
#print axioms overlap_inverse
#print axioms address_inverse
#print axioms address_realization
#print axioms support_loses_threshold
end ROVGRID.NativeRealization
