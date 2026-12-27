import LocalDimension
import VesselCore

/- A structural countermodel, not a new selection equation.
   Every finite Boolean product admits commuting reversible operations,
   a transitive action and normalized total mass, in every dimension. -/
namespace ROVGRID.FoundationObstruction

abbrev State (d : Nat) := Fin d → Bool
def translate {d : Nat} (a x : State d) : State d := fun i => Bool.xor (a i) (x i)
def zero {d : Nat} : State d := fun _ => false
def generator {d : Nat} (j : Fin d) : State d := fun i => decide (i = j)

theorem identity {d : Nat} (x : State d) : translate zero x = x := by
  funext i
  unfold translate zero
  cases x i <;> rfl

theorem reversible {d : Nat} (a x : State d) :
    translate a (translate a x) = x := by
  funext i
  unfold translate
  cases a i <;> cases x i <;> rfl

theorem closedComposition {d : Nat} (a b x : State d) :
    translate a (translate b x) = translate (translate a b) x := by
  funext i
  unfold translate
  cases a i <;> cases b i <;> cases x i <;> rfl

theorem commutes {d : Nat} (a b x : State d) :
    translate a (translate b x) = translate b (translate a x) := by
  funext i
  unfold translate
  cases a i <;> cases b i <;> cases x i <;> rfl

theorem transitive {d : Nat} (x y : State d) :
    ∃ a : State d, translate a x = y := by
  refine ⟨translate x y, ?_⟩
  funext i
  unfold translate
  cases x i <;> cases y i <;> rfl

theorem generatorFixedFree {d : Nat} (j : Fin d) (x : State d) :
    translate (generator j) x ≠ x := by
  intro h
  have hj := congrFun h j
  simp [translate, generator] at hj

theorem independentGenerators {d : Nat} (i j : Fin d) (hij : i ≠ j) :
    generator i ≠ generator j := by
  intro h
  have hj := congrFun h i
  simp [generator, hij] at hj

theorem uniqueOpposite {d : Nat} (x : State d) :
    (∀ i, x i ≠ (fun i => !(x i)) i) ∧
    (∀ y : State d, (∀ i, x i ≠ y i) → y = fun i => !(x i)) := by
  constructor
  · intro i
    cases hx : x i <;> simp [hx]
  · intro y h
    funext i
    have hi := h i
    cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hi ⊢

theorem normalizedUnit (d : Nat) :
    (1 : Rat) / (2^d : Rat) * (2^d : Rat) = 1 := by
  apply Rat.div_mul_cancel
  have h : (0:Rat) < (2^d : Rat) := by
    induction d with
    | zero => decide
    | succ d ih => simpa [Rat.pow_succ] using Rat.mul_pos ih (by decide : (0:Rat)<2)
  exact Rat.ne_of_gt h

theorem imbalanceOutsideThree (d : Nat) (hd : 0 < d) (hn : d ≠ 3) :
    LocalDimension.undirectedRelations d 2 ≠ LocalDimension.undirectedRelations d 1 := by
  intro h
  have hz := LocalDimension.normalizedActualRelations d hd
  rw [h] at hz
  have hp : (0:Int) < (2^d : Int) := Int.pow_pos (by decide)
  have he : (2^d : Int) * LocalDimension.psi (d:Int) = 0 := by omega
  have hh : LocalDimension.psi (d:Int) = 0 := by
    rcases Int.mul_eq_zero.mp he with he | he <;> omega
  have ht := (LocalDimension.positiveBalance (d:Int) (by omega)).mp hh
  omega

theorem fourDimensionalCountermodel :
    (LocalDimension.words 4).length = 16 ∧
    LocalDimension.undirectedRelations 4 1 = 32 ∧
    LocalDimension.undirectedRelations 4 2 = 48 ∧
    LocalDimension.undirectedRelations 4 1 ≠ LocalDimension.undirectedRelations 4 2 := by decide

-- Scalar growth can likewise preserve differences under an invertible
-- generator for arbitrary positive A; the generator need not be three.
def step (A x : Int) : Int := x + A
def undo (A x : Int) : Int := x - A
theorem scalarReversible (A x : Int) : undo A (step A x) = x ∧ step A (undo A x) = x := by
  simp [step,undo]
theorem scalarDifferencePreserved (A x y : Int) : step A x - step A y = x-y := by
  simp [step]; omega
theorem scalarClosureCounterexample : (0:Int)<4 ∧ LocalDimension.psi 4 ≠ 0 := by decide

end ROVGRID.FoundationObstruction
