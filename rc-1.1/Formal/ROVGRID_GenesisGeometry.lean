import ROVGRID_GeometryExtension
import ROVGRID_MinimalKernel

/- ROVGRID_GenesisGeometry | Lab | a3be82be248b937b1d915fc4948cf07b28b7a508 | ROVGRID_GenesisGeometry.lean | historical check 50660816358 -/
section
namespace ROVGRID.GenesisGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- Three orthogonal axes, two signs, r positive stations per ray.
-- The shared origin is a separate state. Each nonzero point retains its axis.
abbrev AxisCross (r : ℕ) := Option (Fin 3 × Bool × Fin r)

def coordinates {r : ℕ} (p : AxisCross r) (i : Fin 3) :
    Option (Bool × Fin r) :=
  match p with
  | none => none
  | some a => if i = a.1 then some a.2 else none

theorem coordinates_injective (r : ℕ) :
    Function.Injective (@coordinates r) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      have hh := congrFun h y.1
      simp [coordinates] at hh
  | some x =>
    cases y with
    | none =>
      have hh := congrFun h x.1
      simp [coordinates] at hh
    | some y =>
      by_cases ha : x.1 = y.1
      · have hh := congrFun h x.1
        have hb : x.2 = y.2 := by simpa [coordinates, ha] using hh
        exact congrArg some (Prod.ext ha hb)
      · have hh := congrFun h x.1
        simp [coordinates, ha] at hh

theorem cross_card (r : ℕ) :
    Fintype.card (AxisCross r) = 1 + 6*r := by
  simp [AxisCross, Fintype.card_option, Fintype.card_prod]
  omega

theorem cross_levels :
    Fintype.card (AxisCross 3) = 19 ∧
    Fintype.card (AxisCross 6) = 37 ∧
    Fintype.card (AxisCross 12) = 73 := by
  norm_num [cross_card]

theorem cross_growth (r : ℕ) :
    Fintype.card (AxisCross (2*r)) + 1 =
      2 * Fintype.card (AxisCross r) := by
  simp only [cross_card]
  omega

-- A different geometric object: the 3-by-3-by-3 corner shell
-- after deleting a 2-by-2-by-2 corner. Not identified with the cross by shape.
abbrev CubePoint := Fin 3 × Fin 3 × Fin 3
def cornerShell : Finset CubePoint :=
  Finset.univ.filter (fun p => p.1.val = 2 ∨ p.2.1.val = 2 ∨ p.2.2.val = 2)

theorem corner_shell_card : cornerShell.card = 19 := by decide

-- Cartesian decomposition of the 72 noncentral ray labels.
abbrev Blocks := Fin 3 × Fin 4 × Fin 6
def blockTranspose (x : Blocks) : Fin 4 × Fin 3 × Fin 6 :=
  (x.2.1, x.1, x.2.2)

theorem transpose_injective : Function.Injective blockTranspose := by
  intro x y h
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨d,e,f⟩
  have hb := congrArg Prod.fst h
  have ha := congrArg (fun p : Fin 4 × Fin 3 × Fin 6 => p.2.1) h
  have hc := congrArg (fun p : Fin 4 × Fin 3 × Fin 6 => p.2.2) h
  change b = e at hb
  change a = d at ha
  change c = f at hc
  subst d
  subst e
  subst f
  rfl

theorem block_card : Fintype.card Blocks = 72 := by
  norm_num [Blocks, Fintype.card_prod]

-- Direct reuse of the existing grid remainder theorem.
theorem existing_grid_bridge :
    Fintype.card ROVGRID.GeometryExtension.SquareGrid -
      ROVGRID.GeometryExtension.representatives.card = 888 :=
  ROVGRID.GeometryExtension.grid_remainder

theorem kernel_bridge :
    ROVGRID.MinimalKernel.volume (ROVGRID.MinimalKernel.binary : ℚ) = 1024 ∧
    ROVGRID.MinimalKernel.halfShell (ROVGRID.MinimalKernel.binary : ℚ) = 136 ∧
    ROVGRID.MinimalKernel.shell
      ((ROVGRID.MinimalKernel.arity : ℚ) * (ROVGRID.MinimalKernel.binary : ℚ)) = 888 :=
  ROVGRID.MinimalKernel.kernel_values

theorem genesis_geometry :
    Fintype.card (AxisCross 6) * Fintype.card (AxisCross 12) = 2701 ∧
    37 + 3 * 888 = (2701 : ℕ) ∧
    37 + 4 * 666 = (2701 : ℕ) ∧
    37 + 6 * 444 = (2701 : ℕ) ∧
    37 * Fintype.card Blocks + 37 = 2701 := by
  norm_num [cross_card, block_card]

#print axioms coordinates_injective
#print axioms corner_shell_card
#print axioms cross_growth
#print axioms transpose_injective
#print axioms existing_grid_bridge
#print axioms kernel_bridge
#print axioms genesis_geometry
end ROVGRID.GenesisGeometry
end
