import ROVGRID_GenesisIntegral
namespace ROVGRID.GenesisIntegral
open ROVGRID.GenesisContainer
open ROVGRID.GenesisGeometry
open ROVGRID.GenesisDNA
def genesisWords : List (List ℕ) :=
  [[2,200,1,300,10,400], [2,200,1], [1,30,5,10,40], [1,400],
   [5,300,40,10,40], [6,1,400], [5,1,200,90]]
def genesisValue : ℕ := (genesisWords.map (fun w => w.sum)).sum

theorem word_values : genesisWords.map (fun w => w.sum) =
    [913,203,86,401,395,407,296] := by decide

theorem star_genesis :
    star 3 = 37 ∧ star 4 = 73 ∧ genesisValue = 2701 ∧
    star 3 * star 4 = genesisValue := by decide

-- The input letter values are explicit data; no physical causal claim.
theorem integral_closure (q : ℚ) (hq : 2 ≤ q) (h : R q = G q) :
    q = 4 ∧
    Fintype.card (AxisCross 3) = 19 ∧
    Fintype.card (AxisCross 6) = 37 ∧
    Fintype.card (AxisCross 12) = 73 ∧
    Fintype.card Word5 - ROVGRID.GeometryExtension.representatives.card = 888 ∧
    Fintype.card (AxisCross 6) * Fintype.card (AxisCross 12) = genesisValue ∧
    (∀ x y : Word4, canonical x = canonical y ↔ x = y ∨ x = rcWord y) ∧
    Function.Injective undirectedMap ∧ Function.Injective directedMap ∧
    Function.Injective doubleMap ∧
    (∀ x : AxisCross 6, directedMap (flipCross x) = (directedMap x).map reverseLabel) ∧
    (∀ b : Bool, ∀ x : AxisCross 6,
      doubleMap (extend b x) = (directedMap x).map (fun l => (b, l))) := by
  have hq4 := (unique_closure q hq).mp h
  have hg : Fintype.card (AxisCross 6) * Fintype.card (AxisCross 12) = genesisValue :=
    genesis_geometry.1.trans star_genesis.2.2.1.symm
  exact ⟨hq4, cross_levels.1, cross_levels.2.1, cross_levels.2.2,
    dna_residual, hg, canonical_complete, unordered_injective, directed_injective,
    doubled_injective, reversal_commutes, extension_commutes⟩


#print axioms word_values
#print axioms star_genesis
#print axioms integral_closure
end ROVGRID.GenesisIntegral
