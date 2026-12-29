import Std
namespace ROVGRID.OrbitControls
-- Increasing subsets of the integer interval; each pair of opposite multisets
-- is represented by the lexicographically smaller sorted list.
def subsets : List Int → List (List Int)
  | [] => [[]]
  | x::xs => let s := subsets xs; s ++ s.map (fun t => x::t)
def interval (r : Nat) : List Int := (List.range (2*r+1)).map (fun (i : Nat) => (i:Int)-(r:Int))
def opposite (xs : List Int) := xs.reverse.map Int.neg
def reps (d r : Nat) := (subsets (interval r)).filter (fun xs =>
    xs.length == d && xs.sum == 0 && compare xs (opposite xs) == .lt)

theorem d3 : (reps 3 2).length=0 ∧ (reps 3 3).length=1 ∧ (reps 3 4).length=2 := by decide +kernel
theorem d4 : (reps 4 2).length=0 ∧ reps 4 3=[[-3,0,1,2]] ∧ (reps 4 4).length=3 := by decide +kernel
theorem d5 : (reps 5 3).length=0 ∧ (reps 5 4).length=3 := by decide +kernel
theorem d6 : (reps 6 3).length=0 ∧ (reps 6 4).length=2 := by decide +kernel
end ROVGRID.OrbitControls
