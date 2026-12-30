import BinduCandidateRoot

-- Regression of the actual existing selection law, not a new premise or
-- an assumption that the trivial Unit observation forces 3.
open ROVGRID.BinduPossibilityView
example : Selected (fun x : Int => 0 < x ∧ ROVGRID.SourceFirst.psi x = 0) :=
  ⟨ROVGRID.SourceFirst.threeI, ⟨by decide, by decide⟩,
    fun x h => (ROVGRID.SourceFirst.source_selection x h.1).mp h.2⟩

example (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    ratioEq (wholeRatio m hm) (wholeRatio n hn) :=
  normalization_invariant m n hm hn

example : ¬ Function.Injective (@unseparated Bool) := bool_source_not_injective
