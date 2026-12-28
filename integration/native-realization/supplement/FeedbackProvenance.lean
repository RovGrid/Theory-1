import Std
namespace ROVGRID.FeedbackProvenance

-- A source label and its multiplicity are different observations.
def singleSource : List Nat := [0,0]
def twoSources : List Nat := [0,1]
def hasIndependentSources (xs : List Nat) : Bool :=
  xs.any (fun x => xs.any (fun y => x != y))

theorem multiplicity_loses_provenance :
    singleSource.length = twoSources.length ∧
    hasIndependentSources singleSource ≠ hasIndependentSources twoSources := by decide

theorem source_detector_not_from_count :
    ¬ ∃ f : Nat → Bool, ∀ xs : List Nat, f xs.length = hasIndependentSources xs := by
  rintro ⟨f,h⟩
  have h1 := h singleSource
  have h2 := h twoSources
  change f 2 = false at h1
  change f 2 = true at h2
  rw [h1] at h2
  contradiction

-- A fixed union-preserving rule cannot realize cooperative birth.
theorem cooperative_birth_not_additive :
    ¬ ∃ f : Bool → Bool → Bool,
      f true false = false ∧ f false true = false ∧ f true true = true ∧
      (∀ a b c d, f (a || c) (b || d) = (f a b || f c d)) := by
  rintro ⟨f,h1,h2,h3,hadd⟩
  have hh := hadd true false false true
  simp [h1,h2,h3] at hh

-- Reachability of a label by a walk is the actual retained source state.
def reach {V : Type} (edge : V → V → Prop) (origin : V) : Nat → V → Prop
  | 0, v => v = origin
  | n+1, v => ∃ u, reach edge origin n u ∧ (u = v ∨ edge u v)

def propagate {L V : Type} (edge : V → V → Prop) (initial : L → V → Prop) :
    Nat → L → V → Prop
  | 0, l, v => initial l v
  | n+1, l, v => ∃ u, propagate edge initial n l u ∧ (u = v ∨ edge u v)

theorem source_provenance_exact {L V : Type} (edge : V → V → Prop)
    (origin : L → V) (n : Nat) (l : L) (v : V) :
    propagate edge (fun i x => x = origin i) n l v ↔ reach edge (origin l) n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    constructor
    · rintro ⟨u,h,he⟩
      exact ⟨u,(ih u).mp h,he⟩
    · rintro ⟨u,h,he⟩
      exact ⟨u,(ih u).mpr h,he⟩

#print axioms multiplicity_loses_provenance
#print axioms source_detector_not_from_count
#print axioms cooperative_birth_not_additive
#print axioms source_provenance_exact
end ROVGRID.FeedbackProvenance
