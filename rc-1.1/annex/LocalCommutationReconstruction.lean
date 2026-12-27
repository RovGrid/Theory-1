import Mathlib
import IndependentTransitionCover
import DynamicCuboidClosure

namespace ROVGRID.LocalCommutationReconstruction

variable {I : Type*} {X : I → Type*}
abbrev Address := (i : I) → X i
abbrev State (S : Set (Address (X := X))) := {x // x ∈ S}

/-- Induced reversible coordinate moves; a zero change is allowed. -/
def Step {S : Set (Address (X := X))} (i : I) (p q : State S) : Prop :=
  ∀ j, j ≠ i → q.val j = p.val j

theorem step_symm {S : Set (Address (X := X))} {i : I} {p q : State S}
    (h : Step i p q) : Step i q p := fun j hj => (h j hj).symm

/-- Finite paths in the induced coordinate graph. -/
inductive Reach {S : Set (Address (X := X))} (p : State S) : State S → Prop
  | refl : Reach p p
  | tail {q r : State S} {i : I} : Reach p q → Step i q r → Reach p r

theorem reach_trans {S : Set (Address (X := X))} {p q r : State S}
    (h : Reach p q) (g : Reach q r) : Reach p r := by
  induction g with
  | refl => exact h
  | tail _ hs ih => exact Reach.tail ih hs

theorem reach_symm {S : Set (Address (X := X))} {p q : State S}
    (h : Reach p q) : Reach q p := by
  induction h with
  | refl => exact Reach.refl
  | tail _ hs ih =>
    exact reach_trans (Reach.tail Reach.refl (step_symm hs)) ih

def SquareClosed (S : Set (Address (X := X))) : Prop :=
  ∀ (p q r : State S) (i j : I), i ≠ j →
    Step i p q → Step j p r →
    ∃ s : State S, Step j q s ∧ Step i r s

/-- Transport one selected coordinate along a path. Same-axis moves
    need no new square; distinct-axis moves use only the local premise. -/
theorem transport {S : Set (Address (X := X))} (hs : SquareClosed S)
    {p q : State S} (path : Reach p q) (i : I) :
    ∃ r : State S, Reach p r ∧ r.val i = p.val i ∧ Step i q r := by
  induction path with
  | refl =>
    exact ⟨p, Reach.refl, rfl, fun _ _ => rfl⟩
  | @tail q t j _ hmove ih =>
    obtain ⟨r, hr, hri, hqr⟩ := ih
    by_cases e : j = i
    · subst j
      exact ⟨r, hr, hri, fun a ha => (hqr a ha).trans (hmove a ha).symm⟩
    · obtain ⟨s, hrs, hts⟩ := hs q r t i j (Ne.symm e) hqr hmove
      exact ⟨s, Reach.tail hr hrs, (hrs i (Ne.symm e)).trans hri, hts⟩

def component {S : Set (Address (X := X))} (p : State S) : Set (Address (X := X)) :=
  {x | ∃ q : State S, Reach p q ∧ q.val = x}

def projectedProduct (C : Set (Address (X := X))) : Set (Address (X := X)) :=
  {x | ∀ i, ∃ y ∈ C, y i = x i}

theorem component_product {S : Set (Address (X := X))} [Fintype I]
    (hs : SquareClosed S) (p : State S) :
    component p = projectedProduct (component p) := by
  classical
  ext x
  constructor
  · intro hx i
    exact ⟨x, hx, rfl⟩
  · intro hx
    change (∀ i, ∃ y ∈ component p, y i = x i) at hx
    have build : ∀ t : Finset I, ∃ q : State S, Reach p q ∧
        ∀ i ∈ t, q.val i = x i := by
      intro t
      induction t using Finset.induction_on with
      | empty => exact ⟨p, Reach.refl, by simp⟩
      | @insert i t hit ih =>
        obtain ⟨q, hq, hqt⟩ := ih
        obtain ⟨y, hy, hyi⟩ := hx i
        obtain ⟨r, hr, hry⟩ := hy
        obtain ⟨s, hrs, hsi, hqs⟩ :=
          transport hs (reach_trans (reach_symm hr) hq) i
        refine ⟨s, reach_trans hr hrs, ?_⟩
        intro j hj
        by_cases e : j = i
        · subst j
          exact hsi.trans ((congrFun hry i).trans hyi)
        · exact (hqs j e).trans (hqt j ((Finset.mem_insert.mp hj).resolve_left e))
    obtain ⟨q, hq, hqx⟩ := build Finset.univ
    exact ⟨q, hq, funext (fun i => hqx i (Finset.mem_univ i))⟩

theorem full_product_of_connected {S : Set (Address (X := X))} [Fintype I]
    (p : State S) (hs : SquareClosed S) (hc : ∀ q : State S, Reach p q)
    (hp : ∀ i (v : X i), ∃ y : State S, y.val i = v) :
    S = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    have hx : x ∈ projectedProduct (component p) := by
      intro i
      obtain ⟨y, hy⟩ := hp i (x i)
      exact ⟨y.val, ⟨y, hc y, rfl⟩, hy⟩
    rw [← component_product hs p] at hx
    obtain ⟨q, _, hq⟩ := hx
    rw [← hq]
    exact q.property

/-- The reverse implication for the induced graph: rectangular components
    provide the fourth corner of any local square. -/
theorem square_of_components {S : Set (Address (X := X))}
    (h : ∀ p : State S, component p = projectedProduct (component p)) :
    SquareClosed S := by
  classical
  intro p q r i j hij hpq hpr
  let x : Address (X := X) := fun a => if a = i then q.val a else r.val a
  have hx : x ∈ projectedProduct (component p) := by
    intro a
    by_cases e : a = i
    · exact ⟨q.val, ⟨q, Reach.tail Reach.refl hpq, rfl⟩, by simp [x,e]⟩
    · exact ⟨r.val, ⟨r, Reach.tail Reach.refl hpr, rfl⟩, by simp [x,e]⟩
  rw [← h p] at hx
  obtain ⟨s, _, hxs⟩ := hx
  refine ⟨s, ?_, ?_⟩
  · intro a ha
    rw [congrFun hxs a]
    by_cases e : a = i
    · simp [x,e]
    · simp only [x,e,if_false]
      exact (hpr a ha).trans (hpq a e).symm
  · intro a ha
    rw [congrFun hxs a]
    simp [x,ha]

theorem local_global_iff {S : Set (Address (X := X))} [Fintype I] :
    SquareClosed S ↔ ∀ p : State S, component p = projectedProduct (component p) :=
  ⟨fun hs p => component_product hs p, square_of_components⟩

/-- Existing concrete address and line counts, now reached through a
    local-to-global theorem rather than an assumed global product. -/
def axisSize (i : Fin 3) : Nat := if i = 0 then 8 else if i = 1 then 20 else 26
abbrev VesselAxis (i : Fin 3) := Fin (axisSize i)

theorem vessel_card : Fintype.card ((i : Fin 3) → VesselAxis i) = 4160 := by
  rw [Fintype.card_pi]
  simp [Fin.prod_univ_succ, axisSize]

theorem vessel_reconstruction (S : Set ((i : Fin 3) → VesselAxis i))
    (p : State S) (hs : SquareClosed S) (hc : ∀ q : State S, Reach p q)
    (hp : ∀ i (v : VesselAxis i), ∃ y : State S, y.val i = v) :
    S = Set.univ ∧ Fintype.card ((i : Fin 3) → VesselAxis i) = 4160 ∧
    (20*26+8*26+8*20 : Nat) = 888 := by
  exact ⟨full_product_of_connected p hs hc hp, vessel_card,
    ROVGRID.IndependentTransitionCover.concrete_invariants.2.1⟩

#print axioms step_symm
#print axioms reach_trans
#print axioms reach_symm
#print axioms transport
#print axioms component_product
#print axioms full_product_of_connected
#print axioms square_of_components
#print axioms local_global_iff
#print axioms vessel_card
#print axioms vessel_reconstruction
end ROVGRID.LocalCommutationReconstruction
