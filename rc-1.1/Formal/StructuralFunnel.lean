import Mathlib

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/StructuralFunnel.lean -/
section
/-!
A target-free structural module. No numerical literals are used.
The assumptions are explicit: a state type, a transformation, and
optionally finiteness or nontriviality. No shell, dimension, group
order, closure coefficient, or target cardinality is stipulated.
-/

namespace RovGrid.Funnel
open scoped BigOperators

universe u v

section Dynamics

variable {X : Type u} {Y : Type v}

/-- Extend a dynamical system by an arbitrary inert coordinate. -/
def lift (f : X → X) (Y : Type v) : X × Y → X × Y :=
  fun z => (f z.fst, z.snd)

@[simp] theorem lift_apply (f : X → X) (x : X) (y : Y) :
    lift f Y (x, y) = (f x, y) := rfl

/-- An extension preserves every iterate, not just a selected period. -/
theorem lift_iterate (f : X → X) (n : ℕ) (x : X) (y : Y) :
    (lift f Y)^[n] (x, y) = (f^[n] x, y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, lift_apply]

/-- The full return-time predicate is preserved pointwise. -/
theorem lift_return_iff (f : X → X) (n : ℕ) (x : X) (y : Y) :
    (lift f Y)^[n] (x, y) = (x, y) ↔ f^[n] x = x := by
  rw [lift_iterate]
  constructor
  · intro h
    exact congrArg Prod.fst h
  · intro h
    rw [h]

/-- A global return law is equivalent on any nonempty extension. -/
theorem lift_global_return_iff [Nonempty Y] (f : X → X) (n : ℕ) :
    (∀ z, (lift f Y)^[n] z = z) ↔ (∀ x, f^[n] x = x) := by
  constructor
  · intro h x
    obtain ⟨y⟩ := ‹Nonempty Y›
    exact (lift_return_iff f n x y).mp (h (x, y))
  · intro h z
    rcases z with ⟨x, y⟩
    exact (lift_return_iff f n x y).mpr (h x)

/-- No fixed point is introduced or removed by an inert extension. -/
theorem lift_no_fixed_iff [Nonempty Y] (f : X → X) :
    (∀ z, lift f Y z ≠ z) ↔ (∀ x, f x ≠ x) := by
  constructor
  · intro h x hx
    obtain ⟨y⟩ := ‹Nonempty Y›
    apply h (x, y)
    simp [hx]
  · intro h z hz
    rcases z with ⟨x, y⟩
    exact h x (congrArg Prod.fst hz)

/-- Invertibility is preserved by inert extension. -/
theorem lift_bijective (f : X → X) (hf : Function.Bijective f) :
    Function.Bijective (lift f Y) := by
  rcases hf with ⟨hi, hs⟩
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    have hx : x = x' := hi (congrArg Prod.fst h)
    have hy : y = y' := congrArg Prod.snd h
    subst x'
    subst y'
    rfl
  · rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := hs x
    exact ⟨(a, y), by simp [ha]⟩

/-- Forward reachability, with no assumed period. -/
def Reach (f : X → X) (x x' : X) : Prop :=
  ∃ n : ℕ, f^[n] x = x'

theorem lift_reach_iff (f : X → X) (x x' : X) (y y' : Y) :
    Reach (lift f Y) (x, y) (x', y') ↔ Reach f x x' ∧ y = y' := by
  constructor
  · rintro ⟨n, hn⟩
    rw [lift_iterate] at hn
    exact ⟨⟨n, congrArg Prod.fst hn⟩, congrArg Prod.snd hn⟩
  · rintro ⟨⟨n, hn⟩, hy⟩
    exact ⟨n, by rw [lift_iterate, hn, hy]⟩

/-- Reachability is the extra structural test that rejects inert factors. -/
def TransitiveReach (f : X → X) : Prop :=
  ∀ x x', Reach f x x'

theorem lift_not_transitive [Nonempty X] [Nontrivial Y] (f : X → X) :
    ¬ TransitiveReach (lift f Y) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, y', hne⟩ := exists_pair_ne Y
  exact hne ((lift_reach_iff f x x y y').mp (h (x, y) (x, y'))).right

end Dynamics

section Cardinality

variable {X : Type u} {Y : Type v}

/-- An injective nonsurjective diagonal shows strict growth without
choosing any numerical cardinality. -/
theorem square_card_strict [Fintype X] [Nontrivial X] :
    Fintype.card X < Fintype.card (X × X) := by
  apply Fintype.card_lt_of_injective_not_surjective (fun x : X => (x, x))
  · intro a b h
    exact congrArg Prod.fst h
  · intro hs
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    obtain ⟨x, hx⟩ := hs (a, b)
    exact hab ((congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx))

/-- Conservation is a canonical decomposition into fibers of an
arbitrary observation map. No desired sum is assumed. -/
def fiberDecomposition (label : X → Y) :
    X ≃ (Σ y : Y, {x : X // label x = y}) where
  toFun x := ⟨label x, ⟨x, rfl⟩⟩
  invFun z := z.snd.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨y, ⟨x, h⟩⟩
    cases h
    rfl

/-- A symbolic conservation identity, valid for every finite partition. -/
theorem fiber_conservation (label : X → Y)
    [Fintype X] [Fintype Y]
    [∀ y : Y, Fintype {x : X // label x = y}] :
    Fintype.card X = ∑ y : Y, Fintype.card {x : X // label x = y} := by
  calc
    Fintype.card X = Fintype.card (Σ y : Y, {x : X // label x = y}) :=
      Fintype.card_congr (fiberDecomposition label)
    _ = _ := Fintype.card_sigma

end Cardinality

section ModelAudit

/-- A candidate law is a predicate on state spaces and dynamics. -/
def ModelLaw := ∀ X : Type u, (X → X) → Prop

/-- Does the law allow a completely inert independent coordinate? -/
def InertStable (P : ModelLaw.{u}) : Prop :=
  ∀ (X : Type u) (f : X → X), P X f → P (X × X) (lift f X)

/-- General obstruction: a law stable under inert extension cannot
force a unique finite state count if it has a nontrivial finite model. -/
theorem no_unique_cardinality
    (P : ModelLaw.{u}) (hP : InertStable P)
    {X : Type u} [Fintype X] [Nontrivial X]
    (f : X → X) (hf : P X f) :
    ¬ (∀ (Y : Type u) [Fintype Y] (g : Y → Y),
      P Y g → Fintype.card Y = Fintype.card X) := by
  intro h
  have he := h (X × X) (lift f X) (hP X f hf)
  exact (ne_of_lt (square_card_strict (X := X))) he.symm

end ModelAudit

section RegularAction

variable {G : Type u} [Group G]

/-- Even a transitive free action has no predetermined group size:
these identities hold for every group. -/
theorem regular_action_free (g h x : G) :
    g * x = h * x ↔ g = h := by
  constructor
  · exact mul_right_cancel
  · intro e
    rw [e]

theorem regular_action_transitive (x y : G) :
    ∃ g : G, g * x = y := by
  refine ⟨y * x⁻¹, ?_⟩
  simp [mul_assoc]

end RegularAction

#print axioms lift_return_iff
#print axioms fiber_conservation
#print axioms no_unique_cardinality

end RovGrid.Funnel
end
