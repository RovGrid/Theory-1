import Mathlib

/- Source: rg_extract/ROVGRID_1_1_Codex_Handoff/candidates/FiberDeletion.lean -/
section
namespace ROVGRID.FiberDeletion

def shadow {A B Z : Type*} (R : A → B → Z → Prop) (a : A) (b : B) : Prop :=
  ∃ z, ¬ R a b z

theorem missing_iff_full_fiber {A B Z : Type*}
    (R : A → B → Z → Prop) (a : A) (b : B) :
    ¬ shadow R a b ↔ ∀ z, R a b z := by
  classical
  constructor
  · intro h z
    by_contra hnot
    exact h ⟨z, hnot⟩
  · rintro h ⟨z,hz⟩
    exact hz (h z)

abbrev Cell := Fin 3 × Fin 3 × Fin 3

def removed (p : Cell) : Prop := p.1 = 1 ∧ p.2.1 = 1
instance (p : Cell) : Decidable (removed p) := by
  unfold removed
  infer_instance

theorem minimum_unique (R : Finset Cell)
    (h : ¬ shadow (fun a b z => (a,b,z) ∈ R) 1 1) (hcard : R.card ≤ 3) :
    R = Finset.univ.filter removed := by
  have sub : Finset.univ.filter removed ⊆ R := by
    intro p hp
    obtain ⟨a,b,z⟩ := p
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨ha,hb⟩ := hp'
    change a = 1 at ha
    change b = 1 at hb
    subst a
    subst b
    exact (missing_iff_full_fiber _ _ _).mp h z
  have hc : (Finset.univ.filter removed).card = 3 := by decide
  exact (Finset.eq_of_subset_of_card_le sub (by omega)).symm

theorem axis_shadows :
    (∀ a b : Fin 3, shadow (fun x y z => removed (x,y,z)) a b ↔ ¬ (a = 1 ∧ b = 1)) ∧
    (∀ b z : Fin 3, ∃ a : Fin 3, ¬ removed (a,b,z)) ∧
    (∀ a z : Fin 3, ∃ b : Fin 3, ¬ removed (a,b,z)) := by
  constructor
  · intro a b
    constructor
    · rintro ⟨z,h⟩
      exact h
    · intro h
      exact ⟨0,h⟩
  · exact ⟨fun _ _ => ⟨0, by simp [removed]⟩, fun _ _ => ⟨0, by simp [removed]⟩⟩

theorem count_at_37 : (27 : ℕ)*37 = 999 ∧ 3*37 = 111 ∧
    24*37 = 888 ∧ 3*(24*37)+37 = 73*37 ∧ 73*37 = 2701 := by decide

#print axioms missing_iff_full_fiber
#print axioms minimum_unique
#print axioms axis_shadows
#print axioms count_at_37
end ROVGRID.FiberDeletion
end
