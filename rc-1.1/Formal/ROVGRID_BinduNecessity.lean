import Mathlib

/- ROVGRID_BinduNecessity | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_BinduNecessity.lean | historical check 50680275161 -/
section
namespace ROVGRID.BinduNecessity

/-- Two independent commuting involutions generate exactly four distinct
states at a distinguished origin. Independence is an explicit hypothesis. -/
theorem four_distinct {α : Type*} (b : α) (T S : α → α)
    (ht : ∀ x, T (T x) = x) (hs : ∀ x, S (S x) = x)
    (hc : ∀ x, T (S x) = S (T x))
    (htb : T b ≠ b) (hsb : S b ≠ b) (hd : T b ≠ S b) :
    T b ≠ b ∧ S b ≠ b ∧ T b ≠ S b ∧
      T (S b) ≠ b ∧ T (S b) ≠ T b ∧ T (S b) ≠ S b := by
  refine ⟨htb, hsb, hd, ?_, ?_, ?_⟩
  · intro h
    apply hd
    calc
      T b = T (T (S b)) := congrArg T h.symm
      _ = S b := ht _
  · intro h
    apply hsb
    calc
      S b = T (T (S b)) := (ht _).symm
      _ = T (T b) := congrArg T h
      _ = b := ht _
  · intro h
    apply htb
    calc
      T b = T (S (S b)) := congrArg T (hs b).symm
      _ = S (T (S b)) := hc _
      _ = S (S b) := congrArg S h
      _ = b := hs _

def orbit4 {α : Type*} (b : α) (T S : α → α) : Set α :=
  {x | x = b ∨ x = T b ∨ x = S b ∨ x = T (S b)}

theorem orbit_closed {α : Type*} (b : α) (T S : α → α)
    (ht : ∀ x, T (T x) = x) (hs : ∀ x, S (S x) = x)
    (hc : ∀ x, T (S x) = S (T x)) :
    ∀ x ∈ orbit4 b T S, T x ∈ orbit4 b T S ∧ S x ∈ orbit4 b T S := by
  intro x hx
  change x = b ∨ x = T b ∨ x = S b ∨ x = T (S b) at hx
  change (T x = b ∨ T x = T b ∨ T x = S b ∨ T x = T (S b)) ∧
    (S x = b ∨ S x = T b ∨ S x = S b ∨ S x = T (S b))
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨Or.inl (ht _), Or.inr (Or.inr (Or.inr (hc _).symm))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl (hs _)⟩
  · refine ⟨Or.inr (Or.inr (Or.inl (ht _))), Or.inr (Or.inl ?_)⟩
    calc
      S (T (S b)) = T (S (S b)) := (hc _).symm
      _ = T b := congrArg T (hs _)

theorem orbit_minimal {α : Type*} (b : α) (T S : α → α) (U : Set α)
    (hb : b ∈ U)
    (ht : ∀ x ∈ U, T x ∈ U) (hs : ∀ x ∈ U, S x ∈ U) :
    orbit4 b T S ⊆ U := by
  intro x hx
  change x = b ∨ x = T b ∨ x = S b ∨ x = T (S b) at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hb
  · exact ht _ hb
  · exact hs _ hb
  · exact ht _ (hs _ hb)

/-- A single nontrivial involution already exists on two states. -/
theorem one_involution_countermodel :
    (∀ x : Bool, Bool.not (Bool.not x) = x) ∧ Bool.not false ≠ false := by
  constructor
  · intro x
    cases x <;> decide
  · decide

#print axioms four_distinct
#print axioms orbit_closed
#print axioms orbit_minimal
#print axioms one_involution_countermodel

end ROVGRID.BinduNecessity
end
