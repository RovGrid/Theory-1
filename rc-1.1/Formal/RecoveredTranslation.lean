import Lean

namespace ROVGRID.TranslationAudit

/-- A bitwise XOR translation preserving the triangular order on the
    bounded square must have both masks zero. Only the forward condition
    is needed, so this is stronger than set equality. -/
theorem triangle_xor_rigidity (N a b : Nat)
    (ha : a < N) (hb : b < N)
    (h : ∀ x y : Nat, x < N → y < N → x ≤ y → (x ^^^ a) ≤ (y ^^^ b)) :
    a = 0 ∧ b = 0 := by
  have e : b ^^^ a = 0 := by
    have h' := h b b hb hb (Nat.le_refl b)
    simpa using h'
  have hba : b = a := by
    have e' := congrArg (fun x : Nat => x ^^^ a) e
    simpa [Nat.xor_assoc] using e'
  subst b
  have h0 := h 0 a (Nat.zero_lt_of_lt ha) ha (Nat.zero_le a)
  have h1 : a = 0 := by simpa using h0
  exact ⟨h1, h1⟩

#print axioms triangle_xor_rigidity
end ROVGRID.TranslationAudit
