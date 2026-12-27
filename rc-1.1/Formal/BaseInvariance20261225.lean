import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Card

/- Source: rg_work/BaseInvariance.lean -/
section
/- ROVGRID — Universal Representation Invariance, proposed by Amit Mike Rov
   25 December 2026. Digit-sensitive operators are deliberately excluded. -/
namespace ROVGRID.BaseInvariance

def enc (B n : ℕ) : List ℕ := Nat.digits B n
def val (B : ℕ) (s : List ℕ) : ℕ := Nat.ofDigits B s
def transfer (B C : ℕ) (s : List ℕ) : List ℕ := enc C (val B s)

theorem decode_encode (B n : ℕ) : val B (enc B n)=n :=
  Nat.ofDigits_digits B n

theorem universal_invariance (B C : ℕ) :
    val C ∘ transfer B C = val B := by
  funext s
  exact decode_encode C (val B s)

theorem transfer_composes (B C D : ℕ) (s : List ℕ) :
    transfer C D (transfer B C s)=transfer B D s := by
  unfold transfer
  rw [decode_encode]

theorem preserves_predicate (P : ℕ → Prop) (B C : ℕ) (s : List ℕ) :
    P (val C (transfer B C s)) ↔ P (val B s) := by
  change P (val C (enc C (val B s))) ↔ _
  rw [decode_encode]

theorem preserves_relation (R : ℕ → ℕ → Prop) (B C : ℕ) (s t : List ℕ) :
    R (val C (transfer B C s)) (val C (transfer B C t)) ↔ R (val B s) (val B t) := by
  unfold transfer
  rw [decode_encode,decode_encode]

theorem preserves_addition (B C : ℕ) (s t : List ℕ) :
    val C (enc C (val B s+val B t)) =
    val C (transfer B C s)+val C (transfer B C t) := by
  unfold transfer
  simp only [decode_encode]

theorem preserves_multiplication (B C : ℕ) (s t : List ℕ) :
    val C (enc C (val B s*val B t)) =
    val C (transfer B C s)*val C (transfer B C t) := by
  unfold transfer
  simp only [decode_encode]

theorem preserves_list (B C : ℕ) (ss : List (List ℕ)) :
    (ss.map (transfer B C)).map (val C)=ss.map (val B) := by
  rw [List.map_map,universal_invariance]

theorem enc_injective (B : ℕ) : Function.Injective (enc B) := by
  intro n m h
  have h' := congrArg (val B) h
  simpa only [decode_encode] using h'

theorem preserves_count (B : ℕ) (S : Finset ℕ) :
    (S.image (enc B)).card=S.card :=
  Finset.card_image_of_injective S (enc_injective B)

theorem canonical_round_trip (B C n : ℕ) :
    transfer C B (transfer B C (enc B n))=enc B n := by
  unfold transfer
  simp only [decode_encode]

-- Every natural number n has a base-independent interpretation; the
-- quantified statement covers every B,C≥2, not merely a finite scan.
theorem universal_for_valid_bases (B C : ℕ) (_hB : 2≤B) (_hC : 2≤C)
    (P : List ℕ → Prop) (xs : List (List ℕ)) :
    P ((xs.map (transfer B C)).map (val C)) ↔ P (xs.map (val B)) := by
  rw [preserves_list]

#print axioms universal_invariance
#print axioms preserves_relation
#print axioms preserves_count
#print axioms universal_for_valid_bases
end ROVGRID.BaseInvariance
end
