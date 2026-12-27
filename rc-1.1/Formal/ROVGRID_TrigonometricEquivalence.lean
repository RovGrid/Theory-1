import Mathlib

/- ROVGRID_TrigonometricEquivalence | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_TrigonometricEquivalence.lean | historical check 49104890823 -/
section
namespace ROVGRID.TrigonometricEquivalence
open scoped BigOperators
open MeasureTheory intervalIntegral
set_option warningAsError true

abbrev Bits (r : ℕ) := Fin r → ZMod 2

def tail {r : ℕ} (x y : Bits r) (p : Fin r) : ZMod 2 :=
  ∑ i ∈ Finset.univ.erase p, x i * y i

def dot {r : ℕ} (x y : Bits r) : ZMod 2 := ∑ i, x i * y i

def pivot {r : ℕ} (x y : Bits r) (p : Fin r) : Bits r :=
  fun i => if i = p then y i + tail x y p else y i

theorem pivot_at {r : ℕ} (x y : Bits r) (p : Fin r) :
    pivot x y p p = y p + tail x y p := by
  simp [pivot]

theorem pivot_away {r : ℕ} (x y : Bits r) (p i : Fin r) (h : i ≠ p) :
    pivot x y p i = y i := by
  simp [pivot, h]

theorem tail_pivot {r : ℕ} (x y : Bits r) (p : Fin r) :
    tail x (pivot x y p) p = tail x y p := by
  unfold tail
  apply Finset.sum_congr rfl
  intro i hi
  rw [pivot_away x y p i (Finset.mem_erase.mp hi).1]

theorem twice_zero (a : ZMod 2) : a + a = 0 := by
  calc
    a + a = (2 : ZMod 2) * a := by ring
    _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem pivot_involutive {r : ℕ} (x : Bits r) (p : Fin r) :
    Function.Involutive (fun y : Bits r => pivot x y p) := by
  intro y
  funext i
  change pivot x (pivot x y p) p i = y i
  by_cases h : i = p
  · subst i
    rw [pivot_at, tail_pivot, pivot_at, add_assoc, twice_zero, add_zero]
  · rw [pivot_away _ _ _ _ h, pivot_away _ _ _ _ h]

theorem pivot_is_dot {r : ℕ} (x y : Bits r) (p : Fin r) (hp : x p = 1) :
    pivot x y p p = dot x y := by
  rw [pivot_at]
  unfold dot tail
  have h := Finset.sum_erase_add Finset.univ (fun i : Fin r => x i * y i)
    (Finset.mem_univ p)
  rw [hp, one_mul] at h
  exact (add_comm _ _).trans h

def encode {r : ℕ} (choose : Bits r → Option (Fin r)) (x y : Bits r) : Bits r :=
  match choose x with
  | none => y
  | some p => pivot x y p

theorem encode_involutive {r : ℕ} (choose : Bits r → Option (Fin r)) (x : Bits r) :
    Function.Involutive (encode choose x) := by
  intro y
  cases h : choose x with
  | none => simp [encode, h]
  | some p => simpa only [encode, h] using pivot_involutive x p y

theorem vec_twice_zero {r : ℕ} (x : Bits r) : x+x=0 := by
  funext i
  exact twice_zero (x i)

def pairEquiv {r : ℕ} (choose : Bits r → Option (Fin r)) :
    (Bits r × Bits r) ≃ (Bits r × Bits r) where
  toFun xy := (encode choose xy.1 xy.2, encode choose xy.1 xy.2 + xy.1)
  invFun zw := (zw.2 + zw.1, encode choose (zw.2 + zw.1) zw.1)
  left_inv := by
    rintro ⟨x,y⟩
    change ((encode choose x y + x) + encode choose x y,
      encode choose ((encode choose x y + x) + encode choose x y) (encode choose x y)) = (x,y)
    have h : (encode choose x y + x) + encode choose x y = x := by
      rw [add_right_comm, vec_twice_zero, zero_add]
    rw [h, encode_involutive choose x y]
  right_inv := by
    rintro ⟨z,w⟩
    change (encode choose (w+z) (encode choose (w+z) z),
      encode choose (w+z) (encode choose (w+z) z) + (w+z)) = (z,w)
    have h : z + (w+z) = w := by
      rw [← add_assoc, add_right_comm z w z, vec_twice_zero, zero_add]
    rw [encode_involutive choose (w+z) z, h]

-- Bit ordering: equality or a most significant differing bit with 0 on the left.
def ordered {r : ℕ} (z w : Bits r) : Prop :=
  z = w ∨ ∃ p : Fin r, z p = 0 ∧ w p = 1 ∧ ∀ i, p < i → z i = w i

theorem highest_pivot_order {r : ℕ} (x y : Bits r) (p : Fin r)
    (hp : x p = 1) (hh : ∀ i, p < i → x i = 0) :
    ordered (pivot x y p) (pivot x y p + x) ↔ dot x y = 0 := by
  let z := pivot x y p
  have hz : z p = dot x y := pivot_is_dot x y p hp
  have htop : ∀ i, p < i → z i = (z+x) i := by
    intro i hi
    change z i = z i + x i
    rw [hh i hi, add_zero]
  have hwp : (z+x) p = z p + 1 := by
    change z p + x p = z p + 1
    rw [hp]
  change ordered z (z+x) ↔ dot x y = 0
  constructor
  · intro h
    rcases h with he | ⟨j,hj0,hj1,hj⟩
    · have he' := congrFun he p
      rw [hwp] at he'
      have hn : ∀ a : ZMod 2, a ≠ a+1 := by decide
      exact (hn (z p) he').elim
    · have hjp : j = p := by
        rcases lt_trichotomy j p with hlt | he | hgt
        · have he' := hj p hlt
          rw [hwp] at he'
          have hn : ∀ a : ZMod 2, a ≠ a+1 := by decide
          exact (hn (z p) he').elim
        · exact he
        · have he' := htop j hgt
          rw [hj0,hj1] at he'
          exact (zero_ne_one he').elim
      subst j
      exact hz.symm.trans hj0
  · intro h
    have hp0 : z p = 0 := hz.trans h
    right
    refine ⟨p,hp0,?_,htop⟩
    rw [hwp,hp0,zero_add]

theorem zero_case {r : ℕ} (y : Bits r) :
    ordered y y ∧ dot (0 : Bits r) y = 0 := by
  exact ⟨Or.inl rfl, by simp [dot]⟩

noncomputable def T (m : ℝ) := (m^2+m)/2
noncomputable def R (m : ℝ) := (7*m^2-m)/2

theorem integral_T (m : ℝ) : (∫ x in (0:ℝ)..m, x+1/2) = T m := by
  have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 m :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)/2) volume 0 m :=
    continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2, integral_id, intervalIntegral.integral_const]
  simp [T, smul_eq_mul]; ring

theorem partition (m : ℝ) : T m + R m = 4*m^2 := by
  unfold T R
  ring

theorem growth (m : ℝ) : R (2*m) = 4*R m + m := by
  unfold R
  ring

theorem selected_values : T 16 = 136 ∧ R 16 = 888 ∧ T 32 = 528 ∧ R 32 = 3568 := by
  norm_num [T,R]

#print axioms tail_pivot
#print axioms pivot_involutive
#print axioms pivot_is_dot
#print axioms pairEquiv
#print axioms highest_pivot_order
#print axioms zero_case
#print axioms integral_T
#print axioms partition
#print axioms growth
#print axioms selected_values
end ROVGRID.TrigonometricEquivalence
end
