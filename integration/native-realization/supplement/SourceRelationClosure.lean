import Std

namespace ROVGRID.SourceRelationClosure

def source : Int := 1
def pairUnit : Int := source + source

-- x represents a source value in half-unit coordinates.  r is the integer
-- relation measurement.  The choice of dimension is not an input.
def Symmetric {n : Nat} (r : Fin n → Fin n → Int) : Prop :=
  ∀ i j, r i j = r j i

def Compatible {n : Nat} (x : Fin n → Int) (r : Fin n → Fin n → Int) : Prop :=
  ∀ i j, i ≠ j → x i + x j = pairUnit * r i j

def Exact (n : Nat) : Prop :=
  ∀ r : Fin n → Fin n → Int, Symmetric r →
    ∃ x : Fin n → Int, Compatible x r ∧
      ∀ z : Fin n → Int, Compatible z r → z = x

theorem singleton_not_exact : ¬ Exact 1 := by
  intro h
  let r : Fin 1 → Fin 1 → Int := fun _ _ => 0
  obtain ⟨x, hx, hu⟩ := h r (by intro i j; rfl)
  let v : Fin 1 → Int := fun _ => 0
  let w : Fin 1 → Int := fun _ => source
  have hv : Compatible v r := by
    intro i j hij
    exact False.elim (hij (Fin.ext (by omega)))
  have hw : Compatible w r := by
    intro i j hij
    exact False.elim (hij (Fin.ext (by omega)))
  have hcomp := congrFun ((hu v hv).trans (hu w hw).symm) (0 : Fin 1)
  simp [v, w, source] at hcomp

theorem pair_not_exact : ¬ Exact 2 := by
  intro h
  let r : Fin 2 → Fin 2 → Int := fun _ _ => 0
  obtain ⟨x, hx, hu⟩ := h r (by intro i j; rfl)
  let v : Fin 2 → Int := fun _ => 0
  let w : Fin 2 → Int := fun i => if i.val = 0 then source else -source
  have hv : Compatible v r := by
    intro i j hij
    simp [v, r]
  have hw : Compatible w r := by
    intro i j hij
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    all_goals simp_all [w, r, source] <;> omega
  have hcomp := congrFun ((hu v hv).trans (hu w hw).symm) (0 : Fin 2)
  simp [v, w, source] at hcomp

theorem larger_not_exact (n : Nat) (hn : 4 ≤ n) : ¬ Exact n := by
  intro h
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let e : Fin n := ⟨3, by omega⟩
  let r : Fin n → Fin n → Int := fun i j =>
    if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then source else 0
  have hr : Symmetric r := by
    intro i j
    simp only [r]
    have hiff : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔
        ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by
      constructor <;> intro h <;> rcases h with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    simp only [hiff]
  obtain ⟨x, hx, hu⟩ := h r hr
  have hab : a ≠ b := by intro he; have hh := congrArg Fin.val he; simp [a,b] at hh
  have hce : c ≠ e := by intro he; have hh := congrArg Fin.val he; simp [c,e] at hh
  have hac : a ≠ c := by intro he; have hh := congrArg Fin.val he; simp [a,c] at hh
  have hbe : b ≠ e := by intro he; have hh := congrArg Fin.val he; simp [b,e] at hh
  have h₁ := hx a b hab
  have h₂ := hx c e hce
  have h₃ := hx a c hac
  have h₄ := hx b e hbe
  simp [r, a,b,c,e,pairUnit,source] at h₁ h₂ h₃ h₄
  omega

theorem triple_exact : Exact 3 := by
  intro r hr
  let x : Fin 3 → Int := fun i =>
    if i.val = 0 then r 0 1 + r 0 2 - r 1 2
    else if i.val = 1 then r 0 1 + r 1 2 - r 0 2
    else r 0 2 + r 1 2 - r 0 1
  have cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hh : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hh with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  refine ⟨x, ?_, ?_⟩
  · intro i j hij
    have hs01 := hr 1 0
    have hs02 := hr 2 0
    have hs12 := hr 2 1
    rcases cases3 i with h | h | h <;>
      rcases cases3 j with h' | h' | h' <;>
      subst i <;> subst j
    all_goals simp_all [x, pairUnit, source] <;> omega
  · intro z hz
    have h₁ := hz 0 1 (by decide)
    have h₂ := hz 0 2 (by decide)
    have h₃ := hz 1 2 (by decide)
    simp [pairUnit, source] at h₁ h₂ h₃
    funext i
    rcases cases3 i with h | h | h <;> subst i
    all_goals simp [x] <;> omega

theorem native_selection (n : Nat) (hn : 0 < n) :
    Exact n ↔ n = 1 + 1 + 1 := by
  constructor
  · intro h
    by_cases h1 : n = 1
    · subst n
      exact False.elim (singleton_not_exact h)
    by_cases h2 : n = 2
    · subst n
      exact False.elim (pair_not_exact h)
    by_cases h3 : n = 3
    · omega
    have h4 : 4 ≤ n := by omega
    exact False.elim (larger_not_exact n h4 h)
  · intro h
    have hh : n = 3 := by omega
    subst n
    exact triple_exact

-- Reversibility onto the image alone does NOT select the dimension.
theorem compatible_injective (n : Nat) (hn : 3 ≤ n)
    (r : Fin n → Fin n → Int) (x z : Fin n → Int)
    (hx : Compatible x r) (hz : Compatible z r) : x = z := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by intro he; have hh := congrArg Fin.val he; simp [a,b] at hh
  have hac : a ≠ c := by intro he; have hh := congrArg Fin.val he; simp [a,c] at hh
  have hbc : b ≠ c := by intro he; have hh := congrArg Fin.val he; simp [b,c] at hh
  have xa := hx a b hab
  have xb := hx a c hac
  have xc := hx b c hbc
  have za := hz a b hab
  have zb := hz a c hac
  have zc := hz b c hbc
  have ha : x a = z a := by omega
  funext i
  by_cases hi : i = a
  · simpa [hi] using ha
  have hxi := hx i a hi
  have hzi := hz i a hi
  omega

theorem four_is_reconstructible_but_not_exact :
    (∀ (r : Fin 4 → Fin 4 → Int) (x z : Fin 4 → Int),
        Compatible x r → Compatible z r → x = z) ∧ ¬ Exact 4 :=
  ⟨fun r x z => compatible_injective 4 (by decide) r x z,
   larger_not_exact 4 (by decide)⟩

-- The only numeral in the source-unit definition is the unit itself.
def sourceCard : Nat := source.toNat

theorem source_language_selection (n : Nat) (hn : 0 < n) :
    Exact n ↔ n = sourceCard + sourceCard + sourceCard := by
  simpa [sourceCard, source] using native_selection n hn

#print axioms source_language_selection
#print axioms compatible_injective
#print axioms four_is_reconstructible_but_not_exact
#print axioms native_selection
#print axioms singleton_not_exact
#print axioms pair_not_exact
#print axioms larger_not_exact
#print axioms triple_exact
end ROVGRID.SourceRelationClosure
