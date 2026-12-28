import Std

namespace ROVGRID.NativeCompression
open Lean.Grind

section Algebra
variable {K : Type} [CommRing K]
def source : K := 1
def pair : K := source + source
def triple : K := pair + source
def quad : K := pair * pair
def psi (x : K) : K := x * (x - triple)

theorem source_values : (source : K) = 1 ∧ (pair : K) = 2 ∧
    (triple : K) = 3 ∧ (quad : K) = 4 := by
  simp [source,pair,triple,quad]
  grind

theorem unit_pair (x : K) : x*(x-source)-pair*x = psi x := by
  unfold psi triple pair source
  grind

theorem shell_square (x : K) :
    quad*x^2+source-((x+source)^3-x^3)=psi x := by
  unfold psi triple quad pair source
  grind

theorem stabilizer_gap (x : K) :
    (x-source)*(x-pair)-pair=psi x := by
  unfold psi triple pair source
  grind

theorem folding_scaled (m g x : K)
    (h : pair*g=m*(x-source)*(x-pair)) :
    pair*(g-m)=m*psi x := by
  have hp := stabilizer_gap x
  grind

theorem hamming_scaled (N f₁ f₂ x : K)
    (h₁ : pair*f₁=N*x)
    (h₂ : quad*f₂=N*x*(x-source)) :
    quad*(f₂-f₁)=N*psi x := by
  unfold psi triple quad pair source at *
  grind

theorem radial_scaled (x r₁ r₂ : K)
    (h₁ : x*r₁=quad*(x-source))
    (h₂ : x*r₂=quad*pair*(x-pair)) :
    x^2*(r₂-r₁)=quad*psi x := by
  unfold psi triple quad pair source at *
  grind

theorem select_of_cancellation (x : K) (hx : x≠0)
    (cancel : ∀ a b : K, a*b=0 → a=0 ∨ b=0) :
    psi x=0 ↔ x=triple := by
  unfold psi
  constructor
  · intro h
    rcases cancel x (x-triple) h with h0 | h0
    · exact False.elim (hx h0)
    · grind
  · intro h
    rw [h]
    grind
end Algebra

section Ordered
variable {F : Type} [Field F] [IsCharP F 0] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem select (x : F) (hx : 0<x) : psi x=0 ↔ x=triple := by
  exact select_of_cancellation x (by grind) (by intro a b h; grind)

theorem scaled_select (x c v : F) (hx : 0<x) (hc : c≠0)
    (hv : v=c*psi x) : v=0 ↔ x=triple := by
  have h := select x hx
  grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem radial_divided (x : F) (hx : x≠0) :
    x^2*(quad*pair*(x-pair)/x-quad*(x-source)/x)=quad*psi x := by
  apply radial_scaled
  all_goals grind

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem folding_divided (m x : F) :
    pair*(m*(x-source)*(x-pair)/pair-m)=m*psi x := by
  apply folding_scaled
  unfold pair source
  grind

-- The original domain restrictions remain part of each application.
theorem fold_select (m x : F) (hm : m≠0) (hx : 0<x) :
    m*(x-source)*(x-pair)/pair=m ↔ x=triple := by
  have h := folding_divided m x
  have hs := select x hx
  simp only [pair,source] at *
  grind

theorem radial_select (x : F) (hx : 0<x) :
    quad*pair*(x-pair)/x=quad*(x-source)/x ↔ x=triple := by
  have hx0 : x≠0 := by grind
  have h := radial_divided x hx0
  have hs := select x hx
  have hn : x^2≠0 := by grind
  simp only [quad,pair,source] at *
  grind

theorem hamming_select (N f₁ f₂ x : F) (hN : N≠0) (hx : 0<x)
    (h₁ : pair*f₁=N*x) (h₂ : quad*f₂=N*x*(x-source)) :
    f₂=f₁ ↔ x=triple := by
  have h := hamming_scaled N f₁ f₂ x h₁ h₂
  have hs := select x hx
  simp only [quad,pair,source] at *
  grind

end Ordered

end ROVGRID.NativeCompression
