import Mathlib

/- ROVGRID_MinimalKernel | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_MinimalKernel.lean | historical check 49104890823 -/
section
namespace ROVGRID.MinimalKernel
set_option warningAsError true

-- Only two numeric generators are declared.
def source : ℕ := 1
def arity : ℕ := 3
def absence : ℕ := source - source
def binary : ℕ := arity - source
def dimension : ℕ := arity + source
def dyadic : ℕ := binary ^ arity

-- Chosen construction rules: symmetric shell with antipodal quotient,
-- half-shell, and binary pair of arity-dimensional cubes.
def shell (n : ℚ) : ℚ :=
  ((n + (source : ℚ))^dimension -
    (n - (source : ℚ))^dimension) / (binary : ℚ)
def halfShell (k : ℚ) : ℚ :=
  shell ((binary : ℚ)*k) / (binary : ℚ)
def volume (k : ℚ) : ℚ :=
  (binary : ℚ)*((dimension : ℚ)*k)^arity
def triangular (n : ℚ) : ℚ :=
  n*(n+(source : ℚ))/(binary : ℚ)

theorem shell_expansion (n : ℚ) :
    shell n = 4*n^3+4*n := by
  norm_num [shell, source, dimension, arity, binary]
  ring

theorem source_balance (k : ℚ) :
    shell ((arity : ℚ)*k)+halfShell k-volume k =
      -4*k*(k-2)*(k+2) := by
  unfold halfShell volume
  rw [shell_expansion, shell_expansion]
  norm_num [arity, binary, dimension, source]
  ring

-- No independent complement C, nor an independent scale B, occurs.
theorem positive_closure (k : ℚ) (hk : 0 < k) :
    shell ((arity : ℚ)*k)+halfShell k=volume k ↔
      k=(binary : ℚ) := by
  have hb : (binary : ℚ)=2 := by decide
  rw [hb]
  constructor
  · intro h
    have hz : -4*k*(k-2)*(k+2)=0 := by
      rw [← source_balance, h, sub_self]
    rcases mul_eq_zero.mp hz with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · linarith
      · linarith
    · linarith
  · rintro rfl
    norm_num [shell, halfShell, volume, arity, binary, dimension, source]

theorem independent_triangular_partition (k : ℚ) (hk : 0 < k)
    (h : shell ((arity : ℚ)*k)+halfShell k=volume k) :
    triangular ((dyadic : ℚ)*k)=halfShell k ∧
    ((binary : ℚ)*(dyadic : ℚ)*k)^2=volume k := by
  have he := (positive_closure k hk).mp h
  subst k
  norm_num [triangular, halfShell, shell, volume, dyadic, binary, dimension, arity, source]

theorem kernel_values :
    volume (binary : ℚ)=1024 ∧
    halfShell (binary : ℚ)=136 ∧
    shell ((arity : ℚ)*(binary : ℚ))=888 := by
  norm_num [volume, halfShell, shell, arity, binary, dimension, source]

#print axioms shell_expansion
#print axioms source_balance
#print axioms positive_closure
#print axioms independent_triangular_partition
#print axioms kernel_values
end ROVGRID.MinimalKernel
end
