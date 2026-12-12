import Mathlib
import ROVGRID_Hopf160Concrete

/-! Euler totient bridge: exact arithmetic and finite combinatorics.
    No biological dynamics or physical identification is assumed. -/
namespace ROVGRID.EulerTotient
open ROVGRID.Hopf160Concrete

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cell_decomposition : (1024 : ℕ) = 136 + 888 := by decide
theorem shell_factorization : (888 : ℕ) = 24 * 37 := by decide
theorem scalar_identity : (73 : ℕ)^2 - 1 = 6 * 888 := by decide
theorem cell_factorization : (1024 : ℕ) = 32^2 := by decide
theorem factor_888 : (888 : ℕ) = 2^3 * 3 * 37 := by decide
theorem factor_136 : (136 : ℕ) = 2^3 * 17 := by decide

theorem phi136 : Nat.totient 136 = 64 := by decide +kernel
theorem phi888 : Nat.totient 888 = 288 := by decide +kernel
theorem phi160 : Nat.totient 160 = 64 := by decide +kernel
theorem phi864 : Nat.totient 864 = 288 := by decide +kernel
theorem phi1024 : Nat.totient 1024 = 512 := by decide +kernel

theorem rank_gap : Q.rank - P.rank = 1 := by rw [rank_Q, rank_P]
theorem dim_decomposition : (120 : ℕ) + 36 + 3 + 1 = 160 := by decide
theorem master_expansion (x : ℤ) :
    (160*x-36)*(160*x-37) = 25600*x^2-11680*x+1332 := by ring
theorem totient_rank_bridge : Nat.totient 888 = 8 * P.rank := by
  rw [phi888, rank_P]
theorem shell_rank_bridge : (888 : ℕ) = 24 * Q.rank := by rw [rank_Q]
theorem totient_factorization :
    (888:ℚ)*(1/2)*(2/3)*(36/37) = 288 := by norm_num
theorem totient_ratio :
    (288:ℚ)/888 = 36/(3*37) := by norm_num
theorem totient_combined : Nat.totient 888 = Nat.totient 136 * 9 / 2 := by
  rw [phi888, phi136]
theorem euler_deficit :
    Nat.totient 1024 - Nat.totient 136 - Nat.totient 888 = 160 := by
  rw [phi1024, phi136, phi888]

-- A codon is an ordered triple of four nucleotide labels.
abbrev Codon := Fin 4 × Fin 4 × Fin 4
def hamming (a b : Codon) : ℕ :=
  (if a.1 = b.1 then 0 else 1) +
  (if a.2.1 = b.2.1 then 0 else 1) +
  (if a.2.2 = b.2.2 then 0 else 1)
def lexBefore (a b : Codon) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)
instance (a b : Codon) : Decidable (lexBefore a b) := by
  unfold lexBefore
  infer_instance
def mutationEdges : Finset (Codon × Codon) :=
  Finset.univ.filter (fun e => hamming e.1 e.2 = 1 ∧ lexBefore e.1 e.2)
theorem codon_count : Fintype.card Codon = 64 := by decide +kernel
theorem mutation_edges : mutationEdges.card = 288 := by decide +kernel
theorem codon_totient_bridge : Nat.totient 136 = Fintype.card Codon := by
  rw [phi136, codon_count]
theorem mutation_totient_bridge : Nat.totient 888 = mutationEdges.card := by
  rw [phi888, mutation_edges]

-- Exhaustive finite inverse-totient test, scoped to positive splits of 1024.
def splits : List ℕ :=
  (List.range 1024).filter (fun a =>
    decide (0 < a ∧ Nat.totient a = 64 ∧ Nat.totient (1024-a) = 288))
-- Attempt direct kernel reduction of the entire finite enumeration.
theorem double_euler_closure : splits = [136,160] := by decide +kernel
theorem split_unique (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=1024) (hp : Nat.totient a=64) (hq : Nat.totient b=288) :
    (a=136 ∧ b=888) ∨ (a=160 ∧ b=864) := by
  have hsub : 1024-a=b := by omega
  have hm : a ∈ splits := by
    unfold splits
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega), by simp [ha,hp,hsub,hq]⟩
  rw [double_euler_closure] at hm
  simp at hm
  omega

theorem all_identities_hold :
    Nat.totient 888 = mutationEdges.card ∧
    Nat.totient 136 = Fintype.card Codon ∧
    Nat.totient 888 = 8 * P.rank ∧
    Q.rank - P.rank = 1 ∧
    Nat.totient 1024 - Nat.totient 136 - Nat.totient 888 = 160 ∧
    splits = [136,160] :=
  ⟨mutation_totient_bridge, codon_totient_bridge, totient_rank_bridge,
   rank_gap, euler_deficit, double_euler_closure⟩

#print axioms phi136
#print axioms phi888
#print axioms phi160
#print axioms phi864
#print axioms phi1024
#print axioms rank_gap
#print axioms totient_rank_bridge
#print axioms shell_rank_bridge
#print axioms euler_deficit
#print axioms codon_count
#print axioms mutation_edges
#print axioms double_euler_closure
#print axioms split_unique
#print axioms all_identities_hold
end ROVGRID.EulerTotient
