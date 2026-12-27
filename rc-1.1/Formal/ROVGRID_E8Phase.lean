import Mathlib

/- ROVGRID_E8Phase | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_E8Phase.lean | historical check 49104890823 -/
section
namespace ROVGRID.E8Phase
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- Simple-root coordinates of E8 modulo 2E8.
-- Dynkin chain 0-1-2-3-4-5-6, with node 7 attached to node 2.
abbrev V := Fin 256
def bit (x : V) (i : Nat) : Nat := (x.val / 2^i) % 2
def add (x y : V) : V :=
  ⟨Nat.xor x.val y.val % 256, Nat.mod_lt _ (by decide)⟩
def q (x : V) : Nat :=
  (bit x 0 + bit x 1 + bit x 2 + bit x 3 +
   bit x 4 + bit x 5 + bit x 6 + bit x 7 +
   bit x 0 * bit x 1 + bit x 1 * bit x 2 +
   bit x 2 * bit x 3 + bit x 3 * bit x 4 +
   bit x 4 * bit x 5 + bit x 5 * bit x 6 +
   bit x 2 * bit x 7) % 2
def polar (x y : V) : Nat := (q (add x y) + q x + q y) % 2
def reflect (a x : V) : V := if polar a x = 1 then add a x else x
def word : List V := [89,200,117,255,193,37,120,147]
def weylWord (x : V) : V := word.foldl (fun u a => reflect a u) x

-- Cached columns of the same linear map; their agreement is checked below.
def columns : List V := [63,185,249,188,145,159,16,168]
def W (x : V) : V :=
  (columns.zipIdx).foldl (fun u (v,i) => if bit x i = 1 then add u v else u) 0
def A (x : V) : V := add (W x) 1
def W2 (x : V) : V := W (W x)
def W4 (x : V) : V := W2 (W2 x)
def A2 (x : V) : V := A (A x)
def A4 (x : V) : V := A2 (A2 x)
def A8 (x : V) : V := A4 (A4 x)

def allV : List V := List.finRange 256
def nonsingular : List V := allV.filter (fun x => q x == 1)
def singular : List V := allV.filter (fun x => q x == 0)

theorem quadratic_counts :
    singular.length = 136 ∧ nonsingular.length = 120 := by decide +kernel
theorem word_nonsingular : word.all (fun a => q a == 1) = true := by decide +kernel
theorem cached_weyl_word : ∀ x : V, W x = weylWord x := by decide +kernel
theorem W_preserves_q : ∀ x : V, q (W x) = q x := by decide +kernel
theorem W_four : ∀ x : V, W4 x = x := by decide +kernel
theorem W_free_on_roots : ∀ x : V, q x = 1 → W2 x ≠ x := by decide +kernel
theorem A_eight : ∀ x : V, A8 x = x := by decide +kernel
theorem A_four_translation : ∀ x : V, A4 x = add x 49 := by decide +kernel
theorem A_free : ∀ x : V, A4 x ≠ x := by decide +kernel

def wRep (x : V) : V := min x (min (W x) (min (W2 x) (W (W2 x))))
def aRep (x : V) : V :=
  ([A x, A2 x, A (A2 x), A4 x, A (A4 x),
    A2 (A4 x), A (A2 (A4 x))] : List V).foldl min x
def wReps : List V := nonsingular.filter (fun x => x == wRep x)
def aReps : List V := allV.filter (fun x => x == aRep x)

theorem phase_cycle_counts :
    wReps.length = 30 ∧ aReps.length = 32 := by decide +kernel

-- Separate, explicit phase extension: three whole copies plus the root sector.
-- This is not a lattice isomorphism or an intrinsic unique phase action.
theorem extension_counts :
    wReps.length * 4 + (3 * aReps.length) * 8 = 888 ∧
    wReps.length + 2 * (3 * aReps.length) = 222 := by
  rw [phase_cycle_counts.1, phase_cycle_counts.2]
  decide

#print axioms quadratic_counts
#print axioms cached_weyl_word
#print axioms W_preserves_q
#print axioms W_four
#print axioms W_free_on_roots
#print axioms A_eight
#print axioms A_four_translation
#print axioms A_free
#print axioms phase_cycle_counts
#print axioms extension_counts
end ROVGRID.E8Phase
end
