import CommonSelectionKernel
import LocalDimension
namespace ROVGRID.NativeCompression
open Lean.Grind

theorem local_psi_eq (x : Int) : ROVGRID.LocalDimension.psi x=psi x := by
  unfold ROVGRID.LocalDimension.psi psi triple pair source
  grind

theorem local_positive_reconstructed (x : Int) (hx : x>0) :
    ROVGRID.LocalDimension.psi x=0 ↔ x=3 := by
  rw [local_psi_eq]
  have h := select_of_cancellation x (by omega) (fun a b h => Int.mul_eq_zero.mp h)
  simpa [triple,pair,source] using h

theorem local_relation_reconstructed (d N E R : Int) (_hN : 0<N)
    (hE : 2*E=N*d) (hR : 4*R=N*d*(d-1)) :
    4*(R-E)=N*ROVGRID.LocalDimension.psi d := by
  have h := hamming_scaled N E R d
    (by simpa [pair,source] using hE)
    (by simpa [quad,pair,source] using hR)
  rw [local_psi_eq]
  simpa [quad,pair,source] using h

theorem local_sector_reconstructed (m A I B : Int)
    (hB : B=m*A) (hI : 2*(I-1)=m*A*(A-1)) :
    2*(I-1-B)=m*ROVGRID.LocalDimension.psi A := by
  have h := unit_pair A
  simp only [pair,source] at h
  have hm := congrArg (fun t : Int => m*t) h
  rw [local_psi_eq]
  grind

theorem local_joint_reconstructed (A d : Int) (hA : 0<A) (hd : 0<d)
    (ha : ROVGRID.LocalDimension.psi A=0) (hh : ROVGRID.LocalDimension.psi d=0) :
    A=3 ∧ d=3 :=
  ⟨(local_positive_reconstructed A hA).mp ha,(local_positive_reconstructed d hd).mp hh⟩

open ROVGRID.LocalDimension in
theorem local_actual_relations_reconstructed (d : Nat) (hd : 0<d) :
    4*((undirectedRelations d 2 : Int)-(undirectedRelations d 1 : Int)) =
      (2^d : Int)*ROVGRID.LocalDimension.psi (d:Int) := by
  have hh := generalOrderedCounts d
  have h1 := congrArg Int.ofNat (halfExact d 1 hd)
  have h2 := congrArg Int.ofNat (halfExact d 2 hd)
  have he := congrArg Int.ofNat hh.1
  have hr := congrArg Int.ofNat hh.2
  change ((2*undirectedRelations d 1 : Nat):Int) = (orderedRelations d 1:Int) at h1
  change ((2*undirectedRelations d 2 : Nat):Int) = (orderedRelations d 2:Int) at h2
  change (orderedRelations d 1:Int) = ((2^d*d : Nat):Int) at he
  change ((2*orderedRelations d 2 : Nat):Int) = ((2^d*(d*(d-1)) : Nat):Int) at hr
  simp only [Int.natCast_mul, Int.natCast_pow, Int.natCast_sub (show 1 ≤ d by omega)] at h1 h2 he hr
  simp at h1 h2 he hr
  apply local_relation_reconstructed _ _ _ _ (by exact Int.pow_pos (by decide))
  · omega
  · rw [← Int.mul_assoc] at hr
    omega

open ROVGRID.LocalDimension in
theorem local_joint_actual_reconstructed (A m I B : Int) (d : Nat)
    (hA : 0<A) (hm : 0<m) (hd : 0<d)
    (hB : B=m*A) (hI : 2*(I-1)=m*A*(A-1))
    (hBalance : I-1=B) (hRelations : undirectedRelations d 2=undirectedRelations d 1) :
    A=3 ∧ d=3 := by
  have h1 := local_sector_reconstructed m A I B hB hI
  rw [hBalance] at h1
  have ha : ROVGRID.LocalDimension.psi A=0 := by
    have he : m*ROVGRID.LocalDimension.psi A=0 := by omega
    rcases Int.mul_eq_zero.mp he with he | he <;> omega
  have h2 := local_actual_relations_reconstructed d hd
  rw [hRelations] at h2
  have hPos : 0<(2^d:Int) := Int.pow_pos (by decide)
  have hh : ROVGRID.LocalDimension.psi (d:Int)=0 := by
    have he : (2^d:Int)*ROVGRID.LocalDimension.psi (d:Int)=0 := by omega
    rcases Int.mul_eq_zero.mp he with he | he <;> omega
  have hp := local_joint_reconstructed A (d:Int) hA (by omega) ha hh
  exact ⟨hp.1,by omega⟩

end ROVGRID.NativeCompression
