import ROVGRID_TorusClosure
namespace ROVGRID.GeneralTorus
open ROVGRID.TorusClosure

def phase (h n : Int) : Int × Int := ((h*n)%p h,(h*n)%q h)
def recover (h x y : Int) : Int := restore h x y % period h

theorem general_forward_inverse (h n : Int) :
    recover h (phase h n).1 (phase h n).2 = n % period h := by
  have e₁ := Int.emod_add_mul_ediv (h*n) (p h)
  have e₂ := Int.emod_add_mul_ediv (h*n) (q h)
  have e₁' : h*n%p h = h*n-p h*(h*n/p h) := by omega
  have e₂' : h*n%q h = h*n-q h*(h*n/q h) := by omega
  simp only [recover,phase,e₁',e₂']
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  rw [restore_forward]
  simp

theorem general_inverse_p (h x y : Int) :
   (h*recover h x y)%p h = x%p h := by
  have hp : p h ∣ period h := by
    unfold period
    exact Int.dvd_mul_right _ _
  calc
    (h*recover h x y)%p h
      = (h*restore h x y)%p h := by
          unfold recover
          rw [Int.mul_emod h (restore h x y % period h) (p h),
              Int.emod_emod_of_dvd _ hp]
          exact (Int.mul_emod h (restore h x y) (p h)).symm
    _ = x%p h := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      rw [restore_backward_p]
      simp

theorem general_inverse_q (h x y : Int) :
   (h*recover h x y)%q h = y%q h := by
  have hp : q h ∣ period h := by
    unfold period
    exact Int.dvd_mul_left _ _
  calc
    (h*recover h x y)%q h
      = (h*restore h x y)%q h := by
          unfold recover
          rw [Int.mul_emod h (restore h x y % period h) (q h),
              Int.emod_emod_of_dvd _ hp]
          exact (Int.mul_emod h (restore h x y) (q h)).symm
    _ = y%q h := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      rw [restore_backward_q]
      simp

theorem general_backward_inverse (h x y : Int)
    (hx : 0≤x ∧ x<p h) (hy : 0≤y ∧ y<q h) :
    phase h (recover h x y) = (x,y) := by
  unfold phase
  rw [general_inverse_p,general_inverse_q,Int.emod_eq_of_lt hx.1 hx.2,Int.emod_eq_of_lt hy.1 hy.2]

theorem positive_period (h : Int) (hh : 0<h) : 0 < period h := by
  unfold period
  apply Int.mul_pos <;> simp [p,q] <;> omega

theorem general_first_return (h n : Int) (_hh : 0<h) :
    phase h n = (0,0) ↔ n % period h = 0 := by
  constructor
  · intro e
    have he := general_forward_inverse h n
    rw [e] at he
    simpa [recover,restore] using he.symm
  · intro e
    have hp : p h ∣ period h := Int.dvd_mul_right _ _
    have hq : q h ∣ period h := Int.dvd_mul_left _ _
    unfold phase
    have ep : n % p h = 0 := by
      rw [← Int.emod_emod_of_dvd n hp,e]
      simp
    have eq : n % q h = 0 := by
      rw [← Int.emod_emod_of_dvd n hq,e]
      simp
    rw [Int.mul_emod h n (p h),Int.mul_emod h n (q h),ep,eq]
    simp

theorem general_first_positive_return (h n : Int) (hh : 0<h) (hn : 0<n)
    (hc : phase h n = (0,0)) : period h≤n := by
  have hpos := positive_period h hh
  by_cases hlt : period h ≤ n
  · exact hlt
  · have e := (general_first_return h n hh).mp hc
    have en := Int.emod_eq_of_lt (by omega : 0≤n) (show n<period h by omega)
    omega

theorem general_injective (h n m : Int) (he : phase h n=phase h m) :
    n%period h=m%period h := by
  rw [←general_forward_inverse h n,←general_forward_inverse h m,he]

theorem inverse_address_bounds (h x y : Int) (hh : 0<h) :
    0 ≤ recover h x y ∧ recover h x y < period h := by
  exact ⟨Int.emod_nonneg _ (by have := positive_period h hh; omega),
    Int.emod_lt_of_pos _ (positive_period h hh)⟩
end ROVGRID.GeneralTorus
