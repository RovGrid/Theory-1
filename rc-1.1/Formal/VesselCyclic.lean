import VesselCore
import VesselOverlap
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ROVGRID.Vessels

theorem residue_injective (a b i j : Nat) (_ha : 0<a) (hc : a.Coprime b)
    (hi : i<a) (hj : j<a) (h : (i*b)%a=(j*b)%a) : i=j := by
  have step : ∀ x y, x<a → y<a → x≤y → (x*b)%a=(y*b)%a → x=y := by
    intro x y hx hy hxy eq
    have hsub : ((y*b)-(x*b))%a=0 := Nat.sub_mod_eq_zero_of_mod_eq eq.symm
    rw [←Nat.sub_mul] at hsub
    have hd : a ∣ y-x := hc.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hsub)
    by_cases hzero : y-x=0
    · omega
    · have hbound := Nat.le_of_dvd (by omega : 0<y-x) hd
      omega
  by_cases hl : i≤j
  · exact step i j hi hj hl h
  · exact (step j i hj hi (by omega) h.symm).symm

theorem residue_nonzero (a b i : Nat) (ha : 0<a) (hc : a.Coprime b)
    (hi : i<a) (hp : 0<i) : (i*b)%a ≠ 0 := by
  intro hz
  have h := residue_injective a b i 0 ha hc hi ha (by simpa using hz)
  omega

theorem residue_surjective (a b r : Nat) (ha : 0<a) (hc : a.Coprime b)
    (hr : r<a) : ∃ i, i<a ∧ (i*b)%a=r := by
  let L := (List.range a).map (fun i => (i*b)%a)
  have hn : L.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have hia : i<a := by simpa [L] using hi
    have hja : j<a := by simpa [L] using hj
    apply residue_injective a b i j ha hc hia hja
    simpa [L] using eq
  have hs : L ⊆ List.range a := by
    intro x hx
    simp only [L,List.mem_map] at hx
    obtain ⟨i,_,rfl⟩ := hx
    exact List.mem_range.mpr (Nat.mod_lt _ ha)
  have hmem : r ∈ L := by
    by_cases hm : r∈L
    · exact hm
    · have hcons : (r::L).Nodup := List.nodup_cons.mpr ⟨hm,hn⟩
      have hsub : (r::L) ⊆ List.range a := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with e|e
        · subst x; exact List.mem_range.mpr hr
        · exact hs e
      have hh := hcons.length_le_of_subset hsub
      simp [L] at hh
      omega
  simp only [L,List.mem_map,List.mem_range] at hmem
  exact hmem

-- Exact frequency law in one nonnested common sector:
-- internal cuts have complementary lengths r and a-r (residue permutation).
-- The two split counts per r plus b-a+1 unsplit intervals give this histogram.
def localGapCount (a b length : Nat) : Nat :=
  if length=0 then 0 else if length<a then 2 else if length=a then b-a+1 else 0

theorem local_uniform_iff_consecutive (a b : Nat) (ha : 2≤a) (hb : a<b) :
    (∀ l, 1≤l → l≤a → localGapCount a b l=localGapCount a b 1) ↔ b=a+1 := by
  constructor
  · intro h
    have e := h a (by omega) (by omega)
    simp [localGapCount, show 1<a by omega, show a≠0 by omega] at e
    omega
  · intro h l hl hla
    subst b
    by_cases e : l<a
    · simp [localGapCount, show l≠0 by omega, e, show 1<a by omega]
    · have el : l=a := by omega
      subst l
      simp [localGapCount, show a≠0 by omega, show 1<a by omega]

theorem local_resolution_selection (a b : Nat) (ha : 2≤a) (hb : a<b)
    (hcount : a+b-1=8)
    (huni : ∀ l, 1≤l → l≤a → localGapCount a b l=localGapCount a b 1) :
    a=4 ∧ b=5 := by
  have h := (local_uniform_iff_consecutive a b ha hb).mp huni
  omega

theorem general_resolution_selection (a b t : Nat) (ha : 2≤a) (hb : a<b)
    (hcount : a+b-1=2*t)
    (huni : ∀ l, 1≤l → l≤a → localGapCount a b l=localGapCount a b 1) :
    a=t ∧ b=t+1 := by
  have h := (local_uniform_iff_consecutive a b ha hb).mp huni
  omega

def onGrid (n : Nat) (u : Nat) : Prop := u∣n
-- A family of reduced-denominator grids, as a membership predicate.
def onUnion (ns : List Nat) (u : Nat) : Prop := ∃ n ∈ ns, onGrid n u

theorem redundant_grid_iff (r : Nat) (ns : List Nat) :
    (∀ u, onGrid r u → onUnion ns u) ↔ ∃ n ∈ ns, r∣n := by
  constructor
  · intro h
    exact h r (Nat.dvd_refl r)
  · intro h u hu
    obtain ⟨n,hn,hr⟩ := h
    exact ⟨n,hn,Nat.dvd_trans hu hr⟩

-- Multiplicity information at a known divisor determines the next
-- coefficient once all proper-multiple coefficients have been recovered.
theorem multiplicity_inverse_step (m known total : Int) (h : total=m+known) :
    m=total-known := by omega

-- A concrete periodic circular grid: all positions in [0,K).
def alignedGrid (K p : Nat) : List Nat :=
  (List.range p).map (fun j => j*(K/p))
def circularUnion (K : Nat) (ps : List Nat) : List Nat :=
  (List.range K).filter (fun x => ps.any (fun p => x % (K/p) == 0))
def cyclicGaps (K : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | x::tail => (List.zipWith (fun a b => b-a) (x::tail) (tail++[K+x]))

theorem resolution_triple_example :
    (10 : Nat).gcd 16=2 ∧ (16 : Nat).gcd 20=4 ∧
    (10 : Nat).gcd 20=10 ∧ (16 : Nat).lcm 20=80 ∧
    (circularUnion 80 [10,16,20]).length=32 := by decide

theorem cyclic_gap_example :
    cyclicGaps 80 (circularUnion 80 [10,16,20]) =
      List.flatten (List.replicate 4 [4,1,3,2,2,3,1,4]) := by decide

theorem cyclic_gap_distribution_example :
    let gaps := cyclicGaps 80 (circularUnion 80 [10,16,20])
    [1,2,3,4].map (fun i => gaps.count i)=[8,8,8,8] := by decide

theorem cyclic_redundancy_example :
    circularUnion 80 [10,16,20]=circularUnion 80 [16,20] := by decide

end ROVGRID.Vessels

namespace ROVGRID.Vessels

theorem finite_union_count {T : Type} (xs : List T) (u v : T → Bool) :
    (xs.filter u).length+(xs.filter v).length =
    (xs.filter (fun x => u x || v x)).length+
    (xs.filter (fun x => u x && v x)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hu : u x <;> cases hv : v x <;> simp [hu,hv] <;> omega

theorem count_multiples (s n : Nat) (hs : 0<s) :
    ((List.range (s*n)).filter (fun i => i%s==0)).length=n := by
  let L := (List.range n).map (fun i => i*s)
  let R := (List.range (s*n)).filter (fun i => i%s==0)
  have hL : L.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj e
    apply Nat.mul_right_cancel hs
    simpa [L] using e
  have hR : R.Nodup := by
    exact List.Pairwise.filter _ List.nodup_range
  have hp : L.Perm R := (List.perm_ext_iff_of_nodup hL hR).mpr (by
    intro x
    simp only [L,R,List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨i,hi,rfl⟩
      constructor
      · rw [Nat.mul_comm s n]; exact Nat.mul_lt_mul_of_pos_right hi hs
      · rw [Nat.mul_comm]; exact Nat.mul_mod_right s i
    · rintro ⟨hx,hmod⟩
      obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero hmod
      refine ⟨i,?_,by simpa [Nat.mul_comm] using hi.symm⟩
      rw [hi] at hx
      exact Nat.lt_of_mul_lt_mul_left hx)
  have e := hp.length_eq
  simpa [L,R] using e.symm

theorem cyclic_union_cardinality (p q : Nat) (hp : 0<p) (hq : 0<q) :
    ((List.range (p*q)).filter (fun x => (x%p==0) || (x%q==0))).length
       = p+q-p.gcd q := by
  have countP := count_multiples p q hp
  have countQ := count_multiples q p hq
  rw [Nat.mul_comm q p] at countQ
  have countG := count_multiples (p.lcm q) (p.gcd q) (Nat.lcm_pos hp hq)
  rw [Nat.mul_comm (p.lcm q),Nat.gcd_mul_lcm] at countG
  have eqPred : (fun x : Nat => (x%p==0)&&(x%q==0)) =
      (fun x : Nat => x%(p.lcm q)==0) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,beq_iff_eq,←Nat.dvd_iff_mod_eq_zero,Nat.lcm_dvd_iff]
  have e := finite_union_count (List.range (p*q)) (fun x => x%p==0) (fun x => x%q==0)
  rw [countP,countQ,eqPred,countG] at e
  omega

end ROVGRID.Vessels
