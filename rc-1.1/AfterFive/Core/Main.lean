import Support
namespace ROVGRID.Five
open Orbit Lift Lean.Grind
set_option maxHeartbeats 12000000

theorem measurement (b c : Nat) (_hb : 2 ≤ b) (hc : 2 ≤ c)
    (ds : List Nat) (P : Nat → Prop) :
    let out := enc c (value b ds)
    (∀ d ∈ out, d < c) ∧ value c out = value b ds ∧
    (P (value c out) ↔ P (value b ds)) := by
  have h := roundtrip c (value b ds) hc
  exact ⟨h.2,h.1,by simp only [h.1]⟩

theorem selection (r : Int) :
    (complete r ↔ 3 ≤ r) ∧ (first r ↔ r=3) ∧ (one r ↔ r=3) :=
  ⟨threshold r,minimal r,singleOrbit r⟩

theorem growth (r : Nat) :
    H r = 1+3*r*(r+1) ∧ S r+1 = 2*H r ∧
    (one (r:Int) → H r = (grid.filter fun p => high p && low p).length ∧
      S r = (grid.filter fun p => high p || low p).length ∧
      H r = 37 ∧ S r = 73 ∧ H r*S r = 2701) := by
  have h := layers r
  refine ⟨h.1,by unfold S; grind,?_⟩
  intro ho
  have := (singleOrbit _).mp ho
  have e : r = 3 := by omega
  rw [e,exact_grid.2.2.2.1,exact_grid.2.2.2.2.1]
  decide

theorem projection {K : Type} [Field K] [IsCharP K 0] (p q : K × K)
    (hp : mag p = 1) (hq : mag q = 1) :
    (lift p).1 = p ∧ mag (sq p) = 1 ∧ p ≠ opp p ∧
    (sq p = sq q ↔ p=q ∨ p=opp q) :=
  ⟨rfl,(unitLaw p hp).2.1,oppositeDistinct p hp,fibers p q (hp.trans hq.symm)⟩

theorem boundary :
    (∀ w, w ∈ words ∧ blocks (blocks w) = w ∧ whole (whole w) = w) ∧
    (words.map code).Nodup ∧ words.length = 256 ∧
    fixed blocks = 32 ∧ fixed whole = 16 ∧
    (reps blocks).length = count blocks ∧ (reps whole).length = count whole ∧
    count blocks = 144 ∧ count whole = 136 ∧
    residual blocks = 880 ∧ residual whole = 888 ∧
    count blocks = count whole + 8 ∧ residual whole = residual blocks + 8 := by
  refine ⟨fun w => ⟨coverage w,rfl,rfl⟩,codes.1,codes.2,?_⟩
  decide +kernel

#print axioms measurement
#print axioms selection
#print axioms growth
#print axioms projection
#print axioms boundary
end ROVGRID.Five
