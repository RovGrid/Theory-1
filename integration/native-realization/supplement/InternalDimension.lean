import Mathlib
import LocalDimension
import VesselCore
import ROVGRID_BinduNecessity
import DynamicCuboidClosure
import Connect

/-! INTERNAL DIMENSION, 29 Dec 2026.
    Exact conditional statements; no additional axioms.
    bettiCount is a numerical cellular recurrence, NOT yet a library
    identification with reduced homology. The K4 basis model below is
    explicit and finite; no general matroid or exterior-power API claim. -/
namespace ROVGRID.InternalDimension
open scoped BigOperators

open ROVGRID.LocalDimension (sphere sphereOne sphereTwo hamming)
open ROVGRID.Vessels (binom faceCount)

theorem sphere_binom (d k : Nat) : sphere d k = binom d k := by
  induction d generalizing k with
  | zero => cases k <;> simp [sphere, binom]
  | succ d ih =>
    cases k <;> simp [sphere, binom, ih, ROVGRID.Vessels.binom_zero, Nat.add_comm]

def nOne (d q : Nat) : Nat := d*(q-1)
def nTwo (d q : Nat) : Nat := sphere d 2*(q-1)^2
def nMax (d q : Nat) : Nat := (q-1)^d

theorem pair_factor (d q : Nat) :
    2*nTwo d q = nOne d q*((d-1)*(q-1)) := by
  unfold nTwo nOne
  calc
    2*(sphere d 2*(q-1)^2) = (2*sphere d 2)*(q-1)^2 := by ring
    _ = d*(q-1)*((d-1)*(q-1)) := by rw [sphereTwo]; ring

theorem pair_balance_iff (d q : Nat) (hd : 2≤d) (hq : 2≤q) :
    nOne d q = nTwo d q ↔ (d-1)*(q-1)=2 := by
  have hp : 0 < nOne d q := Nat.mul_pos (by omega) (by omega)
  have hf := pair_factor d q
  constructor
  · intro he
    have hh : nOne d q*((d-1)*(q-1)) = nOne d q*2 := by
      rw [← hf, ← he]; ring
    exact Nat.eq_of_mul_eq_mul_left hp hh
  · intro he
    rw [he, Nat.mul_comm (nOne d q) 2] at hf
    omega

theorem pair_solutions (d q : Nat) (hd : 2≤d) (hq : 2≤q) :
    nOne d q = nTwo d q ↔ (d=2 ∧ q=3) ∨ (d=3 ∧ q=2) := by
  rw [pair_balance_iff d q hd hq]
  constructor
  · intro h
    have h1 := Nat.mul_le_mul_left (d-1) (show 1≤q-1 by omega)
    have h2 := Nat.mul_le_mul_right (q-1) (show 1≤d-1 by omega)
    rw [Nat.mul_one,h] at h1
    rw [Nat.one_mul,h] at h2
    have hd' : d≤3 := by omega
    have hq' : q≤3 := by omega
    interval_cases d <;> interval_cases q <;> simp_all
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem positive_power_one (x d : Nat) (hd : 0<d) : x^d=1 ↔ x=1 := by
  cases d with
  | zero => omega
  | succ d =>
    constructor
    · intro h
      rw [pow_succ] at h
      have hp : 0 < x^d := by
        by_contra hn
        have hz : x^d=0 := by omega
        rw [hz,zero_mul] at h
        omega
      have hl := Nat.mul_le_mul_right x (show 1≤x^d by omega)
      rw [Nat.one_mul,h] at hl
      have hx : x≠0 := by
        intro e
        rw [e,mul_zero] at h
        omega
      omega
    · rintro rfl
      simp

theorem unique_max_iff (d q : Nat) (hd : 0<d) (hq : 2≤q) :
    nMax d q = 1 ↔ q=2 := by
  unfold nMax
  rw [positive_power_one (q-1) d hd]
  omega

theorem joint_dimension_binary (d q : Nat) (hd : 2≤d) (hq : 2≤q) :
    (nOne d q = nTwo d q ∧ nMax d q=1) ↔ d=3 ∧ q=2 := by
  rw [pair_solutions d q hd hq,unique_max_iff d q (by omega) hq]
  omega

theorem selected_states (d q : Nat) (hd : 2≤d) (hq : 2≤q)
    (h : nOne d q = nTwo d q ∧ nMax d q=1) : q^d=8 := by
  obtain ⟨rfl,rfl⟩ := (joint_dimension_binary d q hd hq).mp h
  decide

-- The counts above are the standard product counts; the existing
-- binary sphere enumeration is an independent realization for q=2.
theorem binary_spheres (d : Nat) : nOne d 2=sphere d 1 ∧ nTwo d 2=sphere d 2 := by
  simp [nOne,nTwo,sphereOne]

-- Every adjacent exchange of two commuting operations preserves the
-- result, including when a prefix and suffix are already applied.
theorem adjacent_exchange {X : Type*} (P S T Q : X→X)
    (h : ∀ x, S (T x)=T (S x)) (x : X) :
    P (S (T (Q x)))=P (T (S (Q x))) := by rw [h]

def applyWord {X I : Type*} (T : I → X → X) (xs : List I) (x : X) : X :=
  xs.foldr (fun i a => T i a) x

theorem permutation_invariant {X I : Type*} (T : I → X → X)
    (hc : ∀ i j x, T i (T j x)=T j (T i x))
    {xs ys : List I} (h : xs.Perm ys) (x : X) :
    applyWord T xs x=applyWord T ys x := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [applyWord,List.foldr_cons] at *; rw [ih]
  | swap a b l => simp only [applyWord,List.foldr_cons]; exact hc _ _ _
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

-- Actual interval enumeration in the binary word model, not a numeric fit.
def intervalWords : List Bool → List Bool → List (List Bool)
  | [], [] => [[]]
  | a::as, b::bs =>
    if a=b then (intervalWords as bs).map (a::·)
    else (intervalWords as bs).map (false::·) ++ (intervalWords as bs).map (true::·)
  | _, _ => []

theorem interval_length (x y : List Bool) (h : x.length=y.length) :
    (intervalWords x y).length=2^(hamming x y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [intervalWords,hamming] at *
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hh : xs.length=ys.length := by simpa using h
      have e := ih ys hh
      cases a <;> cases b <;>
        simp [intervalWords,hamming,e,Nat.one_add,pow_succ,Nat.mul_two]

theorem cons_nodup (b : Bool) (l : List (List Bool)) (h : l.Nodup) :
    (l.map (b::·)).Nodup := by
  change List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  change List.Pairwise (· ≠ ·) _ at h
  exact List.Pairwise.imp (fun hn he => hn (List.cons.inj he).2) h

theorem interval_nodup (x y : List Bool) : (intervalWords x y).Nodup := by
  induction x generalizing y with
  | nil => cases y <;> simp [intervalWords]
  | cons a xs ih =>
    cases y with
    | nil => simp [intervalWords]
    | cons b ys =>
      by_cases h : a=b
      · simp only [intervalWords, if_pos h]
        exact cons_nodup a _ (ih ys)
      · simp only [intervalWords, if_neg h, List.nodup_append]
        refine ⟨cons_nodup false _ (ih ys),cons_nodup true _ (ih ys),?_⟩
        intro p hp q hq he
        rw [List.mem_map] at hp hq
        rcases hp with ⟨p',_,rfl⟩
        rcases hq with ⟨q',_,rfl⟩
        cases he

theorem hamming_triangle (x y z : List Bool)
    (hxy : x.length=y.length) (hyz : y.length=z.length) :
    hamming x z ≤ hamming x y+hamming y z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [hamming] at *
  | cons a xs ih =>
    cases y with
    | nil => simp at hxy
    | cons b ys =>
      cases z with
      | nil => simp at hyz
      | cons c zs =>
        have e := ih ys zs (by simpa using hxy) (by simpa using hyz)
        cases a <;> cases b <;> cases c <;> simp [hamming] at * <;> omega

theorem interval_membership (x y z : List Bool)
    (hxy : x.length=y.length) (hxz : x.length=z.length) :
    z ∈ intervalWords x y ↔ hamming x z+hamming z y=hamming x y := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [intervalWords,hamming] at *
  | cons a xs ih =>
    cases y with
    | nil => simp at hxy
    | cons b ys =>
      cases z with
      | nil => simp at hxz
      | cons c zs =>
        have he : xs.length=ys.length := by simpa using hxy
        have hf : xs.length=zs.length := by simpa using hxz
        have e := ih ys zs he hf
        have tri := hamming_triangle xs zs ys hf (hf.symm.trans he)
        cases a <;> cases b <;> cases c <;>
          simp [intervalWords,hamming,List.mem_map,e] <;> omega

-- Independent coordinate description of the actual subcube.
def fixedAgreement {I : Type*} (x y z : I→Bool) : Prop :=
  ∀ i, x i=y i → z i=x i
abbrev Free {I : Type*} (x y : I→Bool) := {i : I // x i≠y i}

def intervalEquiv {I : Type*} (x y : I→Bool) :
    {z : I→Bool // fixedAgreement x y z} ≃ (Free x y → Bool) where
  toFun z i := z.val i.val
  invFun f := ⟨fun i => if h : x i≠y i then f ⟨i,h⟩ else x i,
    by intro i h; simp [h]⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    by_cases h : x i=y i
    · simp [h,z.property i h]
    · simp [h]
  right_inv f := by
    funext i
    simp [i.property]

theorem interval_card {I : Type*} [Fintype I] (x y : I→Bool) :
    Nat.card {z : I→Bool // fixedAgreement x y z}=2^Nat.card (Free x y) := by
  classical
  letI : Fintype (Free x y) := Fintype.ofFinite _
  letI : Fintype {z : I→Bool // fixedAgreement x y z} := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (intervalEquiv x y),Fintype.card_fun]
  simp

def cubeAdj {I : Type*} (x y : I→Bool) : Prop :=
  ∃ i, x i≠y i ∧ ∀ j, j≠i → x j=y j

theorem interval_adjacency {I : Type*} (x y : I→Bool)
    (u v : {z : I→Bool // fixedAgreement x y z}) :
    cubeAdj u.val v.val ↔ cubeAdj (intervalEquiv x y u) (intervalEquiv x y v) := by
  constructor
  · rintro ⟨i,hi,hrest⟩
    have hfree : x i≠y i := by
      intro h
      exact hi ((u.property i h).trans (v.property i h).symm)
    refine ⟨⟨i,hfree⟩,hi,?_⟩
    intro j hj
    apply hrest j.val
    intro h
    exact hj (Subtype.ext h)
  · rintro ⟨i,hi,hrest⟩
    refine ⟨i.val,hi,?_⟩
    intro j hj
    by_cases h : x j=y j
    · exact (u.property j h).trans (v.property j h).symm
    · exact hrest ⟨j,h⟩ (fun e => hj (congrArg Subtype.val e))

-- Choice of the cellular realization is explicit.
def cofaceCount (d k : Nat) : Nat := d-(k-1)
theorem coface_formula (d k : Nat) (hk : 1≤k) (hd : k≤d) :
    cofaceCount d k=d-k+1 := by unfold cofaceCount; omega
theorem two_cofaces_iff (d k : Nat) (hk : 1≤k) (hd : k≤d) :
    cofaceCount d k=2 ↔ d=k+1 := by rw [coface_formula d k hk hd]; omega
theorem even_cofaces_iff (d k : Nat) (hk : 1≤k) (hd : k≤d) :
    cofaceCount d k%2=0 ↔ (d-k)%2=1 := by rw [coface_formula d k hk hd]; omega

theorem alternative_ranks :
    cofaceCount 2 1=2 ∧ cofaceCount 4 3=2 ∧ cofaceCount 5 4=2 ∧ cofaceCount 5 2%2=0 := by decide

theorem free_extensions {d : Nat} (s : Finset (Fin d)) :
    (Finset.univ \ s).card = d-s.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s),Finset.card_univ,Fintype.card_fin]

-- Cellular numerical recurrence: homological identification requires a
-- separate proof of exactness of the augmented cubical chain complex.
def bettiCount : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, 0 => 2*bettiCount d 0+1
  | d+1, k+1 => 2*bettiCount d (k+1)+bettiCount d k

theorem beta_zero_rank (d k : Nat) : bettiCount d k=0 ↔ d≤k := by
  induction d generalizing k with
  | zero => simp [bettiCount]
  | succ d ih =>
    cases k with
    | zero => simp [bettiCount]
    | succ k =>
      simp only [bettiCount]
      constructor
      · intro h
        have e : bettiCount d k=0 := by omega
        have g := (ih k).mp e
        omega
      · intro h
        rw [(ih k).mpr (by omega),(ih (k+1)).mpr (by omega)]

theorem beta_one_rank (d k : Nat) : bettiCount d k=1 ↔ d=k+1 := by
  induction d generalizing k with
  | zero => simp [bettiCount]
  | succ d ih =>
    cases k with
    | zero =>
      simp only [bettiCount]
      have h := beta_zero_rank d 0
      omega
    | succ k =>
      simp only [bettiCount]
      constructor
      · intro h
        have e : bettiCount d k=1 := by omega
        have g := (ih k).mp e
        omega
      · intro h
        rw [(beta_zero_rank d (k+1)).mpr (by omega),(ih k).mpr (by omega)]

theorem beta0 (d : Nat) : bettiCount d 0+1=2^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [bettiCount,pow_succ]
    omega

theorem beta_face0 (d : Nat) : bettiCount d 0+1=faceCount d 0 := by
  rw [beta0,ROVGRID.Vessels.faces_closed_formula,ROVGRID.Vessels.binom_zero,Nat.sub_zero,one_mul]

theorem beta_euler (d k : Nat) :
    bettiCount d (k+1)+bettiCount d k=faceCount d (k+1) := by
  induction d generalizing k with
  | zero => simp [bettiCount,faceCount]
  | succ d ih =>
    cases k with
    | zero =>
      have e := ih 0
      have f := beta_face0 d
      simp only [bettiCount,faceCount]
      omega
    | succ k =>
      have e := ih k
      have f := ih (k+1)
      simp only [bettiCount,faceCount]
      omega

theorem beta_next_diagonal (k : Nat) : bettiCount (k+2) k=2*k+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 2*bettiCount (k+2) (k+1)+bettiCount (k+2) k=2*(k+1)+3
    rw [(beta_one_rank (k+2) (k+1)).mpr (by omega),ih]
    omega

-- Closed formulas are shifted to avoid negative exponents in Nat.
theorem beta1_shift (n : Nat) : bettiCount (n+2) 1=2^(n+1)*n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2*bettiCount (n+2) 1+bettiCount (n+2) 0=2^(n+2)*(n+1)+1
    rw [ih]
    calc
      2*(2^(n+1)*n+1)+bettiCount (n+2) 0 =
          2^(n+2)*n+(bettiCount (n+2) 0+1)+1 := by rw [pow_succ 2 (n+1)]; ring
      _ = 2^(n+2)*(n+1)+1 := by rw [beta0]; ring

theorem beta2_shift (n : Nat) :
    bettiCount (n+3) 2+1=2^n*(n^2+n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2*bettiCount (n+3) 2+bettiCount (n+3) 1+1=
      2^(n+1)*((n+1)^2+(n+1)+2)
    have h1 := beta1_shift (n+1)
    change bettiCount (n+3) 1=2^(n+2)*(n+1)+1 at h1
    rw [h1]
    calc
      2*bettiCount (n+3) 2+(2^(n+2)*(n+1)+1)+1 =
          2*(bettiCount (n+3) 2+1)+2^(n+2)*(n+1) := by ring
      _ = 2^(n+1)*((n+1)^2+(n+1)+2) := by
        rw [ih]
        simp only [pow_succ]
        ring

theorem beta2_growth (n : Nat) :
    bettiCount (n+4) 2=bettiCount (n+3) 2+2^n*(n+3)*(n+2) := by
  have h1 := beta2_shift n
  have h2 := beta2_shift (n+1)
  change bettiCount (n+4) 2+1=2^(n+1)*((n+1)^2+(n+1)+2) at h2
  have e : 2^(n+1)*((n+1)^2+(n+1)+2)=
      2^n*(n^2+n+2)+2^n*(n+3)*(n+2) := by rw [pow_succ]; ring
  have he : bettiCount (n+4) 2+1=(bettiCount (n+3) 2+2^n*(n+3)*(n+2))+1 := by
    calc
      _ = 2^(n+1)*((n+1)^2+(n+1)+2) := h2
      _ = 2^n*(n^2+n+2)+2^n*(n+3)*(n+2) := e
      _ = _ := by rw [← h1]; ac_rfl
  exact Nat.add_right_cancel he

theorem beta2_values :
    [bettiCount 2 2,bettiCount 3 2,bettiCount 4 2,bettiCount 5 2,
     bettiCount 6 2,bettiCount 7 2,bettiCount 8 2]=[0,1,7,31,111,351,1023] := by decide

-- Information recovery from a family of coordinate projections.
def Covers {I : Type*} (P : Set (Set I)) : Prop := ∀ i, ∃ s∈P, i∈s
def SameReadout {I : Type*} {X : I→Type*} (P : Set (Set I))
    (x y : ∀ i, X i) : Prop := ∀ s∈P, ∀ i∈s, x i=y i

theorem recovery_iff {I : Type*} {X : I→Type*} (P : Set (Set I))
    (a b : ∀ i, X i) (different : ∀ i, a i≠b i) :
    (∀ x y : ∀ i, X i, SameReadout P x y → x=y) ↔ Covers P := by
  classical
  constructor
  · intro h i
    by_contra hn
    let y : ∀ j, X j := fun j => if j=i then b j else a j
    have same : SameReadout P a y := by
      intro s hs j hj
      have hji : j≠i := by
        intro he
        subst j
        exact hn ⟨s,hs,hj⟩
      simp [y,hji]
    have he := congrFun (h a y same) i
    exact different i (by simpa [y] using he)
  · intro h x y same
    funext i
    obtain ⟨s,hs,hi⟩ := h i
    exact same s hs i hi

def carriers {I : Type*} [DecidableEq I] (P : Finset (Finset I)) (i : I) :=
  P.filter (fun s => i∈s)
def finiteCovers {I : Type*} (P : Finset (Finset I)) : Prop := ∀ i, ∃ s∈P, i∈s

theorem deletion_suffices {I : Type*} [DecidableEq I]
    (P D : Finset (Finset I)) (r : Nat) (hr : D.card≤r)
    (h : ∀ i, r<(carriers P i).card) : finiteCovers (P\D) := by
  intro i
  by_contra hn
  have sub : carriers P i ⊆ D := by
    intro s hs
    have hmem := Finset.mem_filter.mp hs
    by_contra hd
    exact hn ⟨s,Finset.mem_sdiff.mpr ⟨hmem.1,hd⟩,hmem.2⟩
  have hh := Finset.card_le_card sub
  have hi := h i
  omega

theorem delete_carriers_breaks {I : Type*} [DecidableEq I]
    (P : Finset (Finset I)) (i : I) : ¬ finiteCovers (P \ carriers P i) := by
  intro h
  obtain ⟨s,hs,hi⟩ := h i
  have e := Finset.mem_sdiff.mp hs
  exact e.2 (Finset.mem_filter.mpr ⟨e.1,hi⟩)

theorem exact_erasure_criterion {I : Type*} [DecidableEq I]
    (P : Finset (Finset I)) (r : Nat) :
    (∀ D : Finset (Finset I), D.card≤r → finiteCovers (P\D)) ↔
      (∀ i, r<(carriers P i).card) := by
  constructor
  · intro h i
    by_contra hn
    exact delete_carriers_breaks P i (h (carriers P i) (by omega))
  · intro h D hr
    exact deletion_suffices P D r hr h

-- Double counting identity; d,k counts are explicit inputs here.
theorem redundancy (d k M L : Int) (h : k*M=d*L) :
    k*M-d=d*(L-1) := by linarith
theorem pair_erasure_iff (d : Int) (hd : 2≤d) :
    (d-2=1 ↔ d=3) ∧ (d*(d-2)=d ↔ d=3) := by
  refine ⟨by omega,?_⟩
  constructor
  · intro h
    have e : d*(d-3)=0 := by linarith
    rcases mul_eq_zero.mp e with e|e <;> omega
  · rintro rfl
    norm_num

-- A cyclic adjacent pair family is a countermodel to numerical selection.
def cycleNext (d : Nat) (i : Fin d) : Nat := (i.val+1)%d
theorem cycle_counts (d : Int) (_hd : 3≤d) : 2*d-d=d := by ring

-- Concrete non-fully-symmetric countermodel, with actual deletion coverage.
def cycle4Family : Finset (Finset (Fin 4)) :=
  {{0,1},{1,2},{2,3},{3,0}}
theorem cycle4_carriers : ∀ i : Fin 4, (carriers cycle4Family i).card=2 := by
  decide +kernel
theorem cycle4_size : cycle4Family.card=4 := by decide +kernel
theorem cycle4_survives (D : Finset (Finset (Fin 4))) (h : D.card≤1) :
    finiteCovers (cycle4Family\D) :=
  deletion_suffices cycle4Family D 1 h (fun i => by rw [cycle4_carriers] <;> decide)

-- The complete k-subset family and its actual coordinate carriers.
def allProjections (d k : Nat) : Finset (Finset (Fin d)) :=
  (Finset.univ : Finset (Fin d)).powersetCard k
theorem projection_count (d k : Nat) :
    (allProjections d k).card=Nat.choose d k := by
  simp [allProjections,Finset.card_powersetCard]

theorem carrier_count (d k : Nat) (hk : 1≤k) (i : Fin d) :
    (carriers (allProjections d k) i).card=Nat.choose (d-1) (k-1) := by
  classical
  let P := ((Finset.univ : Finset (Fin d)).erase i).powersetCard (k-1)
  have eq : carriers (allProjections d k) i=P.image (insert i) := by
    ext s
    constructor
    · intro hs
      have hmem := Finset.mem_filter.mp hs
      have hc := Finset.mem_powersetCard.mp hmem.1
      refine Finset.mem_image.mpr ⟨s.erase i, ?_, Finset.insert_erase hmem.2⟩
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,?_⟩
      · intro j hj
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ j⟩
      · rw [Finset.card_erase_of_mem hmem.2,hc.2]
    · intro hs
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      have hc := Finset.mem_powersetCard.mp ht
      have hi : i∉t := fun e => (Finset.mem_erase.mp (hc.1 e)).1 rfl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hi,hc.2]
      omega
  rw [eq]
  have hinj : Set.InjOn (insert i : Finset (Fin d) → Finset (Fin d)) (↑P) := by
    intro s hs t ht h
    have hs' := (Finset.mem_powersetCard.mp (show s∈P from hs)).1
    have ht' := (Finset.mem_powersetCard.mp (show t∈P from ht)).1
    have hsi : i∉s := fun e => (Finset.mem_erase.mp (hs' e)).1 rfl
    have hti : i∉t := fun e => (Finset.mem_erase.mp (ht' e)).1 rfl
    have he := congrArg (fun u : Finset (Fin d) => u.erase i) h
    simpa [hsi,hti] using he
  rw [Finset.card_image_iff.mpr hinj]
  dsimp [P]
  rw [Finset.card_powersetCard,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin]

theorem complete_projection_erasure (d k r : Nat) (hd : 0<d) (hk : 1≤k) :
    (∀ D : Finset (Finset (Fin d)), D.card≤r →
      finiteCovers (allProjections d k\D)) ↔ r<Nat.choose (d-1) (k-1) := by
  rw [exact_erasure_criterion]
  constructor
  · intro h
    have e := h ⟨0,hd⟩
    rwa [carrier_count d k hk] at e
  · intro h i
    rwa [carrier_count d k hk]

-- Section 7 is already a theorem in the verified Connect module.
theorem triangular_chart_selection (d : Nat) (hd : 3≤d) :
    Generation.faithful d ↔ d=3 := Generation.geometry d hd

theorem pair_rank_selection (d r : Nat) (hd : 2≤d) (hr : 2*r=d*(d-1)) :
    r=d ↔ d=3 := by
  have hs := sphereTwo d
  have e : r=sphere d 2 := by omega
  have h := pair_solutions d 2 hd (by decide)
  simp [nOne,nTwo] at h
  rw [e]
  omega

theorem edge_face_balance (d : Nat) (hd : 2≤d) :
    faceCount d 1=2*faceCount d 2 ↔ d=3 := by
  have hp : 0<(2:Nat)^(d-2) := by positivity
  have hpow : (2:Nat)^(d-1)=2^(d-2)*2 := by
    rw [show d-1=d-2+1 by omega,pow_succ]
  have he : faceCount d 1=d*(2*2^(d-2)) := by
    rw [ROVGRID.Vessels.faces_closed_formula,← sphere_binom,sphereOne,hpow]
    ring
  have hf : 2*faceCount d 2=sphere d 2*(2*2^(d-2)) := by
    rw [ROVGRID.Vessels.faces_closed_formula,← sphere_binom]
    ring
  rw [he,hf]
  have h := pair_rank_selection d (sphere d 2) hd (sphereTwo d)
  constructor
  · intro e
    have hmul : 0<2*2^(d-2) := Nat.mul_pos (by decide) hp
    exact h.mp (Nat.eq_of_mul_eq_mul_right hmul e).symm
  · intro e
    rw [h.mpr e]

-- Abstract linear-map scaling obstruction, independent of dimension.
theorem scaling_obstruction {U W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] (f : U →ₗ[ℝ] W)
    (h : ∀ x, f ((2:ℝ) • x)=(4:ℝ) • f x) : f=0 := by
  ext x
  have he := h x
  rw [map_smul] at he
  have hz : ((4:ℝ)-2) • f x=0 := by rw [sub_smul,← he,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)


theorem sphere_choose (d k : Nat) : sphere d k=Nat.choose d k := by
  induction d generalizing k with
  | zero => cases k <;> simp [sphere,Nat.choose]
  | succ d ih =>
    cases k <;> simp [sphere,ih,Nat.choose_succ_succ,Nat.add_comm]

-- Direct use of the pinned Mathlib exterior-power basis theorem.
theorem exterior_square_iso {U : Type*} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (hd : 0<Module.finrank ℝ U) :
    Nonempty (U ≃ₗ[ℝ] (⋀[ℝ]^2 U)) ↔ Module.finrank ℝ U=3 := by
  rw [FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq,exteriorPower.finrank_eq]
  let d := Module.finrank ℝ U
  change d=Nat.choose d 2 ↔ d=3
  by_cases h2 : 2≤d
  · rw [← sphere_choose]
    have h := pair_rank_selection d (sphere d 2) h2 (sphereTwo d)
    exact ⟨fun e => h.mp e.symm,fun e => (h.mpr e).symm⟩
  · have h1 : d=1 := by change 0<d at hd; omega
    rw [h1]
    decide

theorem exterior_scalar_two {U : Type*} [AddCommGroup U] [Module ℝ U] :
    exteriorPower.map 2 ((2:ℝ) • (LinearMap.id : U →ₗ[ℝ] U)) =
      (4:ℝ) • (LinearMap.id : (⋀[ℝ]^2 U) →ₗ[ℝ] (⋀[ℝ]^2 U)) := by
  apply exteriorPower.linearMap_ext
  apply DFunLike.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,exteriorPower.map_apply_ιMulti,
    LinearMap.smul_apply,LinearMap.id_coe,id_eq]
  change exteriorPower.ιMulti ℝ 2 (fun i => (2:ℝ) • v i) =
    (4:ℝ) • exteriorPower.ιMulti ℝ 2 v
  calc
    _ = (∏ i : Fin 2, (2:ℝ)) • exteriorPower.ιMulti ℝ 2 v :=
      (exteriorPower.ιMulti ℝ 2).map_smul_univ (fun _ => (2:ℝ)) v
    _ = _ := by norm_num [Fin.prod_univ_succ]

theorem exterior_not_natural {U : Type*} [AddCommGroup U] [Module ℝ U]
    (f : U →ₗ[ℝ] (⋀[ℝ]^2 U))
    (h : ∀ (e : U ≃ₗ[ℝ] U) x, f (e x)=exteriorPower.map 2 e.toLinearMap (f x)) :
    f=0 := by
  apply scaling_obstruction f
  intro x
  let e : U ≃ₗ[ℝ] U :=
    { toLinearMap := (2:ℝ) • LinearMap.id
      invFun := fun y => (1/2:ℝ) • y
      left_inv := by
        intro y
        change (1/2:ℝ) • ((2:ℝ) • y)=y
        rw [smul_smul]
        norm_num
      right_inv := by
        intro y
        change (2:ℝ) • ((1/2:ℝ) • y)=y
        rw [smul_smul]
        norm_num }
  have he := h e x
  change f ((2:ℝ) • x)=exteriorPower.map 2
    ((2:ℝ) • (LinearMap.id : U →ₗ[ℝ] U)) (f x) at he
  rw [exterior_scalar_two] at he
  simpa using he

-- Concrete K4 basis dictionary: edges 01,02,03,12,13,23.
-- A 3-edge set on 4 vertices is a spanning tree iff it is not a triangle.
def oppositeEdge (i : Fin 6) : Fin 6 := ⟨5-i.val,by omega⟩
def k4Basis (s : Fin 6→Bool) : Prop :=
  (∑ i : Fin 6, if s i then (1:Nat) else 0)=3 ∧
  ¬ (s 0=true ∧ s 1=true ∧ s 3=true) ∧
  ¬ (s 0=true ∧ s 2=true ∧ s 4=true) ∧
  ¬ (s 1=true ∧ s 2=true ∧ s 5=true) ∧
  ¬ (s 3=true ∧ s 4=true ∧ s 5=true)
def k4Dual (s : Fin 6→Bool) : Prop := k4Basis (fun i => !(s i))
theorem opposite_involution (i : Fin 6) : oppositeEdge (oppositeEdge i)=i := by
  apply Fin.ext
  simp [oppositeEdge]
  omega
theorem k4_basis_duality : ∀ s : Fin 6→Bool,
    k4Basis s ↔ k4Dual (fun i => s (oppositeEdge i)) := by
  unfold k4Dual k4Basis
  decide +kernel

-- Final independent balance and address construction. 888 is a conclusion.
theorem joint_growth_dimension (A m I B : Int) (d q : Nat)
    (hA : 0 < A) (hm : 0 < m) (hd : 2≤d) (hq : 2≤q)
    (hB : B=m*A) (hI : 2*(I-1)=m*A*(A-1))
    (hg : I-1=B) (hr : nOne d q=nTwo d q ∧ nMax d q=1) :
    A=3 ∧ d=3 ∧ q=2 := by
  have ha := (ROVGRID.Vessels.sector_balance_unique A m I hA hm hI).mp (hg.trans hB)
  exact ⟨ha,(joint_dimension_binary d q hd hq).mp hr⟩

theorem selected_address (A m I B : Int) (d q : Nat)
    (hA : 0 < A) (hm : 0 < m) (hd : 2≤d) (hq : 2≤q)
    (hB : B=m*A) (hI : 2*(I-1)=m*A*(A-1))
    (hg : I-1=B) (hr : nOne d q=nTwo d q ∧ nMax d q=1) :
    A=3 ∧ q^d=8 ∧
    faceCount d 0=8 ∧ faceCount d 1=12 ∧ faceCount d 2=6 ∧
    (ROVGRID.DynamicCuboidClosure.skeleton 0).card *
      (ROVGRID.DynamicCuboidClosure.skeleton 1).card *
      (ROVGRID.DynamicCuboidClosure.skeleton 2).card = 4160 ∧
    (ROVGRID.DynamicCuboidClosure.skeleton 0).card *
      (ROVGRID.DynamicCuboidClosure.skeleton 1).card +
    (ROVGRID.DynamicCuboidClosure.skeleton 0).card *
      (ROVGRID.DynamicCuboidClosure.skeleton 2).card +
    (ROVGRID.DynamicCuboidClosure.skeleton 1).card *
      (ROVGRID.DynamicCuboidClosure.skeleton 2).card = 888 := by
  obtain ⟨ha,rfl,rfl⟩ := joint_growth_dimension A m I B d q hA hm hd hq hB hI hg hr
  exact ⟨ha,by decide,by decide,by decide,by decide,
    ROVGRID.DynamicCuboidClosure.complete_address_counts⟩

theorem numerical_equivalence (d : Nat) (hd : 2≤d) :
    (nOne d 2=nTwo d 2 ↔ d=3) ∧
    (cofaceCount d 2=2 ↔ d=3) ∧
    (bettiCount d 2=1 ↔ d=3) ∧
    ((d:Int)-2=1 ↔ d=3) := by
  refine ⟨?_,two_cofaces_iff d 2 (by decide) hd,beta_one_rank d 2,?_⟩
  · have h := pair_solutions d 2 hd (by decide)
    simpa using h
  · omega

theorem countermodels : nOne 2 3=nTwo 2 3 ∧ nMax 2 3≠1 ∧
    nMax 4 2=1 ∧ nOne 4 2≠nTwo 4 2 ∧ bettiCount 4 2≠1 := by decide

#print axioms joint_dimension_binary
#print axioms permutation_invariant
#print axioms interval_length
#print axioms interval_nodup
#print axioms interval_card
#print axioms interval_membership
#print axioms interval_adjacency
#print axioms free_extensions
#print axioms beta_euler
#print axioms beta_one_rank
#print axioms beta_next_diagonal
#print axioms beta2_shift
#print axioms beta2_growth
#print axioms edge_face_balance
#print axioms recovery_iff
#print axioms exact_erasure_criterion
#print axioms carrier_count
#print axioms complete_projection_erasure
#print axioms cycle4_survives
#print axioms pair_rank_selection
#print axioms scaling_obstruction
#print axioms exterior_square_iso
#print axioms exterior_scalar_two
#print axioms exterior_not_natural
#print axioms k4_basis_duality
#print axioms selected_address
#print axioms numerical_equivalence
end ROVGRID.InternalDimension
