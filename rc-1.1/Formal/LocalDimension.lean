import Lean
namespace ROVGRID.LocalDimension

-- Each coordinate has its own alphabet size. No uniformity premise.
def oppositionCount : List Nat → Nat
  | [] => 1
  | q :: qs => (q - 1) * oppositionCount qs

def admissible (qs : List Nat) : Prop := ∀ q ∈ qs, 2 ≤ q

theorem oppositionPositive (qs : List Nat) (h : admissible qs) :
    0 < oppositionCount qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have hq := h q (by simp)
    have ht : admissible qs := by
      intro a ha
      exact h a (by simp [ha])
    exact Nat.mul_pos (by omega) (ih ht)

theorem uniqueOpposition (qs : List Nat) (h : admissible qs) :
    oppositionCount qs = 1 ↔ ∀ q ∈ qs, q = 2 := by
  induction qs with
  | nil => simp [oppositionCount]
  | cons q qs ih =>
    have hq := h q (by simp)
    have ht : admissible qs := by
      intro a ha
      exact h a (by simp [ha])
    have hp := oppositionPositive qs ht
    simp only [oppositionCount, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro he
      have h1 : q - 1 = 1 := by
        by_cases hh : q - 1 = 1
        · exact hh
        · have h2 : 2 ≤ q - 1 := by omega
          have hh2 := Nat.mul_le_mul h2 (show 1 ≤ oppositionCount qs by omega)
          simp at hh2
          omega
      have h2 : oppositionCount qs = 1 := by simpa [h1] using he
      exact ⟨by omega, (ih ht).mp h2⟩
    · rintro ⟨rfl, he⟩
      simp [(ih ht).mpr he]

-- Actual finite-state words, with coordinate-dependent alphabet widths.
def valid : List Nat → List Nat → Prop
  | [], [] => True
  | q :: qs, x :: xs => x < q ∧ valid qs xs
  | _, _ => False

-- Enumerate the actual complete opposites, excluding the given symbol.
def opposites : List Nat → List Nat → List (List Nat)
  | [], [] => [[]]
  | q :: qs, y :: ys =>
      ((List.range q).erase y).flatMap (fun x => (opposites qs ys).map (x :: ·))
  | _, _ => []

def fullyOpposed : List Nat → List Nat → Prop
  | [], [] => True
  | x :: xs, y :: ys => x ≠ y ∧ fullyOpposed xs ys
  | _, _ => False

theorem sumConstant (l : List α) (k : Nat) :
    (l.map (fun _ => k)).sum = l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem oppositeEnumerationCount (qs ys : List Nat) (hy : valid qs ys) :
    (opposites qs ys).length = oppositionCount qs := by
  induction qs generalizing ys with
  | nil => cases ys <;> simp [valid, opposites, oppositionCount] at *
  | cons q qs ih =>
    cases ys with
    | nil => simp [valid] at hy
    | cons y ys =>
      simp [valid] at hy
      simp only [opposites, oppositionCount, List.length_flatMap, List.length_map]
      rw [sumConstant, List.length_erase_of_mem (List.mem_range.mpr hy.1),
          List.length_range, ih ys hy.2]

theorem oppositeEnumerationMembership (qs ys xs : List Nat) :
    xs ∈ opposites qs ys ↔ valid qs xs ∧ fullyOpposed xs ys := by
  induction qs generalizing ys xs with
  | nil => cases ys <;> cases xs <;> simp [opposites, valid, fullyOpposed]
  | cons q qs ih =>
    cases ys with
    | nil => cases xs <;> simp [opposites, valid, fullyOpposed]
    | cons y ys =>
      cases xs with
      | nil => simp [opposites, valid, fullyOpposed, List.mem_flatMap, List.mem_map]
      | cons x xs =>
        simp only [opposites, List.mem_flatMap, List.mem_map, List.cons.injEq,
          valid, fullyOpposed]
        constructor
        · rintro ⟨a, ha, b, hb, rfl, rfl⟩
          have hne : a ≠ y := by
            intro h
            subst a
            exact List.nodup_range.not_mem_erase ha
          have ht := (ih ys b).mp hb
          exact ⟨⟨List.mem_range.mp (List.mem_of_mem_erase ha), ht.1⟩, hne, ht.2⟩
        · rintro ⟨⟨hx,hv⟩,hne,ho⟩
          exact ⟨x, (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr hx),
            xs, (ih ys xs).mpr ⟨hv,ho⟩, rfl,rfl⟩

theorem oppositeEnumerationNodup (qs ys : List Nat) :
    (opposites qs ys).Nodup := by
  induction qs generalizing ys with
  | nil => cases ys <;> simp [opposites]
  | cons q qs ih =>
    cases ys with
    | nil => simp [opposites]
    | cons y ys =>
      rw [opposites]
      change List.Pairwise (· ≠ ·) _
      rw [List.pairwise_flatMap]
      constructor
      · intro a ha
        rw [List.pairwise_map]
        have hp := ih ys
        change List.Pairwise (· ≠ ·) _ at hp
        exact List.Pairwise.imp (fun hn he => hn (List.cons.inj he).2) hp
      · have h := List.nodup_range.erase (l := List.range q) y
        change List.Pairwise (· ≠ ·) _ at h
        apply List.Pairwise.imp (fun hne => ?_) h
        intro x hx y hy he
        rw [List.mem_map] at hx hy
        rcases hx with ⟨u,hu,rfl⟩
        rcases hy with ⟨v,hv,rfl⟩
        exact hne (List.cons.inj he).1

theorem actualUniqueOpposition (qs ys : List Nat) (ha : admissible qs)
    (hy : valid qs ys) :
    (opposites qs ys).length = 1 ↔ ∀ q ∈ qs, q = 2 := by
  rw [oppositeEnumerationCount qs ys hy]
  exact uniqueOpposition qs ha

def complement : List Bool → List Bool := List.map Bool.not

def hamming : List Bool → List Bool → Nat
  | a :: as, b :: bs => (if a = b then 0 else 1) + hamming as bs
  | _, _ => 0

theorem hammingComplement (x y : List Bool) (h : x.length = y.length) :
    hamming x y + hamming x (complement y) = x.length := by
  induction x generalizing y with
  | nil => simp [hamming]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have ht : xs.length = ys.length := by simpa using h
      have hh := ih ys ht
      cases a <;> cases b <;> simp [hamming, complement] at * <;> omega

theorem complementaryDistance (x y : List Bool) (h : x.length = y.length) :
    hamming x (complement y) = x.length - hamming x y := by
  have hh := hammingComplement x y h
  omega

theorem localSelectsThree (x y : List Bool) (h : x.length = y.length)
    (h1 : hamming x y = 1) (h2 : hamming x (complement y) = 2) :
    x.length = 3 := by
  have hh := hammingComplement x y h
  omega

def bits (x : List Nat) : List Bool := x.map (fun a => a != 0)
def unbits (x : List Bool) : List Nat := x.map (fun a => if a then 1 else 0)

theorem validLength (qs xs : List Nat) (h : valid qs xs) :
    xs.length = qs.length := by
  induction qs generalizing xs with
  | nil => cases xs <;> simp [valid] at *
  | cons q qs ih =>
    cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      simp [valid] at h
      simp [ih xs h.2]

theorem binaryReconstruction (qs xs : List Nat) (h : valid qs xs)
    (hb : ∀ q ∈ qs, q = 2) : unbits (bits xs) = xs := by
  induction qs generalizing xs with
  | nil => cases xs <;> simp [valid, bits, unbits] at *
  | cons q qs ih =>
    cases xs with
    | nil => simp [valid] at h
    | cons x xs =>
      have hq := hb q (by simp)
      have ht : ∀ q ∈ qs, q = 2 := by
        intro a ha
        exact hb a (by simp [ha])
      simp [valid] at h
      have hr := ih xs h.2 ht
      have hx : x = 0 ∨ x = 1 := by omega
      rcases hx with rfl | rfl <;> simp [bits, unbits] at hr ⊢ <;> exact hr

theorem minimalLocalSelection (qs xs ys : List Nat)
    (ha : admissible qs) (ho : oppositionCount qs = 1)
    (hx : valid qs xs) (hy : valid qs ys)
    (h1 : hamming (bits xs) (bits ys) = 1)
    (h2 : hamming (bits xs) (complement (bits ys)) = 2) :
    (∀ q ∈ qs, q = 2) ∧ qs.length = 3 := by
  have hxl := validLength qs xs hx
  have hyl := validLength qs ys hy
  have hl : (bits xs).length = (bits ys).length := by simp [bits, hxl, hyl]
  have hh := localSelectsThree (bits xs) (bits ys) hl h1 h2
  exact ⟨(uniqueOpposition qs ha).mp ho, by simpa [bits, hxl] using hh⟩

def complementWord (ys : List Nat) : List Nat := unbits (complement (bits ys))

theorem complementIsOpposed (qs ys : List Nat) (hy : valid qs ys)
    (hb : ∀ q ∈ qs, q = 2) :
    valid qs (complementWord ys) ∧ fullyOpposed (complementWord ys) ys := by
  induction qs generalizing ys with
  | nil => cases ys <;> simp [valid, fullyOpposed, complementWord, bits, complement, unbits] at *
  | cons q qs ih =>
    cases ys with
    | nil => simp [valid] at hy
    | cons y ys =>
      have hq := hb q (by simp)
      have ht : ∀ q ∈ qs, q = 2 := by
        intro a ha
        exact hb a (by simp [ha])
      simp [valid] at hy
      have hr := ih ys hy.2 ht
      have hy0 : y = 0 ∨ y = 1 := by omega
      rcases hy0 with rfl | rfl <;>
        simp [complementWord, complement, bits, unbits, fullyOpposed, valid, hq] at hr ⊢ <;>
        exact hr

theorem uniqueOppositeIsComplement (qs ys : List Nat) (ha : admissible qs)
    (hy : valid qs ys) (ho : (opposites qs ys).length = 1) :
    opposites qs ys = [complementWord ys] := by
  have hb := (actualUniqueOpposition qs ys ha hy).mp ho
  have hm := (oppositeEnumerationMembership qs ys (complementWord ys)).mpr
    (complementIsOpposed qs ys hy hb)
  cases h : opposites qs ys with
  | nil => simp [h] at ho
  | cons a as =>
    rw [h] at ho hm
    have ht : as.length = 0 := by simpa using ho
    have hnil := List.length_eq_zero_iff.mp ht
    subst as
    simp at hm
    rw [hm]

theorem bitsUnbits (xs : List Bool) : bits (unbits xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp [bits, unbits] at ih ⊢ <;> exact ih

def natDistance : List Nat → List Nat → Nat
  | x::xs, y::ys => (if x = y then 0 else 1) + natDistance xs ys
  | _, _ => 0

theorem distanceUnbits (xs ys : List Bool) :
    natDistance (unbits xs) (unbits ys) = hamming xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => rfl
    | cons b ys =>
      have ht := ih ys
      cases a <;> cases b <;> simp [natDistance, hamming, unbits] at ht ⊢ <;> exact ht

theorem actualComplementDistance (qs xs ys : List Nat) (ha : admissible qs)
    (hx : valid qs xs) (hy : valid qs ys) (ho : (opposites qs ys).length = 1) :
    natDistance xs ys + natDistance xs (complementWord ys) = qs.length := by
  have hb := (actualUniqueOpposition qs ys ha hy).mp ho
  have hrx := binaryReconstruction qs xs hx hb
  have hry := binaryReconstruction qs ys hy hb
  have hxl := validLength qs xs hx
  have hyl := validLength qs ys hy
  have he : (bits xs).length = (bits ys).length := by simp [bits, hxl, hyl]
  have hd := hammingComplement (bits xs) (bits ys) he
  have h1 := distanceUnbits (bits xs) (bits ys)
  rw [hrx, hry] at h1
  have h2 := distanceUnbits (bits xs) (complement (bits ys))
  rw [hrx] at h2
  change natDistance xs (complementWord ys) = _ at h2
  rw [h1, h2, hd]
  simp [bits, hxl]

theorem actualMinimalLocalSelection (qs xs ys : List Nat) (ha : admissible qs)
    (hx : valid qs xs) (hy : valid qs ys) (ho : (opposites qs ys).length = 1)
    (h1 : natDistance xs ys = 1) (h2 : natDistance xs (complementWord ys) = 2) :
    (∀ q ∈ qs, q = 2) ∧ qs.length = 3 := by
  have h := actualComplementDistance qs xs ys ha hx hy ho
  exact ⟨(actualUniqueOpposition qs ys ha hy).mp ho, by omega⟩

-- Enumerate binary states and ordered relations constructively.
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

theorem wordCount (d : Nat) : (words d).length = 2^d := by
  induction d with
  | zero => decide
  | succ d ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

-- A sphere count is derived from actual enumeration, not assumed.
def sphere : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | d+1, 0 => sphere d 0
  | d+1, k+1 => sphere d (k+1) + sphere d k

theorem sphereZero (d : Nat) : sphere d 0 = 1 := by
  induction d with
  | zero => decide
  | succ d ih => simpa [sphere] using ih

theorem sphereOne (d : Nat) : sphere d 1 = d := by
  induction d with
  | zero => decide
  | succ d ih => simp [sphere, ih, sphereZero]

theorem sphereTwo (d : Nat) : 2*sphere d 2 = d*(d-1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [sphere, sphereOne, Nat.mul_add, Nat.add_mul, Nat.add_sub_cancel]
    cases d with
    | zero => decide
    | succ d =>
      simp only [Nat.add_sub_cancel] at ih
      rw [ih]
      simp only [Nat.mul_add, Nat.add_mul]
      omega

theorem sphereEnumerated (d : Nat) (x : List Bool) (hx : x.length = d) (k : Nat) :
    ((words d).filter (fun y => hamming x y == k)).length = sphere d k := by
  induction d generalizing x k with
  | zero =>
    have he : x = [] := List.length_eq_zero_iff.mp hx
    subst x
    cases k <;> rfl
  | succ d ih =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      have hl : xs.length = d := by simpa using hx
      cases a <;> cases k <;>
        simp [words, sphere, List.filter_append, List.filter_map, Function.comp_def,
          hamming, Nat.one_add, ih xs hl] <;> omega

theorem wordsHaveLength (d : Nat) (x : List Bool) (hx : x ∈ words d) :
    x.length = d := by
  induction d generalizing x with
  | zero => simp [words] at hx; simp [hx]
  | succ d ih =>
    simp only [words,List.mem_append,List.mem_map] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩ <;> simp [ih y hy]

theorem wordsComplete (d : Nat) (xs : List Bool) :
    xs ∈ words d ↔ xs.length = d := by
  induction d generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ d ih =>
    cases xs with
    | nil => simp [words,List.mem_append,List.mem_map]
    | cons a xs =>
      cases a <;> simp [words,List.mem_append,List.mem_map,ih]

theorem wordsNodup (d : Nat) : (words d).Nodup := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [words,List.nodup_append]
    constructor
    · change List.Pairwise (· ≠ ·) _
      rw [List.pairwise_map]
      change List.Pairwise (· ≠ ·) _ at ih
      exact List.Pairwise.imp (fun hn he => hn (List.cons.inj he).2) ih
    · constructor
      · change List.Pairwise (· ≠ ·) _
        rw [List.pairwise_map]
        change List.Pairwise (· ≠ ·) _ at ih
        exact List.Pairwise.imp (fun hn he => hn (List.cons.inj he).2) ih
      · intro a ha b hb he
        rw [List.mem_map] at ha hb
        rcases ha with ⟨x,hx,rfl⟩
        rcases hb with ⟨y,hy,rfl⟩
        cases he

def orderedRelations (d k : Nat) : Nat :=
  ((words d).flatMap (fun x => (words d).filter (fun y => hamming x y == k))).length

theorem orderedRelationFormula (d k : Nat) :
    orderedRelations d k = 2^d * sphere d k := by
  unfold orderedRelations
  rw [List.length_flatMap]
  have hh : (words d).map (fun x => ((words d).filter (fun y => hamming x y == k)).length)
    = (words d).map (fun _ => sphere d k) := by
    apply List.map_congr_left
    intro x hx
    exact sphereEnumerated d x (wordsHaveLength d x hx) k
  rw [hh, sumConstant, wordCount]

theorem generalOrderedCounts (d : Nat) :
    orderedRelations d 1 = 2^d*d ∧ 2*orderedRelations d 2 = 2^d*(d*(d-1)) := by
  constructor
  · rw [orderedRelationFormula, sphereOne]
  · rw [orderedRelationFormula, ← Nat.mul_assoc, Nat.mul_comm 2 (2^d), Nat.mul_assoc, sphereTwo]

def undirectedRelations (d k : Nat) : Nat := orderedRelations d k / 2

theorem halfExact (d k : Nat) (hd : 0 < d) :
    2*undirectedRelations d k = orderedRelations d k := by
  cases d with
  | zero => omega
  | succ d =>
    unfold undirectedRelations
    rw [orderedRelationFormula, Nat.pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem selectedCounts :
    (words 3).length = 8 ∧ undirectedRelations 3 1 = 12 ∧
    undirectedRelations 3 2 = 12 ∧ undirectedRelations 3 3 = 4 ∧
    undirectedRelations 3 1 + undirectedRelations 3 2 + undirectedRelations 3 3 = 28 := by decide

-- Count unordered distinct state pairs directly, rather than assume halving.
def unorderedPairs : List α → List (α × α)
  | [] => []
  | a :: as => (as.map (fun b => (a,b))) ++ unorderedPairs as

def directRelation (d k : Nat) : Nat :=
    ((unorderedPairs (words d)).filter (fun (x,y) => hamming x y == k)).length

theorem selectedDirectCounts :
    (words 3).Nodup ∧ (unorderedPairs (words 3)).length = 28 ∧
    directRelation 3 1 = 12 ∧ directRelation 3 2 = 12 ∧ directRelation 3 3 = 4 ∧
    directRelation 3 0 = 0 := by decide

-- Orthogonal local balance requires both conditions: removing either admits alternatives.
theorem oppositionAloneCountermodel :
    (opposites [2,2,2,2] [0,0,0,0]).length = 1 ∧
    ([2,2,2,2] : List Nat).length ≠ 3 := by decide

theorem localWitnessExists :
    (opposites [2,2,2] [0,0,0]).length = 1 ∧
    natDistance [1,0,0] [0,0,0] = 1 ∧
    natDistance [1,0,0] (complementWord [0,0,0]) = 2 := by decide

-- Exact signed normalization, with denominators cleared.
def psi (x : Int) : Int := x * (x - 3)

theorem positiveBalance (x : Int) (hx : x > 0) : psi x = 0 ↔ x = 3 := by
  unfold psi
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h | h <;> omega
  · rintro rfl
    decide

theorem relationBalance (d N E R : Int) (_hN : 0 < N)
    (hE : 2*E = N*d) (hR : 4*R = N*d*(d-1)) :
    4*(R-E) = N * psi d := by
  simp only [psi, Int.mul_sub, ← Int.mul_assoc] at hR ⊢
  rw [Int.mul_comm (N*d) 3]
  omega

theorem normalizedActualRelations (d : Nat) (hd : 0 < d) :
    4*((undirectedRelations d 2 : Int)-(undirectedRelations d 1 : Int)) =
      (2^d : Int)*psi (d : Int) := by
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
  apply relationBalance _ _ _ _ (by exact Int.pow_pos (by decide))
  · omega
  · rw [← Int.mul_assoc] at hr
    omega

theorem sectorBalance (m A I B : Int)
    (hB : B = m*A) (hI : 2*(I-1) = m*A*(A-1)) :
    2*(I-1-B) = m*psi A := by
  subst B
  simp only [psi, Int.mul_sub, ← Int.mul_assoc] at hI ⊢
  rw [Int.mul_comm (m*A) 3, Int.mul_assoc 2 m A]
  omega

theorem jointBalance (A d : Int) (hA : 0 < A) (hd : 0 < d)
    (ha : psi A = 0) (hh : psi d = 0) : A = 3 ∧ d = 3 :=
  ⟨(positiveBalance A hA).mp ha, (positiveBalance d hd).mp hh⟩

theorem jointActualBalance (A m I B : Int) (d : Nat)
    (hA : 0 < A) (hm : 0 < m) (hd : 0 < d)
    (hB : B = m*A) (hI : 2*(I-1) = m*A*(A-1))
    (hBalance : I-1 = B) (hRelations : undirectedRelations d 2 = undirectedRelations d 1) :
    A = 3 ∧ d = 3 := by
  have h1 := sectorBalance m A I B hB hI
  rw [hBalance] at h1
  have ha : psi A = 0 := by
    have he : m * psi A = 0 := by omega
    rcases Int.mul_eq_zero.mp he with he | he <;> omega
  have h2 := normalizedActualRelations d hd
  rw [hRelations] at h2
  have hPos : 0 < (2^d : Int) := Int.pow_pos (by decide)
  have hh : psi (d:Int) = 0 := by
    have he : (2^d : Int) * psi (d:Int) = 0 := by omega
    rcases Int.mul_eq_zero.mp he with he | he <;> omega
  have hp := jointBalance A (d:Int) hA (by omega) ha hh
  exact ⟨hp.1, by omega⟩

-- Integral evaluated via polynomial antiderivative, using exact arithmetic.
-- No claim of a measure/integration-library theorem in this core module.
theorem antiderivativeValue (x : Int) : x*x - 3*x = psi x := by
  simp [psi, Int.mul_sub, Int.mul_comm]

-- Exact finite midpoint quadrature: sum of first n odd coefficients.
def oddSum : Nat → Int
  | 0 => 0
  | n+1 => oddSum n + (2*(n:Int)+1)

theorem oddSumSquare (n : Nat) : oddSum n = (n:Int)*(n:Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [oddSum, ih, Int.mul_add, Int.mul_comm]
    omega

-- Scaled numerator of a midpoint Riemann sum on [0,x] with n slices:
-- n² times the sum is x²*(sum of odds) - 3*x*n².
theorem exactMidpointQuadrature (x : Int) (n : Nat) :
    x*x*oddSum n - 3*x*((n:Int)*(n:Int)) = psi x*((n:Int)*(n:Int)) := by
  rw [oddSumSquare, ← antiderivativeValue, Int.sub_mul]

-- For x = p/q, q>0, divide both sides by q² n² (n>0).
theorem exactRationalMidpoint (p q : Int) (n : Nat) :
    p*p*oddSum n - 3*p*q*((n:Int)*(n:Int)) =
      (p*p-3*p*q)*((n:Int)*(n:Int)) := by
  rw [oddSumSquare, Int.sub_mul]

end ROVGRID.LocalDimension
