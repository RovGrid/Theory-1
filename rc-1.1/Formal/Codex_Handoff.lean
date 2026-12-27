import Std

/- Codex_Handoff | Amit Mike Rov / Codex | user supplied | ROVGRID.lean block in ROVGRID-GPT.txt | historical check supplied Lean.log; replayed with combined file if successful -/
section
/- Self-contained Lean 4.36.0. Natural numbers, F₀ = 0. No Mathlib required. -/
namespace ROVGRID.Delta

def pair (m : Nat) : Nat → Nat × Nat
  | 0 => (0, 1 % m)
  | n+1 => let p := pair m n; (p.2, (p.1 + p.2) % m)

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

theorem corresponds (m n : Nat) :
    pair m n = (fib n % m, fib (n+1) % m) := by
  induction n with
  | zero => simp [pair, fib]
  | succ n ih =>
    simp only [pair, ih, fib]
    exact Prod.ext rfl (Nat.add_mod (fib n) (fib (n+1)) m).symm

theorem periodic (m p : Nat) (h : pair m p = pair m 0) (n : Nat) :
    pair m (p+n) = pair m n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change pair m ((p+n)+1) = pair m (n+1)
    exact congrArg (fun z : Nat × Nat => (z.2, (z.1 + z.2) % m)) ih

theorem reduceIndex (m p : Nat) (hp : 0 < p) (h : pair m p = pair m 0)
    (n : Nat) : pair m n = pair m (n % p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < p
    · rw [Nat.mod_eq_of_lt hn]
    have e : n % p = (n-p) % p := by
      exact Nat.mod_eq_sub_mod (by omega)
    calc
      pair m n = pair m (p+(n-p)) := congrArg (pair m) (by omega)
      _ = pair m (n-p) := periodic m p h _
      _ = pair m ((n-p)%p) := ih _ (by omega)
      _ = pair m (n%p) := by rw [e]

def residues (m p : Nat) : List Nat :=
  ((List.range p).map fun i => (pair m i).1).eraseDups

theorem coverage (m p : Nat) (hp : 0 < p) (h : pair m p = pair m 0)
    (v : Nat) : v ∈ residues m p ↔ ∃ n, fib n % m = v := by
  simp only [residues, List.mem_eraseDups, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, by simpa only [corresponds] using hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i % p, Nat.mod_lt _ hp, by rw [← reduceIndex m p hp h i, corresponds]; exact hi⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem return90 : pair 90 120 = pair 90 0 := by decide +kernel
theorem first90 : ∀ i : Fin 119, pair 90 (i.val+1) ≠ pair 90 0 := by decide +kernel
theorem count90 : (residues 90 120).length = 55 := by decide +kernel
theorem distinct90 : (residues 90 120).Nodup := by decide +kernel
theorem window : (List.range 4).map (fun i => (pair 90 (23+i)).1) =
    [37,18,55,73] := by decide +kernel

def vertices (a : Nat) := 1 + 3*a*(a+1)
def edges (a : Nat) := 3*a*(3*a+1)
def faces (a : Nat) := 6*a^2

theorem hexCube (a : Nat) : vertices a + a^3 = (a+1)^3 := by
  unfold vertices
  grind
theorem hexEuler (a : Nat) : vertices a + faces a = edges a + 1 := by
  unfold vertices faces edges
  grind
theorem bindu :
    vertices 3 = 1 + 6^2 ∧ vertices 8 = 1 + 6^3 ∧
    (1:Nat)^3+2^3+3^3 = 6^2 ∧ (1+2+3:Nat)^3 = 6^3 ∧
    (vertices 3 - 1)^3 = (vertices 8 - 1)^2 := by decide

theorem digitPeriod :
    pair 10 60 = pair 10 0 ∧ pair 9 24 = pair 9 0 ∧
    (∀ i : Fin 59, pair 10 (i.val+1) ≠ pair 10 0) ∧
    (∀ i : Fin 23, pair 9 (i.val+1) ≠ pair 9 0) := by decide +kernel

theorem exact90 : (residues 90 120).Nodup ∧ (residues 90 120).length = 55 ∧
    ∀ v, v ∈ residues 90 120 ↔ ∃ n, fib n % 90 = v :=
  ⟨distinct90, count90, coverage 90 120 (by decide) return90⟩

def x (n : Nat) := (pair 90 n).1
theorem x_spec (n : Nat) : x n = fib n % 90 := by simp only [x, corresponds]

theorem jumpTable : ∀ i : Fin 120,
    x (i.val+24) = (x i.val + 18 * 3^(i.val%4)) % 90 := by decide +kernel

theorem jump (n : Nat) : x (n+24) = (x n + 18 * 3^(n%4)) % 90 := by
  have h := jumpTable ⟨n%120, Nat.mod_lt _ (by decide)⟩
  change x (n%120+24) = (x (n%120) + 18 * 3^(n%120%4)) % 90 at h
  have e : n%120%4 = n%4 := by omega
  have h1 : x n = x (n%120) := congrArg Prod.fst (reduceIndex 90 120 (by decide) return90 n)
  have h2 : x (n+24) = x (n%120+24) := by
    unfold x
    rw [reduceIndex 90 120 (by decide) return90 (n+24),
        reduceIndex 90 120 (by decide) return90 (n%120+24)]
    rw [show (n+24)%120 = (n%120+24)%120 by omega]
  rw [e] at h
  rw [h1, h2, h]

theorem shellSync (a : Nat) : fib (40*a) % 9 = (6*a) % 9 := by
  have ht : ∀ i : Fin 3, (pair 9 ((40*i.val)%24)).1 = (6*i.val)%9 := by decide +kernel
  have e := ht ⟨a%3, Nat.mod_lt _ (by decide)⟩
  change (pair 9 ((40*(a%3))%24)).1 = (6*(a%3))%9 at e
  rw [show (40*(a%3))%24 = (40*a)%24 by omega,
      show (6*(a%3))%9 = (6*a)%9 by omega] at e
  rw [← reduceIndex 9 24 (by decide) digitPeriod.2.1 (40*a), corresponds] at e
  exact e

theorem starSelection (a : Nat) (ha : 0 < a) :
    (3*a+1)*(3*a+2) = 2*(faces a+1) ↔ a=3 := by
  unfold faces
  constructor
  · intro h
    have e : a*a = a*3 := by grind
    exact Nat.eq_of_mul_eq_mul_left ha e
  · rintro rfl
    decide

def rep (n : Nat) := (10^n-1)/9
theorem repTriple (n : Nat) :
    rep (3*(n+1)) = 1000 * rep (3*n) + 111 := by
  unfold rep
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
  have h : 10^(3*n) % 9 = 1 := by
    induction n with
    | zero => decide
    | succ j ih =>
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]
  omega

def adjacent (a : Nat) : Prop :=
  ∃ n : Nat, x n = vertices a % 90 ∧ x (n+1) = (6*a)%90

def tableHit (a : Nat) : Prop :=
  ∃ n : Fin 120, x n.val = vertices a % 90 ∧ x (n.val+1) = (6*a)%90

instance (a : Nat) : Decidable (tableHit a) := by unfold tableHit; infer_instance

theorem adjacentTable : ∀ i : Fin 15,
    tableHit i.val ↔ i.val = 0 ∨ i.val = 3 := by decide +kernel

theorem shift15 (a : Nat) : vertices (a+15)%90 = vertices a%90 := by
  have h : vertices (a+15) = vertices a + 90*(a+8) := by unfold vertices; grind
  rw [h, Nat.add_mul_mod_self_left]

theorem vertexMod (a : Nat) : vertices a%90 = vertices (a%15)%90 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : a < 15
    · rw [Nat.mod_eq_of_lt h]
    calc
      vertices a%90 = vertices (a-15+15)%90 := by rw [Nat.sub_add_cancel (by omega)]
      _ = vertices (a-15)%90 := shift15 _
      _ = vertices ((a-15)%15)%90 := ih _ (by omega)
      _ = vertices (a%15)%90 := by rw [show (a-15)%15 = a%15 by omega]

theorem adjacentIff (a : Nat) : adjacent a ↔ a%15 = 0 ∨ a%15 = 3 := by
  have tab : tableHit (a%15) ↔ a%15 = 0 ∨ a%15 = 3 :=
    adjacentTable ⟨a%15, Nat.mod_lt _ (by decide)⟩
  rw [← tab]
  unfold adjacent tableHit
  rw [vertexMod a, show 6*a%90 = 6*(a%15)%90 by omega]
  constructor
  · rintro ⟨n,h1,h2⟩
    have eq := reduceIndex 90 120 (by decide) return90 n
    refine ⟨⟨n%120,Nat.mod_lt _ (by decide)⟩,?_,?_⟩
    · change (pair 90 (n%120)).1 = _
      rw [← eq]; exact h1
    · change (pair 90 (n%120)).2 = _
      rw [← eq]; exact h2
  · rintro ⟨n,h1,h2⟩
    exact ⟨n.val,h1,h2⟩

def fullCount (m d : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ l.length = d ∧
    ∀ v, v ∈ l ↔ ∃ n, fib n % m = v

theorem selectedHit : fullCount (edges 3) (faces 3+1) := ⟨residues 90 120, exact90⟩

-- Target only. No proof of the universal exclusion is asserted in this file.
def target : Prop := ∀ a : Nat, 0 < a →
  (fullCount (edges a) (faces a+1) ↔ a=3)

theorem phaseExample : x 23 = 37 ∧ x 34 = 37 ∧ x 97 = 37 ∧
    x 47 = 73 ∧ x 58 = 19 ∧ x 121 = 1 := by decide +kernel

theorem binduIndex (a b : Nat) (ha : 0 < a)
    (h : b*(b+1) = 2*(vertices a-1))
    (k : (vertices a-1)^3 = (vertices b-1)^2) : a=3 ∧ b=8 := by
  have e : vertices b-1 = 6*(vertices a-1) := by unfold vertices at *; grind
  have hpos : 0 < vertices a - 1 := by unfold vertices; grind
  rw [e] at k
  have d : (vertices a-1)^2 * (vertices a-1) = (vertices a-1)^2 * 36 := by grind
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hpos) d
  have mono : ∀ x y : Nat, x*(x+1)=y*(y+1) → x=y := by
    intro x y he
    have aux : ∀ u v : Nat, u < v → u*(u+1) < v*(v+1) := by
      intro u v lt
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (by omega))
        (Nat.mul_le_mul_left v (by omega))
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun e => (Nat.ne_of_lt (aux y x e)) he.symm))
      (Nat.le_of_not_lt (fun e => (Nat.ne_of_lt (aux x y e)) he))
  rw [eq] at h
  unfold vertices at eq
  exact ⟨mono a 3 (by grind), mono b 8 h⟩

theorem jumpPower (n : Nat) :
    fib (n+24) % 90 = (fib n % 90 + 18 * 3^n) % 90 := by
  have pow : 3^n % 5 = 3^(n%4) % 5 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 4
      · rw [Nat.mod_eq_of_lt h]
      calc
        3^n % 5 = 3^(n-4+4) % 5 := by rw [Nat.sub_add_cancel (by omega)]
        _ = 3^(n-4) % 5 := by rw [Nat.pow_add]; omega
        _ = 3^((n-4)%4) % 5 := ih _ (by omega)
        _ = 3^(n%4) % 5 := by rw [show (n-4)%4 = n%4 by omega]
  have h := jump n
  rw [x_spec, x_spec] at h
  omega

theorem fibWindow :
    fib 23 % 90 = 37 ∧ fib 24 % 90 = 18 ∧
    fib 25 % 90 = 55 ∧ fib 26 % 90 = 73 := by
  simp only [← x_spec]
  decide +kernel

theorem binduExists :
    8*(8+1) = 2*(vertices 3-1) ∧
    (vertices 3-1)^3 = (vertices 8-1)^2 := by decide

theorem fourPhases (n m : Nat) (h : x n = x m) (p : n%4 = m%4) :
    x (n+24) = x (m+24) := by rw [jump n, jump m, h, p]

theorem bound (a : Nat) (h : 5 ≤ a) :
    48 * edges a < 77 * (faces a + 1) := by
  have k := Nat.mul_le_mul_left a h
  unfold edges faces
  grind

-- An exact reduction from the global goal to the outstanding exclusion.
theorem finish (exclude : ∀ a : Nat, 0 < a → a ≠ 3 →
    ¬ fullCount (edges a) (faces a+1)) : target := by
  intro a ha
  constructor
  · intro ok
    exact Classical.byContradiction (fun ne => exclude a ha ne ok)
  · rintro rfl
    exact selectedHit


theorem certificate (m p d : Nat) (h : pair m p = pair m 0) (hp : 0 < p)
    (hn : (residues m p).Nodup) (hd : (residues m p).length = d) :
    fullCount m d := ⟨_,hn,hd,coverage m p hp h⟩

theorem countUnique {m d e : Nat} (x₁ : fullCount m d) (x₂ : fullCount m e) : d = e := by
  obtain ⟨l,hl,dl,vl⟩ := x₁
  obtain ⟨r,hr,dr,vr⟩ := x₂
  have h : l.Perm r := (List.perm_ext_iff_of_nodup hl hr).mpr
    (fun v => (vl v).trans (vr v).symm)
  exact dl.symm.trans (h.length_eq.trans dr)

theorem smallCounts : fullCount 12 11 ∧ fullCount 42 18 ∧ fullCount 156 81 := by
  refine ⟨certificate 12 24 11 ?_ ?_ ?_ ?_, certificate 42 48 18 ?_ ?_ ?_ ?_,
    certificate 156 168 81 ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem smallIff (a : Nat) (ha : 0 < a) (hb : a < 5) :
    fullCount (edges a) (faces a+1) ↔ a=3 := by
  constructor
  · intro h
    have cases : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases cases with h1 | h2 | h3 | h4
    · subst a
      exact False.elim ((by decide : (7:Nat) ≠ 11) (countUnique h smallCounts.1))
    · subst a
      exact False.elim ((by decide : (25:Nat) ≠ 18) (countUnique h smallCounts.2.1))
    · exact h3
    · subst a
      exact False.elim ((by decide : (97:Nat) ≠ 81) (countUnique h smallCounts.2.2))
  · rintro rfl
    exact selectedHit

def largeExclusion : Prop := ∀ a : Nat, 5 ≤ a → ¬ fullCount (edges a) (faces a+1)
theorem reduction : target ↔ largeExclusion := by
  constructor
  · intro h a ha hit
    have e := (h a (by omega)).mp hit
    omega
  · intro h
    apply finish
    intro a ha ne hit
    by_cases hb : 5 ≤ a
    · exact h a hb hit
    · exact ne ((smallIff a ha (by omega)).mp hit)

theorem oneStep (n : Nat) : (fib n + fib (n+1)) % 90 = x (n+2) := by
  rw [x_spec]; rfl

end ROVGRID.Delta
#print axioms ROVGRID.Delta.corresponds
#print axioms ROVGRID.Delta.periodic
#print axioms ROVGRID.Delta.reduceIndex
#print axioms ROVGRID.Delta.coverage
#print axioms ROVGRID.Delta.return90
#print axioms ROVGRID.Delta.first90
#print axioms ROVGRID.Delta.count90
#print axioms ROVGRID.Delta.distinct90
#print axioms ROVGRID.Delta.window
#print axioms ROVGRID.Delta.hexCube
#print axioms ROVGRID.Delta.hexEuler
#print axioms ROVGRID.Delta.bindu
#print axioms ROVGRID.Delta.digitPeriod
#print axioms ROVGRID.Delta.exact90
#print axioms ROVGRID.Delta.x_spec
#print axioms ROVGRID.Delta.jumpTable
#print axioms ROVGRID.Delta.jump
#print axioms ROVGRID.Delta.shellSync
#print axioms ROVGRID.Delta.starSelection
#print axioms ROVGRID.Delta.repTriple
#print axioms ROVGRID.Delta.adjacentTable
#print axioms ROVGRID.Delta.shift15
#print axioms ROVGRID.Delta.vertexMod
#print axioms ROVGRID.Delta.adjacentIff
#print axioms ROVGRID.Delta.selectedHit
#print axioms ROVGRID.Delta.phaseExample
#print axioms ROVGRID.Delta.binduIndex
#print axioms ROVGRID.Delta.jumpPower
#print axioms ROVGRID.Delta.fibWindow
#print axioms ROVGRID.Delta.binduExists
#print axioms ROVGRID.Delta.fourPhases
#print axioms ROVGRID.Delta.bound
#print axioms ROVGRID.Delta.finish
#print axioms ROVGRID.Delta.certificate
#print axioms ROVGRID.Delta.countUnique
#print axioms ROVGRID.Delta.smallCounts
#print axioms ROVGRID.Delta.smallIff
#print axioms ROVGRID.Delta.reduction
#print axioms ROVGRID.Delta.oneStep


namespace ROVGRID.Projection

theorem missing {A B Z : Type} (R : A × B × Z → Prop) (a : A) (b : B) :
    (¬ ∃ z, ¬ R (a,b,z)) ↔ ∀ z, R (a,b,z) := by
  classical
  simp

-- 0,1,2 encode -1,0,+1.
abbrev D := Fin 3
abbrev Cell := D × D × D
def ds := List.finRange 3
def cube : List Cell := ds.flatMap fun x => ds.flatMap fun y => ds.map fun z => (x,y,z)
theorem complete (p : Cell) : p ∈ cube := by
  rcases p with ⟨x,y,z⟩
  simp [cube, ds, List.mem_finRange]
theorem enumeration : cube.Nodup ∧ cube.length = 27 := by decide
def col (p : Cell) := p.1 == 1 && p.2.1 == 1
def kept := cube.filter (fun p => !col p)
def shadow (R : Cell → Bool) (x y : D) := ds.any fun z => !R (x,y,z)
theorem target : ∀ x y : D, shadow col x y = !(x == 1 && y == 1) := by decide
theorem sizes : (cube.filter col).length = 3 ∧ kept.length = 24 := by decide

theorem minimal (R : Cell → Bool) (h : shadow R 1 1 = false) :
    3 ≤ (cube.filter R).length ∧ ((cube.filter R).length = 3 → R = col) := by
  have incl (p : Cell) (hp : col p = true) : R p = true := by
    rcases p with ⟨x,y,z⟩
    simp [col] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simpa using (List.any_eq_false.mp h z (List.mem_finRange z))
  have eq : (cube.filter R).filter col = cube.filter col := by
    rw [List.filter_filter]
    apply congrArg (fun f => cube.filter f)
    funext p
    cases hc : col p <;> simp_all
  have sub : (cube.filter col).Sublist (cube.filter R) := eq ▸
    (List.filter_sublist (p := col) (l := cube.filter R))
  constructor
  · exact sizes.1 ▸ sub.length_le
  intro hn
  have same := sub.eq_of_length_le (by simp [hn, sizes.1])
  funext p
  have ht : (p ∈ cube.filter col) ↔ (p ∈ cube.filter R) := by rw [same]
  simp [complete] at ht
  exact ht.symm

def units {α : Type} (l : List α) (m : Nat) :=
  l.flatMap fun p => (List.range m).map fun j => (p,j)
theorem count {α : Type} (l : List α) (m : Nat) :
    (units l m).length = l.length * m := by
  induction l with
  | nil => simp [units]
  | cons a l ih =>
    simp only [units] at *
    simp [ih, Nat.succ_mul, Nat.add_comm]
theorem totals (m : Nat) :
    (units cube m).length = 27*m ∧ (units (cube.filter col) m).length = 3*m ∧
    (units kept m).length = 24*m ∧ 3*(units kept m).length + m = 73*m := by
  simp only [count, enumeration.2, sizes.1, sizes.2]
  exact ⟨True.intro,True.intro,True.intro,by rw [← Nat.mul_assoc, ← Nat.succ_mul]⟩

def mid (p : Cell) := col p && p.2.2 == 1
def alongX (y z : D) := ds.any fun x => !col (x,y,z)
def alongY (x z : D) := ds.any fun y => !col (x,y,z)
theorem controls : ∀ u v : D, shadow mid u v = true ∧
    alongX u v = true ∧ alongY u v = true := by decide

-- Optional extension. Each of the three labelled copies uses local Z coordinates.
def flipD (x : D) : D := ⟨2-x.val, by omega⟩
def opp (p : Cell) : Cell := (flipD p.1, flipD p.2.1, flipD p.2.2)
def positive (p : Cell) := p.1 == 2 || (p.1 == 1 && p.2.1 == 2)
theorem pairing : ∀ x y z : D, let p := (x,y,z)
    col p = false → opp (opp p) = p ∧ col (opp p) = false ∧
    opp p ≠ p ∧ positive (opp p) = !positive p := by decide
theorem halves : (kept.filter positive).length = 12 := by decide

-- One fixed singleton and three disjoint copies of the selected cells.
def labels (l : List Cell) : List (Option (D × Cell)) :=
  none :: ds.flatMap fun i => l.map fun p => some (i,p)
def blocks := labels kept
def reps := labels (kept.filter positive)
theorem lengths (l : List Cell) : (labels l).length = 3*l.length + 1 := by
  simp [labels, show ds = [0,1,2] by decide]
  omega
theorem result : blocks.length = 73 ∧ reps.length = 37 ∧
    (units cube reps.length).length = 999 ∧
    (units (cube.filter col) reps.length).length = 111 ∧
    (units kept reps.length).length = 888 ∧
    (units blocks reps.length).length = 2701 := by
  simp [count, blocks, reps, lengths, halves, sizes, enumeration.2]
end ROVGRID.Projection

#print axioms ROVGRID.Projection.missing
#print axioms ROVGRID.Projection.complete
#print axioms ROVGRID.Projection.enumeration
#print axioms ROVGRID.Projection.target
#print axioms ROVGRID.Projection.sizes
#print axioms ROVGRID.Projection.minimal
#print axioms ROVGRID.Projection.count
#print axioms ROVGRID.Projection.totals
#print axioms ROVGRID.Projection.controls
#print axioms ROVGRID.Projection.pairing
#print axioms ROVGRID.Projection.halves
#print axioms ROVGRID.Projection.lengths
#print axioms ROVGRID.Projection.result

-- Conditional numerical bridge only. No identification of the two geometries.
namespace ROVGRID
open Delta Projection
theorem linkSelected (a : Nat) (ha : 0 < a)
    (hs : (3*a+1)*(3*a+2) = 2*(faces a+1)) :
    a = 3 ∧ vertices a = reps.length ∧ blocks.length = 2*vertices a-1 ∧
    (units kept (vertices a)).length = 888 ∧
    (units blocks (vertices a)).length = 2701 ∧
    (units blocks (vertices a)).length = blocks.length * (blocks.length+1) / 2 := by
  have h := (starSelection a ha).mp hs
  subst a
  have v : vertices 3 = reps.length := by rw [result.2.1]; decide
  simp only [v, count, sizes.2, result.1, result.2.1]
  decide
end ROVGRID
#print axioms ROVGRID.linkSelected
end
