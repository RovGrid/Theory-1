import Lean

/-! Independent structural bridge for the abstract four-symbol alphabet.
    This is not a reproduction of the inaccessible Codex Axis.lean source.
    Each symbol is encoded by two bits. Complement flips both bits.
    The bijection conjugates reverse-complement to eight-bit reflection.
    No claim about molecular processes is made. -/
namespace ROVGRID.AxisReverseComplement
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
abbrev Symbol := Bool × Bool

structure Word4 where
  a : Symbol
  b : Symbol
  c : Symbol
  d : Symbol
  deriving DecidableEq, Repr

def comp (p : Symbol) : Symbol := (!p.1, !p.2)
def swap (p : Symbol) : Symbol := (p.2, p.1)
def rc (w : Word4) : Word4 := ⟨comp w.d, comp w.c, comp w.b, comp w.a⟩
def reflect (w : Word4) : Word4 := ⟨swap w.d, swap w.c, swap w.b, swap w.a⟩
def enc (w : Word4) : Word4 := ⟨w.a, w.b, swap (comp w.c), swap (comp w.d)⟩

theorem comp_twice (p : Symbol) : comp (comp p) = p := by
  cases p with
  | mk x y => cases x <;> cases y <;> rfl

theorem swap_twice (p : Symbol) : swap (swap p) = p := by
  cases p <;> rfl

theorem swap_comp (p : Symbol) : swap (comp p) = comp (swap p) := by
  rfl

theorem enc_involutive (w : Word4) : enc (enc w) = w := by
  cases w
  simp [enc, swap_comp, comp_twice, swap_twice]

theorem rc_involutive (w : Word4) : rc (rc w) = w := by
  cases w
  simp [rc, comp_twice]

theorem reflect_involutive (w : Word4) : reflect (reflect w) = w := by
  cases w
  simp [reflect, swap_twice]

/-- Encoding intertwines the two involutions, rather than equating counts. -/
theorem conjugacy (w : Word4) : enc (rc w) = reflect (enc w) := by
  cases w
  simp [enc, rc, reflect, swap_twice, comp_twice]

theorem fixed_equivalence (w : Word4) : rc w = w ↔ reflect (enc w) = enc w := by
  constructor
  · intro h
    rw [← conjugacy, h]
  · intro h
    rw [← conjugacy] at h
    have e := congrArg enc h
    simpa only [enc_involutive] using e

theorem rc_fixed_iff (w : Word4) : rc w = w ↔ w.d = comp w.a ∧ w.c = comp w.b := by
  constructor
  · intro h
    exact ⟨(congrArg Word4.d h).symm, (congrArg Word4.c h).symm⟩
  · intro h
    cases w with
    | mk a b c d =>
      change d = comp a ∧ c = comp b at h
      rcases h with ⟨hd, hc⟩
      subst d; subst c
      simp [rc, comp_twice]

theorem comp_has_no_fixed (p : Symbol) : comp p ≠ p := by
  cases p with
  | mk x y => cases x <;> cases y <;> decide

structure Word5 where
  a : Symbol
  b : Symbol
  c : Symbol
  d : Symbol
  e : Symbol
  deriving DecidableEq, Repr

def rc5 (w : Word5) : Word5 := ⟨comp w.e, comp w.d, comp w.c, comp w.b, comp w.a⟩

theorem rc5_involutive (w : Word5) : rc5 (rc5 w) = w := by
  cases w
  simp [rc5, comp_twice]

theorem rc5_has_no_fixed (w : Word5) : rc5 w ≠ w := by
  intro h
  exact comp_has_no_fixed w.c (congrArg Word5.c h)

/-- Deleting the middle slot commutes with the involutions. -/
def dropCenter (w : Word5) : Word4 := ⟨w.a,w.b,w.d,w.e⟩
theorem dropCenter_equivariant (w : Word5) : dropCenter (rc5 w) = rc (dropCenter w) := by rfl

/-- No map in the opposite direction can preserve the involutions on all words,
    because a fixed four-slot word would map to a fixed five-slot word. -/
theorem no_equivariant_lift (f : Word4 → Word5)
    (h : ∀ w, f (rc w) = rc5 (f w)) : False := by
  let w : Word4 := ⟨(false,false),(false,false),(true,true),(true,true)⟩
  have hw : rc w = w := by rfl
  have e := h w
  rw [hw] at e
  exact rc5_has_no_fixed (f w) e.symm

-- Exact finite enumeration in the kernel, independently of the identities.
def symbols : List Symbol := [(false,false),(false,true),(true,false),(true,true)]
def words4 : List Word4 := symbols.flatMap fun a => symbols.flatMap fun b =>
  symbols.flatMap fun c => symbols.map fun d => ⟨a,b,c,d⟩

def symbolVal (p : Symbol) : Nat := 2 * p.1.toNat + p.2.toNat
def wordVal (w : Word4) : Nat := 64*symbolVal w.a + 16*symbolVal w.b + 4*symbolVal w.c + symbolVal w.d

theorem symbolVal_lt (p : Symbol) : symbolVal p < 4 := by
  cases p with
  | mk x y => cases x <;> cases y <;> decide

theorem symbolVal_inj (p q : Symbol) (h : symbolVal p = symbolVal q) : p = q := by
  rcases p with ⟨x,y⟩; rcases q with ⟨z,t⟩
  cases x <;> cases y <;> cases z <;> cases t <;> simp [symbolVal] at h ⊢

theorem wordVal_inj (w u : Word4) (h : wordVal w = wordVal u) : w = u := by
  have wa := symbolVal_lt w.a; have wb := symbolVal_lt w.b
  have wc := symbolVal_lt w.c; have wd := symbolVal_lt w.d
  have ua := symbolVal_lt u.a; have ub := symbolVal_lt u.b
  have uc := symbolVal_lt u.c; have ud := symbolVal_lt u.d
  unfold wordVal at h
  have ea : symbolVal w.a = symbolVal u.a := by omega
  have eb : symbolVal w.b = symbolVal u.b := by omega
  have ec : symbolVal w.c = symbolVal u.c := by omega
  have ed : symbolVal w.d = symbolVal u.d := by omega
  have ha := symbolVal_inj _ _ ea; have hb := symbolVal_inj _ _ eb
  have hc := symbolVal_inj _ _ ec; have hd := symbolVal_inj _ _ ed
  cases w; cases u; simp_all

theorem both_representatives_iff_fixed (w : Word4) :
    (wordVal w ≤ wordVal (rc w) ∧ wordVal (rc w) ≤ wordVal w) ↔ rc w = w := by
  constructor
  · intro h
    exact wordVal_inj _ _ (Nat.le_antisymm h.2 h.1)
  · intro h
    simp [h]

theorem four_count : words4.length = 256 := by decide
theorem four_fixed_count : (words4.filter (fun w => decide (rc w = w))).length = 16 := by decide
theorem reflection_fixed_count : (words4.filter (fun w => decide (reflect w = w))).length = 16 := by decide
theorem four_orbit_representatives : (words4.filter (fun w => decide (wordVal w ≤ wordVal (rc w)))).length = 136 := by decide

theorem four_partition : (256 + 16)/2 = 136 := by decide
theorem five_partition : 4^5/2 = 512 := by decide

#print axioms enc_involutive
#print axioms conjugacy
#print axioms fixed_equivalence
#print axioms rc_fixed_iff
#print axioms rc5_has_no_fixed
#print axioms dropCenter_equivariant
#print axioms no_equivariant_lift
#print axioms wordVal_inj
#print axioms both_representatives_iff_fixed
#print axioms four_fixed_count
#print axioms reflection_fixed_count
#print axioms four_orbit_representatives
#print axioms five_partition
end ROVGRID.AxisReverseComplement
