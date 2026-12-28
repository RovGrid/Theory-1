import FiveLaws
namespace ROVGRID.Research17
open ROVGRID.AxisReverseComplement ROVGRID.Link

theorem rg01 (P : Word4 → Prop) (w : Word4) :
    (P (back (send w)) ∨ P w) ↔ P w := by
  rw [Laws.conjugate.1 w]
  exact ⟨fun h => h.elim id id, Or.inr⟩

theorem rg02 (T : Word4 → Word4) :
    ∃ U : Five.Word → Five.Word, (∀ w, U (send w) = send (T w)) ∧
      ∀ V : Five.Word → Five.Word, (∀ w, V (send w) = send (T w)) → V = U := by
  refine ⟨fun v => send (T (back v)), ?_, ?_⟩
  · intro w
    simp only [Laws.conjugate.1]
  · intro V hv
    funext v
    have h := hv (back v)
    rw [Laws.conjugate.2.1 v] at h
    exact h

theorem rg03 (w : Word4) : rc w = w ↔ Five.whole (send w) = send w := by
  rw [← Laws.conjugate.2.2 w]
  constructor
  · exact fun h => congrArg send h
  · intro h
    have e := congrArg back h
    rw [Laws.conjugate.1, Laws.conjugate.1] at e
    exact e

theorem rg04 (f : Word4 → Int) (w : Word4) :
    (f (rc (rc w)) - f (rc w)) + (f (rc w) - f w) = 0 := by
  rw [rc_involutive]
  omega

theorem rg05 (X Y : Word4 → Prop) (w : Word4) :
    (X (back (send w)) ∨ Y (back (send w))) ↔ (X w ∨ Y w) := by
  rw [Laws.conjugate.1]

theorem rg06 (P : Five.Word → Prop) :
    (∀ w, P (send w)) ↔ (∀ v, P v) := by
  constructor
  · intro h v
    have e := h (back v)
    rw [Laws.conjugate.2.1] at e
    exact e
  · exact fun h w => h (send w)

theorem rg07 (w v : Word4) :
    (v = w ∨ v = rc w) → (w = v ∨ w = rc v) := by
  rintro (rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (rc_involutive w).symm

theorem rg08 (r : Nat) (hr : 0 < r) (h : Orbit.one (r:Int)) :
    Five.H (r-1)-1 = 6*r ∧ 6*r = 18 := by
  have t := Laws.selection r hr
  exact ⟨t.2.mp h, by rw [t.1.mp h] <;> decide⟩

theorem rg09 (w : Word4) :
    ¬ (w ≠ rc w ∧ rc w ≠ rc (rc w) ∧ w ≠ rc (rc w)) :=
  fun h => h.2.2 (rc_involutive w).symm

theorem rg10 (w v u : Word4) (e : v = rc w) (f : u = rc v) : u = w := by
  rw [f, e, rc_involutive]

theorem rg11 (u v : Word5) (h : lift5 u = lift5 v) : u = v := by
  have e := congrArg lower5 h
  rw [Laws.extension.1, Laws.extension.1] at e
  exact e

theorem rg12 (f : State → Word5) :
    ¬ (∀ s, f (action swap s) = rc5 (f s)) :=
  Laws.extension.2.2.2 f

def slot (w : Word4) : Nat := if wordVal w < wordVal (rc w) then 0 else 1
theorem rg13 (w : Word4) (h : w ≠ rc w) :
    slot w ≠ slot (rc w) ∧ slot w ≠ 2 ∧ slot (rc w) ≠ 2 := by
  have ne : wordVal w ≠ wordVal (rc w) :=
    fun e => h (wordVal_inj w (rc w) e)
  unfold slot
  rw [rc_involutive]
  split <;> split <;> omega

theorem rg14 (F : Word4 → Int) (w : Word4) :
    F (rc w) - F w = -(F (rc (rc w)) - F (rc w)) := by
  rw [rc_involutive]
  omega

theorem rg15 (w : Word4) (mass : Word4 → Nat) (keep : Word4 → Bool) :
    (if keep w then mass w else 0) + (if keep (rc w) then mass (rc w) else 0)
      ≤ mass w + mass (rc w) := by
  split <;> split <;> omega

theorem rg16 (w : Word4) (h : w ≠ rc w) :
    rc (rc w) = w ∧ rc w ≠ w := ⟨rc_involutive w, Ne.symm h⟩

theorem rg17 (w : Word4) (d : Word4 → Word4 → Nat)
    (symm : ∀ x y, d x y = d y x) :
    d (rc w) (rc (rc w)) = d w (rc w) := by
  rw [rc_involutive]
  exact symm _ _

theorem balance (r : Nat) (h : Orbit.one (r:Int)) :
    Axis.capacity r = Axis.Q + Axis.R r := by
  have t := Laws.closure r h
  have m := t.2.1
  have q := t.2.2.2.2.2.1
  have z := t.2.2.2.2.2.2.2.1
  rw [m,q,z] <;> decide

set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

def moving (w : Word4) : Bool := decide (wordVal (rc w) < wordVal w)
def residual (c : Symbol) (s : State) : Bool :=
  decide (s.2 ≠ c) || moving (back s.1)
def inventory : List State := words4.flatMap fun w =>
  symbols.map fun c => (send w,c)

theorem partition888 (c : Symbol) :
    inventory.length = 1024 ∧
    (words4.filter moving).length = 120 ∧
    (inventory.filter (residual c)).length = 888 ∧
    (inventory.filter (fun s => !(residual c s))).length = 136 := by
  cases c with
  | mk a b => cases a <;> cases b <;> decide +kernel

theorem matchClosure (r : Nat) (h : Orbit.one (r:Int)) (c : Symbol) :
    (inventory.filter (residual c)).length = Axis.R r ∧
    (inventory.filter (fun s => !(residual c s))).length = Axis.Q := by
  have t := Laws.closure r h
  have q := t.2.2.2.2.2.1
  have z := t.2.2.2.2.2.2.2.1
  exact ⟨(partition888 c).2.2.1.trans z.symm, (partition888 c).2.2.2.trans q.symm⟩

theorem linkedBalance (a : Rat) (ha : 0 < a) (h : Review.gap a = 0) :
    Review.P (a+1) = 1024 ∧ Review.D a = 2*888 := by
  have t := (Laws.compatibility a ha).2.2 h
  exact ⟨t.2.2.2.1, t.2.2.2.2.2.1⟩

end ROVGRID.Research17
#print axioms ROVGRID.Research17.rg01
#print axioms ROVGRID.Research17.rg02
#print axioms ROVGRID.Research17.rg03
#print axioms ROVGRID.Research17.rg04
#print axioms ROVGRID.Research17.rg05
#print axioms ROVGRID.Research17.rg06
#print axioms ROVGRID.Research17.rg07
#print axioms ROVGRID.Research17.rg08
#print axioms ROVGRID.Research17.rg09
#print axioms ROVGRID.Research17.rg10
#print axioms ROVGRID.Research17.rg11
#print axioms ROVGRID.Research17.rg12
#print axioms ROVGRID.Research17.rg13
#print axioms ROVGRID.Research17.rg14
#print axioms ROVGRID.Research17.rg15
#print axioms ROVGRID.Research17.rg16
#print axioms ROVGRID.Research17.rg17
#print axioms ROVGRID.Research17.balance
#print axioms ROVGRID.Research17.partition888
#print axioms ROVGRID.Research17.matchClosure
#print axioms ROVGRID.Research17.linkedBalance
