import Connect
namespace Overlap
variable {Y : Type} [DecidableEq Y]
def atom (s : Y) : Y → Int := fun y => if y = s then 1 else 0
def join (a b : Y → Int) : Y → Int := fun y => if a y = 1 ∨ b y = 1 then 1 else 0
def binary (a : Y → Int) := ∀ y, a y = 0 ∨ a y = 1
def hit (a b : Y → Int) (s : Y) := ∀ y, (a y = 1 ∧ b y = 1) ↔ y = s
structure Space (L : (Y → Int) → Prop) : Prop where
  zero : L (fun _ => 0)
  add : ∀ a b, L a → L b → L (fun y => a y + b y)
  sub : ∀ a b, L a → L b → L (fun y => a y - b y)
theorem isolate {L : (Y → Int) → Prop} (h : Space L)
    (a b : Y → Int) (s : Y) (ha : binary a) (hb : binary b) (hs : hit a b s)
    (u : L a) (v : L b) (w : L (join a b)) : L (atom s) := by
  have e : atom s = fun y => a y + b y - join a b y := by
    funext y
    unfold atom join
    simp only [← hs y]
    rcases ha y with e|e <;> rcases hb y with f|f <;> simp [e,f]
  rw [e]
  exact h.sub _ _ (h.add _ _ u v) w

omit [DecidableEq Y] in
theorem scale {L : (Y → Int) → Prop} (h : Space L)
    (a : Y → Int) (u : L a) (n : Nat) : L (fun y => (n:Int)*a y) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => simpa [Int.add_mul] using h.add _ _ ih u

theorem basis {L : (Y → Int) → Prop} (h : Space L)
    (all : ∀ s, L (atom s)) (l : List Y) (f : Y → Int)
    (supp : ∀ y, y ∉ l → f y = 0) : L f := by
  induction l generalizing f with
  | nil =>
    have eq : f = fun _ => 0 := funext fun y => supp y (by simp)
    rw [eq]
    exact h.zero
  | cons s l ih =>
    let g := fun y => f s * atom s y
    have hg : L g := by
      have hh := h.sub _ _ (scale h _ (all s) (f s).toNat) (scale h _ (all s) (-f s).toNat)
      have e : g = fun y => ((f s).toNat:Int)*atom s y - ((-f s).toNat:Int)*atom s y := by
        funext y
        rw [← Int.sub_mul]
        have a : ((f s).toNat:Int) - ((-f s).toNat:Int) = f s := by omega
        rw [a]
      rw [e]
      exact hh
    have hr := ih (fun y => f y - g y) (by
      intro y hno
      by_cases he : y = s
      · subst y; simp [g,atom]
      · simp [g,atom,he,supp y (by simp [he,hno])])
    simpa using h.add _ _ hr hg

theorem localToGlobal [Nonempty Y] {L : (Y → Int) → Prop} (h : Space L)
    (l : List Y) (hl : ∀ y, y ∈ l)
    (pairs : ∀ s, ∃ a b, binary a ∧ binary b ∧ hit a b s ∧ L a ∧ L b)
    (move : ∀ s t, L (atom s) → L (atom t)) :
    (∃ s a b, binary a ∧ binary b ∧ hit a b s ∧ L a ∧ L b ∧ L (join a b)) ↔
    (∀ f, L f) := by
  constructor
  · rintro ⟨s,a,b,ha,hb,hs,u,v,w⟩ f
    exact basis h (move s · (isolate h a b s ha hb hs u v w)) l f
      (fun y hy => (hy (hl y)).elim)
  · intro full
    obtain ⟨s⟩ := ‹Nonempty Y›
    obtain ⟨a,b,ha,hb,hs,u,v⟩ := pairs s
    exact ⟨s,a,b,ha,hb,hs,u,v,full _⟩

theorem symmetryBarrier (a : Y → Int) (s t : Y) (hne : s ≠ t)
    (fixed : a s = a t) : a ≠ atom s := by
  intro eq
  rw [eq] at fixed
  simp [atom,Ne.symm hne] at fixed

#print axioms isolate
#print axioms scale
#print axioms basis
#print axioms localToGlobal
#print axioms symmetryBarrier
#print axioms Generation.roundTrip
end Overlap
