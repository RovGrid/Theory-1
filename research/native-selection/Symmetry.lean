import PairSum
namespace ROVGRID.NativeSymmetry
open ROVGRID.PairSum
variable {X : Type} [DecidableEq X]
def swap (a b x : X) : X := if x=a then b else if x=b then a else x

theorem swap_involutive (a b x : X) : swap a b (swap a b x)=x := by
  unfold swap
  split <;> split <;> simp_all

theorem swap_injective (a b : X) : Function.Injective (swap a b) := by
  intro x y h
  have h' := congrArg (swap a b) h
  simpa [swap_involutive] using h'

theorem all_pairs (R : X → X → Prop)
    (invariant : ∀ a b i j, R i j ↔ R (swap a b i) (swap a b j))
    (i j : X) (hij : i≠j) (h : R i j) (p q : X) (hpq : p≠q) : R p q := by
  have e : swap i p i=p := by simp [swap]
  let j' := swap i p j
  have hj : p≠j' := by
    intro c
    have d : swap i p i=swap i p j := e.trans c
    exact hij (swap_injective i p d)
  have h' : R p j' := by simpa [e,j'] using (invariant i p i j).mp h
  have ep : swap j' q p=p := by simp [swap,hj,hpq]
  have eq : swap j' q j'=q := by simp [swap]
  have h'' := (invariant j' q p j').mp h'
  rwa [ep,eq] at h''

theorem complete_or_empty (R : X → X → Prop)
    (invariant : ∀ a b i j, R i j ↔ R (swap a b i) (swap a b j)) :
    (∀ i j, i≠j → R i j) ∨ (∀ i j, i≠j → ¬R i j) := by
  classical
  by_cases h : ∃ i j, i≠j ∧ R i j
  · obtain ⟨i,j,hij,hR⟩ := h
    exact Or.inl (all_pairs R invariant i j hij hR)
  · right
    intro i j hij hR
    exact h ⟨i,j,hij,hR⟩

abbrev SelectedEdge (n : Nat) (R : Fin n → Fin n → Prop) := {e : Edge n // R e.1.1 e.1.2}
def selectedSum {n : Nat} {R : Fin n → Fin n → Prop} (v : Fin n → Rat)
    (e : SelectedEdge n R) : Rat := sumMap v e.1

theorem forced_complete_selection (n : Nat) (hn : 0<n) (R : Fin n → Fin n → Prop)
    (invariant : ∀ a b i j, R i j ↔ R (swap a b i) (swap a b j))
    (h : Function.Injective (@selectedSum n R) ∧ Function.Surjective (@selectedSum n R)) : n=3 := by
  rcases complete_or_empty R invariant with full|empty
  · apply small_forced n hn
    have incl (e : Edge n) : R e.1.1 e.1.2 := full _ _ (by have he := e.2; omega)
    constructor
    · intro u v huv
      apply h.1
      funext e
      exact congrFun huv e.1
    · intro w
      obtain ⟨v,hv⟩ := h.2 (fun e => w e.1)
      refine ⟨v,?_⟩
      funext e
      exact congrFun hv ⟨e,incl e⟩
  · let u : Fin n → Rat := fun _ => 0
    let v : Fin n → Rat := fun _ => 1
    have e : selectedSum (R:=R) u=selectedSum v := by
      funext p
      have he := p.1.2
      exact False.elim (empty _ _ (by omega) p.2)
    have e' := congrFun (h.1 e) ⟨0,hn⟩
    simp [u,v] at e'
end ROVGRID.NativeSymmetry
