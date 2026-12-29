import Std
namespace ROVGRID.PairSum
open Lean.Grind
abbrev Edge (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}
def sumMap {K : Type} [Add K] {n : Nat} (v : Fin n → K) (e : Edge n) : K := v e.1.1 + v e.1.2

theorem no_surjective_large (n : Nat) (hn : 4≤n) :
    ¬ Function.Surjective (@sumMap Rat _ n) := by
  intro h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let ab : Edge n := ⟨(a,b),by change 0<1; decide⟩
  let cd : Edge n := ⟨(c,d),by change 2<3; decide⟩
  let ac : Edge n := ⟨(a,c),by change 0<2; decide⟩
  let bd : Edge n := ⟨(b,d),by change 1<3; decide⟩
  let w : Edge n → Rat := fun e => if e=ab then 1 else 0
  obtain ⟨v,hv⟩ := h w
  have h1 := congrFun hv ab
  have h2 := congrFun hv cd
  have h3 := congrFun hv ac
  have h4 := congrFun hv bd
  simp [sumMap,w,ab,cd,ac,bd,a,b,c,d] at h1 h2 h3 h4
  grind

theorem no_injective_one : ¬ Function.Injective (@sumMap Rat _ 1) := by
  intro h
  let u : Fin 1 → Rat := fun _ => 0
  let v : Fin 1 → Rat := fun _ => 1
  have he : sumMap u=sumMap v := by
    funext e
    obtain ⟨⟨i,j⟩,hh⟩ := e
    omega
  have e := congrFun (h he) ⟨0,by decide⟩
  simp [u,v] at e

theorem no_injective_two : ¬ Function.Injective (@sumMap Rat _ 2) := by
  intro h
  let u : Fin 2 → Rat := fun _ => 0
  let v : Fin 2 → Rat := fun i => if i.val=0 then 1 else -1
  have he : sumMap u=sumMap v := by
    funext e
    obtain ⟨⟨i,j⟩,hh⟩ := e
    change i.val < j.val at hh
    have hi : i.val=0 := by omega
    have hj : j.val=1 := by omega
    change (0:Rat)+0 = (if i.val=0 then 1 else -1)+(if j.val=0 then 1 else -1)
    rw [ite_eq_left hi, ite_eq_right (by omega)]
    grind
  have e := congrFun (h he) ⟨0,by decide⟩
  simp [u,v] at e

-- A coordinate-free uniqueness argument from the three pair sums.
theorem small_forced (n : Nat) (hn : 0<n) (h : Function.Injective (@sumMap Rat _ n) ∧ Function.Surjective (@sumMap Rat _ n)) : n=3 := by
  have lt : n<4 := by
    by_cases h4 : 4≤n
    · exact False.elim (no_surjective_large n h4 h.2)
    · omega
  have cases : n=1 ∨ n=2 ∨ n=3 := by omega
  rcases cases with e|e|e
  · subst n; exact False.elim (no_injective_one h.1)
  · subst n; exact False.elim (no_injective_two h.1)
  · exact e

def e01 : Edge 3 := ⟨(0,1),by decide⟩
def e02 : Edge 3 := ⟨(0,2),by decide⟩
def e12 : Edge 3 := ⟨(1,2),by decide⟩
def inverse (w : Edge 3 → Rat) (i : Fin 3) : Rat :=
  if i.val=0 then (w e01+w e02-w e12)/2
  else if i.val=1 then (w e01+w e12-w e02)/2
  else (w e02+w e12-w e01)/2

theorem edges3 (e : Edge 3) : e=e01 ∨ e=e02 ∨ e=e12 := by
  obtain ⟨⟨a,b⟩,h⟩ := e
  change a.val<b.val at h
  have t : (a.val=0 ∧ b.val=1) ∨ (a.val=0 ∧ b.val=2) ∨ (a.val=1 ∧ b.val=2) := by omega
  rcases t with t|t|t
  · left; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [e01,t.1,t.2]
  · right; left; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [e02,t.1,t.2]
  · right; right; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [e12,t.1,t.2]

theorem right_inverse (w : Edge 3 → Rat) : sumMap (inverse w)=w := by
  funext e
  rcases edges3 e with e|e|e <;> subst e <;> simp [sumMap,inverse,e01,e02,e12] <;> grind

theorem left_inverse (v : Fin 3 → Rat) : inverse (sumMap v)=v := by
  funext i
  have t : i=0 ∨ i=1 ∨ i=2 := by
    have t' : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases t' with t'|t'|t'
    · left; exact Fin.ext (by simpa using t')
    · right; left; exact Fin.ext (by simpa using t')
    · right; right; exact Fin.ext (by simpa using t')
  rcases t with t|t|t <;> subst i <;> simp [sumMap,inverse,e01,e02,e12] <;> grind

theorem pair_sum_iff (n : Nat) (hn : 0<n) :
    (Function.Injective (@sumMap Rat _ n) ∧ Function.Surjective (@sumMap Rat _ n)) ↔ n=3 := by
  constructor
  · exact small_forced n hn
  · intro e; subst n
    refine ⟨?_, ?_⟩
    · intro u v h
      calc
        u = inverse (sumMap u) := (left_inverse u).symm
        _ = inverse (sumMap v) := congrArg inverse h
        _ = v := left_inverse v
    · intro w; exact ⟨inverse w,right_inverse w⟩
end ROVGRID.PairSum
