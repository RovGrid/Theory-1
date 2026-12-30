import Relations
import E8SectionBridge
import Bridge8
namespace Glue
open ROVGRID ROVGRID.AffineCubeE8 ROVGRID.E8SectionBridge
set_option synthInstance.maxSize 4000
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem selected (n : Nat) (hn : n>0) :
    Relations.gap n=0 ↔ n=arity := by
  rw [Relations.fromPairs n (by omega)]
  unfold Relations.successor Relations.pair Relations.unit arity
  omega

def input (a : Fin 16) (i : Fin 8) := Int.ofNat (affine a i)
def valid (f : Fin 8 → Int) := Bridge8.parity (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
theorem bits : ∀ a b c d e f g h : Fin 2,
  Bridge8.parity a.val b.val c.val d.val e.val f.val g.val h.val ↔
  ∃ i : Fin 16, (a.val:Int)=input i 0 ∧ (b.val:Int)=input i 1 ∧
    (c.val:Int)=input i 2 ∧ (d.val:Int)=input i 3 ∧ (e.val:Int)=input i 4 ∧
    (f.val:Int)=input i 5 ∧ (g.val:Int)=input i 6 ∧ (h.val:Int)=input i 7 := by
  unfold Bridge8.parity
  decide +kernel
def res (f : Fin 8 → Int) (i : Fin 8) : Fin 2 := ⟨(f i % 2).toNat,by omega⟩
theorem aff (f : Fin 8 → Int) :
    valid f ↔ ∃ a, ∀ i, f i % 2 = input a i := by
  have h := bits (res f 0) (res f 1) (res f 2) (res f 3) (res f 4) (res f 5) (res f 6) (res f 7)
  have e (i : Fin 8) : ((res f i).val:Int) = f i%2 := by unfold res; dsimp; omega
  simp only [e] at h
  unfold valid
  have p (x y : Int) : (x%2+y%2)%2 = (x+y)%2 := (Int.add_emod x y 2).symm
  have q (x y z w : Int) : (x%2+y%2+z%2+w%2)%2 = (x+y+z+w)%2 := by omega
  unfold Bridge8.parity at h ⊢
  simp only [p,q] at h
  rw [h]
  apply exists_congr
  intro i
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ j
    have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by revert j; decide
    rcases t with t|t|t|t|t|t|t|t <;> subst j <;> assumption
  · intro g
    exact ⟨g 0,g 1,g 2,g 3,g 4,g 5,g 6,g 7⟩
theorem whole (f : Fin 8 → Int) :
    (∃ a, ∀ i, f i%2=input a i) ↔
    let p := pairTransform ⟨f 0,f 1,f 2,f 3⟩
    let q := pairTransform ⟨f 4,f 5,f 6,f 7⟩
    Bridge8.target p.x p.y p.z p.w q.x q.y q.z q.w := by
  rw [← aff]
  exact Bridge8.image _ _ _ _ _ _ _ _
#print axioms whole
#print axioms selected
end Glue

namespace Glue
open ROVGRID.AffineCubeE8
def chart (a b c d e f g h : Int) (i : Fin 8) : Int :=
  [a,b,c,d,e,f,g,h][i.val]'(by simp)
theorem reverse (a b c d e f g h : Int) (ht : Bridge8.target a b c d e f g h) :
    ∃ u v w x y z r s : Int,
      (∃ j, ∀ i, chart u v w x y z r s i % 2=input j i) ∧
      u+v=a ∧ u-v=b ∧ w+x=c ∧ w-x=d ∧ y+z=e ∧ y-z=f ∧ r+s=g ∧ r-s=h := by
  obtain ⟨u,v,w,x,y,z,r,s,hp,he⟩ := Bridge8.onto a b c d e f g h ht
  exact ⟨u,v,w,x,y,z,r,s,(aff _).mp hp,he⟩
open Lean.Grind
theorem rigidity {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (g : Fin 8 → Fin 8 → R)
    (shift : ∀ i j t : Fin 8, g (i ^^^ t) (j ^^^ t) = g i j)
    (sign : ∀ i j k, g i j = (if i=k then (-1:R) else 1)*(if j=k then (-1:R) else 1)*g i j)
    (i j : Fin 8) : g i j = if i=j then g 0 0 else 0 := by
  have zero : ∀ i : Fin 8, i ^^^ i = 0 := by decide
  have diag (x : Fin 8) : g 0 0=g x x := by
    have h := shift x x x
    rw [zero] at h
    exact h
  split
  · next e => subst j; exact (diag i).symm
  · next ne =>
      have h := sign i j i
      simp [Ne.symm ne] at h
      grind
#print axioms reverse
#print axioms rigidity
#print axioms aff
#print axioms bits
end Glue
