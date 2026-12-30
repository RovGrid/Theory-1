import Glue
namespace Rigidity
set_option maxHeartbeats 2000000
theorem least (P : Int → Prop) (n : Nat) (hn : 0 < (n:Int)) (h : P n) :
    ∃ (m : Int), (0 < m) ∧ P m ∧ (∀ (r : Int), (0 < r) → P r → m ≤ r) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ (r : Int), (0 < r) ∧ P r ∧ r < n
    · obtain ⟨r,hr,hp,lt⟩ := ex
      exact ih r.toNat (by omega) (by omega) (by rw [show (r.toNat:Int)=r by omega]; exact hp)
    · refine ⟨n,hn,h,fun r hr hp => ?_⟩
      by_cases lt : r < n
      · exact False.elim (ex ⟨r,hr,hp,lt⟩)
      · omega

theorem principal (P : Int → Prop) (sub : ∀ {a b}, P a → P b → P (a-b))
    (t : Int) (ht : P t) (odd : t%2=1) :
    ∃ (m : Int), (0 < m) ∧ (m % 2 = 1) ∧ (∀ (u : Int), P u ↔ ∃ (b : Int), u = m*b) ∧
      (∀ (r : Int), (0 < r) → P r → m ≤ r) := by
  have zero : P 0 := by simpa using sub ht ht
  have pos : ∃ (a : Nat), (0 < (a : Int)) ∧ P a := by
    by_cases h : 0 < t
    · exact ⟨t.toNat,by omega,by rw [show (t.toNat:Int)=t by omega]; exact ht⟩
    · exact ⟨(-t).toNat,by omega,by rw [show ((-t).toNat:Int)=0-t by omega]; exact sub zero ht⟩
  obtain ⟨a,ha,pa⟩ := pos
  obtain ⟨m,hm,pm,small⟩ := least P a ha pa
  have nat (n : Nat) : P (m*(n:Int)) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      have e : m*((n.succ:Int))=m*(n:Int)-(0-m) := by rw [Int.natCast_succ,Int.mul_add]; omega
      rw [e]
      exact sub ih (sub zero pm)
  have mul (b : Int) : P (m*b) := by
    rw [show b=(b.toNat:Int)-((-b).toNat:Int) by omega,Int.mul_sub]
    exact sub (nat _) (nat _)
  have spec (u : Int) : P u ↔ ∃ b, u=m*b := by
    constructor
    · intro hu
      have := Int.emod_add_mul_ediv u m
      have lo := Int.emod_nonneg u (by omega : m≠0)
      have hi := Int.emod_lt_of_pos u hm
      have pr : P (u%m) := by rw [show u%m=u-m*(u/m) by omega]; exact sub hu (mul _)
      by_cases h : 0 < u % m
      · have hbad := small _ h pr
        omega
      · exact ⟨u/m, by omega⟩
    · rintro ⟨b,rfl⟩
      exact mul b
  refine ⟨m,hm,?_,spec,small⟩
  obtain ⟨b,e⟩ := (spec t).mp ht
  rw [e,Int.mul_emod] at odd
  by_cases h : m%2=0
  · simp [h] at odd
  · omega

abbrev Addr := Fin 8
abbrev Vec := Addr → Int
def move (i : Addr) (x : Vec) : Vec := fun j => x (j ^^^ i)
def proj (M : Vec → Prop) (i : Addr) (t : Int) := ∃ x, M x ∧ x i=t

theorem conjugate (M : Vec → Prop) (tr : ∀ i x, M x → M (move i x))
    (fl : ∀ x, M x → M (Bridge8.flip 0 x)) :
    ∀ i x, M x → M (Bridge8.flip i x) := by
  have back : ∀ i j : Addr, (j ^^^ i) ^^^ i = j := by decide +kernel
  have z : ∀ i j : Addr, j ^^^ i = 0 ↔ j=i := by decide +kernel
  intro i x hx
  have e : move i (Bridge8.flip 0 (move i x)) = Bridge8.flip i x := by
    funext j
    simp only [move,Bridge8.flip,z,back]
  rw [← e]
  exact tr i _ (fl _ (tr i x hx))

open ROVGRID.E8SectionBridge
def image (y : Vec) :=
  let p := pairTransform ⟨y 0,y 1,y 2,y 3⟩
  let q := pairTransform ⟨y 4,y 5,y 6,y 7⟩
  Bridge8.target p.x p.y p.z p.w q.x q.y q.z q.w

theorem classification (M : Vec → Prop)
    (sub : ∀ x y, M x → M y → M (fun j => x j - y j))
    (tr : ∀ i x, M x → M (move i x))
    (fl : ∀ x, M x → M (Bridge8.flip 0 x))
    (code : ∀ y : Vec, (∃ z, M z ∧ ∀ i, z i%2=y i%2) ↔ ∃ a, ∀ i, y i%2=Glue.input a i) :
    ∃ (m : Int), (0 < m) ∧ (m % 2 = 1) ∧
      (∀ (i : Addr) (t : Int), proj M i t ↔ ∃ (b : Int), t = m*b) ∧
      (∀ (r : Int), (0 < r) → proj M 0 r → m ≤ r) ∧
      (∀ x, M x ↔ ∃ y : Vec, x=(fun i => m*y i) ∧ image y) := by
  have ones : Glue.valid (fun _ => 1) := by unfold Glue.valid Bridge8.parity; decide +kernel
  obtain ⟨v,hv,ov⟩ := (code _).mpr ((Glue.aff _).mp ones)
  have closed : ∀ {a b}, proj M 0 a → proj M 0 b → proj M 0 (a-b) := by
    rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,sub x y hx hy,rfl⟩
  obtain ⟨m,hm,odd,spec,minimal⟩ := principal (proj M 0) closed (v 0) ⟨v,hv,rfl⟩ (ov 0)
  have laws : ∀ i : Addr, (i ^^^ i)=0 ∧ (0 ^^^ i)=i := by decide +kernel
  have common (i : Addr) (t : Int) : proj M i t ↔ ∃ b, t=m*b := by
    rw [← spec]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,tr i x hx,by unfold move; rw [(laws i).2]⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,tr i x hx,by unfold move; rw [(laws i).1]⟩
  have scaled (y : Vec) : M (fun i => m*y i) ↔ image y :=
    (Bridge8.scaled M sub (conjugate M tr fl) m odd common (List.finRange 8)
      (by decide +kernel) y).trans ((code y).trans (Glue.whole y))
  refine ⟨m,hm,odd,common,minimal,?_⟩
  intro x
  constructor
  · intro hx
    have ex (i : Addr) := (common i (x i)).mp ⟨x,hx,rfl⟩
    let y : Vec := fun i => Classical.choose (ex i)
    have e : x = (fun i => m*y i) := funext (fun i => Classical.choose_spec (ex i))
    exact ⟨y,e,(scaled y).mp (e ▸ hx)⟩
  · rintro ⟨y,rfl,hy⟩
    exact (scaled y).mpr hy

theorem pointOnly (f : Fin 8 → Unit) : ¬ (∀ i j, f i = f j → i=j) := by
  intro h
  exact (by decide : (0:Fin 8) ≠ 1) (h 0 1 rfl)

#print axioms least
#print axioms principal
#print axioms conjugate
#print axioms classification
#print axioms pointOnly
end Rigidity

namespace Rigidity
open Lean.Grind
theorem oneFlipMetric {R : Type} [Lean.Grind.CommRing R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]
    (g : Fin 8 → Fin 8 → R)
    (shift : ∀ i j t : Fin 8, g (i ^^^ t) (j ^^^ t) = g i j)
    (sign : ∀ i j, g i j = (if i=0 then (-1:R) else 1)*(if j=0 then (-1:R) else 1)*g i j)
    (i j : Fin 8) : g i j = if i=j then g 0 0 else 0 := by
  apply Glue.rigidity g shift
  intro a b k
  have z : ∀ x y : Fin 8, x ^^^ y = 0 ↔ x=y := by decide +kernel
  have h := sign (a ^^^ k) (b ^^^ k)
  simp only [shift,z] at h
  exact h
#print axioms oneFlipMetric
end Rigidity
