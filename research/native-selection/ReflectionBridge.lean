import Mathlib
import NativeSelection

/-! General, actual address actions. Numeric formulae are outputs of explicit
folding bijections, not assumptions about the number of reflection classes. -/
namespace ROVGRID.ReflectionBridge
open NativeSelection
set_option maxHeartbeats 4000000

abbrev Address (r : Nat) := Fin r ⊕ (Fin (r-1) ⊕ Fin r)
abbrev Assignment (r : Nat) := Address r → Bool

def label (r : Nat) : Address r → Nat
  | .inl i => i.val
  | .inr (.inl i) => r+1+i.val
  | .inr (.inr i) => 2*r+1+i.val

theorem label_mem (r : Nat) (hr : 0<r) (a : Address r) :
    label r a ∈ Axis.free r := by
  have h : label r a < 3*r+1 ∧ label r a ≠ r ∧ label r a ≠ 2*r := by
    rcases a with i | (i | i) <;> simp only [label]
    all_goals have hi := i.isLt; omega
  simp [Axis.free, Axis.indices, h.1, h.2.1, h.2.2]

theorem label_complete (r : Nat) (hr : 0<r) (i : Nat) (h : i ∈ Axis.free r) :
    ∃ a : Address r, label r a = i := by
  unfold Axis.free Axis.indices at h
  have hf := List.mem_filter.mp h
  have hb : i < 3*r+1 := List.mem_range.mp hf.1
  have hn1 : i ≠ r := by intro e; have z := hf.2; simp [e] at z
  have hn2 : i ≠ 2*r := by intro e; have z := hf.2; simp [e] at z
  by_cases h1 : i < r
  · exact ⟨.inl ⟨i,h1⟩,rfl⟩
  by_cases h2 : i < 2*r
  · refine ⟨.inr (.inl ⟨i-(r+1),by omega⟩),?_⟩
    simp only [label]; omega
  · refine ⟨.inr (.inr ⟨i-(2*r+1),by omega⟩),?_⟩
    simp only [label]; omega

theorem label_injective (r : Nat) : Function.Injective (label r) := by
  intro a b h
  rcases a with i | (i | i) <;> rcases b with j | (j | j)
  all_goals simp only [label] at h
  all_goals have hi := i.isLt; have hj := j.isLt
  all_goals first
    | exact False.elim (by omega)
    | have e : i=j := Fin.ext (by omega); subst j; rfl

-- The two original geometrical reflections in free-address coordinates.
def revIndex {n : Nat} (i : Fin n) : Fin n := ⟨n-1-i.val,by omega⟩
theorem rev_twice {n : Nat} (i : Fin n) : revIndex (revIndex i) = i := by
  apply Fin.ext
  simp only [revIndex]
  omega

def globalFlip (r : Nat) : Address r → Address r
  | .inl i => .inr (.inr (revIndex i))
  | .inr (.inl i) => .inr (.inl (revIndex i))
  | .inr (.inr i) => .inl (revIndex i)
def localFlip (r : Nat) : Address r → Address r
  | .inl i => .inl (revIndex i)
  | .inr (.inl i) => .inr (.inl (revIndex i))
  | .inr (.inr i) => .inr (.inr (revIndex i))

theorem global_label (r : Nat) (hr : 0<r) (a : Address r) :
    label r (globalFlip r a) = 3*r-label r a := by
  rcases a with i | (i | i)
  all_goals simp only [globalFlip,label,revIndex]; have hi := i.isLt; omega

def mirrorAt (r i : Nat) : Nat :=
  if i<r then r-1-i else if i<2*r then 3*r-i else 5*r+1-i

theorem local_label (r : Nat) (hr : 0<r) (a : Address r) :
    label r (localFlip r a) = mirrorAt r (label r a) := by
  rcases a with i | (i | i)
  · change r-1-i.val = (if i.val<r then r-1-i.val else
      if i.val<2*r then 3*r-i.val else 5*r+1-i.val)
    rw [if_pos i.isLt]
  · change r+1+(r-1-1-i.val) =
      (if r+1+i.val<r then r-1-(r+1+i.val) else
        if r+1+i.val<2*r then 3*r-(r+1+i.val) else 5*r+1-(r+1+i.val))
    have hi := i.isLt
    rw [if_neg (by omega : ¬r+1+i.val<r), if_pos (by omega : r+1+i.val<2*r)]
    omega
  · change 2*r+1+(r-1-i.val) =
      (if 2*r+1+i.val<r then r-1-(2*r+1+i.val) else
        if 2*r+1+i.val<2*r then 3*r-(2*r+1+i.val) else 5*r+1-(2*r+1+i.val))
    have hi := i.isLt
    rw [if_neg (by omega : ¬2*r+1+i.val<r), if_neg (by omega : ¬2*r+1+i.val<2*r)]
    omega

def global (r : Nat) (w : Assignment r) : Assignment r := w ∘ globalFlip r
def localAction (r : Nat) (w : Assignment r) : Assignment r := w ∘ localFlip r

theorem global_involutive (r : Nat) (w : Assignment r) :
    global r (global r w) = w := by
  funext a
  rcases a with i | (i | i) <;> simp [global,globalFlip,rev_twice]
theorem local_involutive (r : Nat) (w : Assignment r) :
    localAction r (localAction r w) = w := by
  funext a
  rcases a with i | (i | i) <;> simp [localAction,localFlip,rev_twice]

-- Explicit folded coordinate and its section; all lengths permitted.
def halfIndex {n : Nat} (i : Fin n) : Fin ((n+1)/2) :=
  ⟨min i.val (n-1-i.val),by
    rw [Nat.min_def]; split <;> omega⟩
def halfEmbed {n : Nat} (j : Fin ((n+1)/2)) : Fin n := ⟨j.val,by omega⟩
theorem half_flip {n : Nat} (i : Fin n) : halfIndex (revIndex i) = halfIndex i := by
  apply Fin.ext
  change min (n-1-i.val) (n-1-(n-1-i.val)) = min i.val (n-1-i.val)
  rw [show n-1-(n-1-i.val)=i.val by omega,Nat.min_comm]
theorem half_section {n : Nat} (j : Fin ((n+1)/2)) :
    halfIndex (halfEmbed j) = j := by
  apply Fin.ext
  change min j.val (n-1-j.val) = j.val
  exact Nat.min_eq_left (by omega)
theorem half_representative {n : Nat} (i : Fin n) :
    halfEmbed (halfIndex i) = i ∨ halfEmbed (halfIndex i) = revIndex i := by
  by_cases h : i.val ≤ n-1-i.val
  · left; apply Fin.ext
    change min i.val (n-1-i.val)=i.val
    exact Nat.min_eq_left h
  · right; apply Fin.ext
    change min i.val (n-1-i.val)=n-1-i.val
    exact Nat.min_eq_right (by omega)

-- Proof-bearing address folding: the fold is constant on a reflection
-- class and the section returns one of its two actual addresses.
structure Folding (A B : Type) where
  flip : A → A
  fold : A → B
  sectionOf : B → A
  stable : ∀ a, fold (flip a) = fold a
  section_law : ∀ b, fold (sectionOf b) = b
  representative : ∀ a, sectionOf (fold a) = a ∨ sectionOf (fold a) = flip a

abbrev Fixed {X : Type} (f : X → X) := {w : X // f w = w}

def fixedCodec {A B : Type} (p : Folding A B) :
    Fixed (fun w : A → Bool => w ∘ p.flip) ≃ (B → Bool) where
  toFun w b := w.val (p.sectionOf b)
  invFun w := ⟨fun a => w (p.fold a),by
    funext a
    exact congrArg w (p.stable a)⟩
  left_inv w := by
    apply Subtype.ext
    funext a
    change w.val (p.sectionOf (p.fold a)) = w.val a
    rcases p.representative a with h | h
    · rw [h]
    · rw [h]
      exact congrFun w.property a
  right_inv w := by
    funext b
    exact congrArg w (p.section_law b)

abbrev GData (r : Nat) := Fin r ⊕ Fin (((r-1)+1)/2)
abbrev LData (r : Nat) := Fin ((r+1)/2) ⊕
    (Fin (((r-1)+1)/2) ⊕ Fin ((r+1)/2))

def gFold (r : Nat) : Address r → GData r
  | .inl i => .inl i
  | .inr (.inl i) => .inr (halfIndex i)
  | .inr (.inr i) => .inl (revIndex i)
def gSection (r : Nat) : GData r → Address r
  | .inl i => .inl i
  | .inr i => .inr (.inl (halfEmbed i))

def globalFolding (r : Nat) : Folding (Address r) (GData r) where
  flip := globalFlip r
  fold := gFold r
  sectionOf := gSection r
  stable a := by
    rcases a with i | (i | i) <;> simp [gFold,globalFlip,rev_twice,half_flip]
  section_law a := by rcases a with i | i <;> simp [gFold,gSection,half_section]
  representative a := by
    rcases a with i | (i | i)
    · exact Or.inl rfl
    · rcases half_representative i with h | h
      · left; simp [gFold,gSection,h]
      · right; simp [gFold,gSection,globalFlip,h]
    · exact Or.inr rfl

def lFold (r : Nat) : Address r → LData r
  | .inl i => .inl (halfIndex i)
  | .inr (.inl i) => .inr (.inl (halfIndex i))
  | .inr (.inr i) => .inr (.inr (halfIndex i))
def lSection (r : Nat) : LData r → Address r
  | .inl i => .inl (halfEmbed i)
  | .inr (.inl i) => .inr (.inl (halfEmbed i))
  | .inr (.inr i) => .inr (.inr (halfEmbed i))

def localFolding (r : Nat) : Folding (Address r) (LData r) where
  flip := localFlip r
  fold := lFold r
  sectionOf := lSection r
  stable a := by
    rcases a with i | (i | i) <;> simp [lFold,localFlip,half_flip]
  section_law a := by
    rcases a with i | (i | i) <;> simp [lFold,lSection,half_section]
  representative a := by
    rcases a with i | (i | i) <;> rcases half_representative i with h | h
    · left; simp [lFold,lSection,h]
    · right; simp [lFold,lSection,localFlip,h]
    · left; simp [lFold,lSection,h]
    · right; simp [lFold,lSection,localFlip,h]
    · left; simp [lFold,lSection,h]
    · right; simp [lFold,lSection,localFlip,h]

-- The exact original selected word, with the original geometric readAt.
def wordCodec : Five.Word ≃ Assignment SourceFirst.AAA where
  toFun w a := Axis.readAt w (label SourceFirst.AAA a)
  invFun w := (w (.inl ⟨0,by decide⟩),w (.inl ⟨1,by decide⟩),w (.inl ⟨2,by decide⟩),
    w (.inr (.inl ⟨0,by decide⟩)),w (.inr (.inl ⟨1,by decide⟩)),
    w (.inr (.inr ⟨0,by decide⟩)),w (.inr (.inr ⟨1,by decide⟩)),w (.inr (.inr ⟨2,by decide⟩)))
  left_inv w := by rcases w with ⟨a,b,c,d,e,f,g,h⟩; rfl
  right_inv w := by
    funext a
    rcases a with i | (i | i) <;> fin_cases i <;> rfl

theorem selected_global (w : Five.Word) :
    global SourceFirst.AAA (wordCodec w) = wordCodec (Five.whole w) := by
  funext a
  rcases a with i | (i | i) <;> fin_cases i <;> rfl

theorem selected_local (w : Five.Word) :
    localAction SourceFirst.AAA (wordCodec w) = wordCodec (Axis.inside w) := by
  funext a
  rcases a with i | (i | i) <;> fin_cases i <;> rfl

-- Cardinalities below are conventional mathematical readouts.
noncomputable section
open Classical
local instance (priority := low) propDec (p : Prop) : Decidable p := Classical.propDecidable p

theorem assignment_card (r : Nat) (hr : 0<r) :
    Fintype.card (Assignment r) = 2^free r := by
  simp only [Assignment,Address,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_sum,Fintype.card_fin]
  congr 1
  unfold free
  omega

theorem global_fixed_card (r : Nat) (hr : 0<r) :
    Fintype.card (Fixed (global r)) = 2^gCycles r := by
  have e : Fixed (global r) ≃ (GData r → Bool) := fixedCodec (globalFolding r)
  rw [Fintype.card_congr e]
  simp only [Fintype.card_fun,Fintype.card_bool,GData,Fintype.card_sum,Fintype.card_fin]
  congr 1
  unfold gCycles free
  omega

theorem local_fixed_card (r : Nat) (hr : 0<r) :
    Fintype.card (Fixed (localAction r)) = 2^lCycles r := by
  have e : Fixed (localAction r) ≃ (LData r → Bool) := fixedCodec (localFolding r)
  rw [Fintype.card_congr e]
  simp only [Fintype.card_fun,Fintype.card_bool,LData,Fintype.card_sum,Fintype.card_fin]
  congr 1
  unfold lCycles
  omega

-- An arbitrary finite enumeration is used only to name orbit representatives.
-- Neither the selected radius nor a class count is selected by choice.
section Orbits
variable {X : Type} [Fintype X]
def rank (x : X) : Nat := (Fintype.equivFin X x).val
theorem rank_injective : Function.Injective (rank : X → Nat) := by
  intro x y h
  exact (Fintype.equivFin X).injective (Fin.ext h)

abbrev Rep (f : X → X) := {x : X // rank x ≤ rank (f x)}
abbrev Low (f : X → X) := {x : X // rank x < rank (f x)}
abbrev High (f : X → X) := {x : X // ¬ rank x ≤ rank (f x)}

theorem representative_unique (f : X → X) (hf : ∀ x, f (f x)=x) (x : X) :
    ∃ y : Rep f, (y.val=x ∨ y.val=f x) ∧
      ∀ z : Rep f, (z.val=x ∨ z.val=f x) → z=y := by
  by_cases h : rank x ≤ rank (f x)
  · refine ⟨⟨x,h⟩,Or.inl rfl,?_⟩
    intro z hz
    apply Subtype.ext
    rcases hz with hz | hz
    · exact hz
    · have hp := z.property
      rw [hz,hf] at hp
      have he : rank (f x)=rank x := by omega
      exact hz.trans (rank_injective he)
  · have he : rank (f x) ≤ rank (f (f x)) := by rw [hf]; omega
    refine ⟨⟨f x,he⟩,Or.inr rfl,?_⟩
    intro z hz
    apply Subtype.ext
    rcases hz with hz | hz
    · have hp := z.property
      rw [hz] at hp
      exact False.elim (h hp)
    · exact hz

def highLow (f : X → X) (hf : ∀ x, f (f x)=x) : High f ≃ Low f where
  toFun x := ⟨f x.val,by rw [hf]; have h := x.property; omega⟩
  invFun x := ⟨f x.val,by rw [hf]; have h := x.property; omega⟩
  left_inv x := Subtype.ext (hf x.val)
  right_inv x := Subtype.ext (hf x.val)

def repLow (f : X → X) :
    {x : Rep f // rank x.val < rank (f x.val)} ≃ Low f where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,le_of_lt x.property⟩,x.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

def repFixed (f : X → X) :
    {x : Rep f // ¬ rank x.val < rank (f x.val)} ≃ Fixed f where
  toFun x := ⟨x.val.val,rank_injective (by
    have h := x.val.property; have h' := x.property; omega)⟩
  invFun x := ⟨⟨x.val,by rw [x.property]⟩,by
    change ¬ rank x.val < rank (f x.val)
    rw [x.property]
    exact lt_irrefl _⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl

-- Burnside for an involution, derived via two explicit finite partitions.
theorem twice_representatives (f : X → X) (hf : ∀ x, f (f x)=x) :
    2*Fintype.card (Rep f) = Fintype.card X + Fintype.card (Fixed f) := by
  have h1 : Fintype.card (Rep f)+Fintype.card (High f)=Fintype.card X := by
    simpa only [Fintype.card_sum] using
      (Fintype.card_congr (Equiv.sumCompl (fun x : X => rank x ≤ rank (f x))))
  have h2 := Fintype.card_congr
    (Equiv.sumCompl (fun x : Rep f => rank x.val < rank (f x.val)))
  simp only [Fintype.card_sum] at h2
  have h3 := Fintype.card_congr (highLow f hf)
  have h4 := Fintype.card_congr (repLow f)
  have h5 := Fintype.card_congr (repFixed f)
  omega
end Orbits

theorem twice_formula (n c : Nat) (hn : 0<n) (hc : 0<c) :
    2*(2^(n-1)+2^(c-1)) = 2^n+2^c := by
  have h := Nat.pow_succ 2 (n-1)
  have j := Nat.pow_succ 2 (c-1)
  rw [show (n-1).succ=n by omega] at h
  rw [show (c-1).succ=c by omega] at j
  omega

theorem global_classes (r : Nat) (hr : 0<r) :
    Fintype.card (Rep (global r)) = q r := by
  have h := twice_representatives (global r) (global_involutive r)
  have ha := assignment_card r hr
  have hf := global_fixed_card r hr
  simp only [← Nat.card_eq_fintype_card] at h ha hf ⊢
  have j := twice_formula (free r) (gCycles r) (by unfold free; omega)
    (by unfold gCycles free; omega)
  unfold q
  omega

theorem local_classes (r : Nat) (hr : 0<r) :
    Fintype.card (Rep (localAction r)) = l r := by
  have h := twice_representatives (localAction r) (local_involutive r)
  have ha := assignment_card r hr
  have hf := local_fixed_card r hr
  simp only [← Nat.card_eq_fintype_card] at h ha hf ⊢
  have j := twice_formula (free r) (lCycles r) (by unfold free; omega)
    (by unfold lCycles; omega)
  unfold l
  omega

theorem class_gap_selection (r : Nat) (hr : 0<r) :
    Fintype.card (Rep (localAction r))-Fintype.card (Rep (global r))=free r ↔
      Orbit.first (r:Int) := by
  have hl := local_classes r hr
  have hg := global_classes r hr
  simp only [← Nat.card_eq_fintype_card] at hl hg ⊢
  rw [hl,hg]
  change gap r=free r ↔ _
  rw [gap_selection r hr,Orbit.minimal]
  have h := SourceFirst.unit_values.2.2
  change r = SourceFirst.AAA ↔ (r:Int)=3
  omega

theorem class_gap_consequence (r : Nat) (h : Orbit.first (r:Int)) :
    Fintype.card (Rep (localAction r))-Fintype.card (Rep (global r))=free r := by
  have hr : 0<r := by have e := (Orbit.minimal _).mp h; omega
  exact (class_gap_selection r hr).2 h

end

#print axioms label_mem
#print axioms label_complete
#print axioms label_injective
#print axioms global_label
#print axioms local_label
#print axioms global_involutive
#print axioms local_involutive
#print axioms half_flip
#print axioms half_section
#print axioms half_representative
#print axioms fixedCodec
#print axioms globalFolding
#print axioms localFolding
#print axioms wordCodec
#print axioms selected_global
#print axioms selected_local
#print axioms assignment_card
#print axioms global_fixed_card
#print axioms local_fixed_card
#print axioms representative_unique
#print axioms twice_representatives
#print axioms global_classes
#print axioms local_classes
#print axioms class_gap_selection
#print axioms class_gap_consequence
end ROVGRID.ReflectionBridge
