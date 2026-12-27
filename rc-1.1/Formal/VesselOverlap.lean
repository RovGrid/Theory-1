import Lean
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ROVGRID.Vessels

def clamp (a b t : Int) : Int := max a (min b t)
def overlap (a b c d : Int) : Int := max 0 (min b d - max a c)

theorem overlap_clamp (a b c d : Int) (hab : a≤b) (hcd : c≤d) :
    overlap a b c d = clamp a b d - clamp a b c := by
  simp only [overlap, clamp]
  omega

theorem overlap_nonnegative (a b c d : Int) : 0 ≤ overlap a b c d := by
  simp only [overlap]; omega

theorem overlap_symmetric (a b c d : Int) :
    overlap a b c d = overlap c d a b := by
  simp only [overlap]; omega

-- A list of nonnegative widths describes consecutive intervals.
def partitionEnd (start : Int) (widths : List Int) : Int := start + widths.sum
def overlapSum (a b start : Int) : List Int → Int
  | [] => 0
  | w::ws => overlap a b start (start+w) + overlapSum a b (start+w) ws

theorem row_overlap_telescope (a b start : Int) (widths : List Int)
    (hab : a≤b) (hw : ∀ w ∈ widths, 0≤w) :
    overlapSum a b start widths = clamp a b (partitionEnd start widths) - clamp a b start := by
  induction widths generalizing start with
  | nil => simp [overlapSum, partitionEnd]
  | cons w ws ih =>
    have h₁ : 0≤w := hw w (by simp)
    have h₂ : ∀ v ∈ ws, 0≤v := fun v hv => hw v (by simp [hv])
    simp only [overlapSum]
    rw [overlap_clamp a b start (start+w) hab (by omega), ih (start+w) h₂]
    simp only [partitionEnd, List.sum_cons]
    have e : start+w+ws.sum = start+(w+ws.sum) := by omega
    rw [e]
    omega

theorem row_conservation (a b total : Int) (widths : List Int)
    (ha : 0≤a) (hab : a≤b) (hb : b≤total)
    (hs : widths.sum=total) (hw : ∀ w ∈ widths, 0≤w) :
    overlapSum a b 0 widths = b-a := by
  rw [row_overlap_telescope a b 0 widths hab hw]
  simp only [partitionEnd, Int.zero_add, hs, clamp]
  omega

-- By swapping source and target, exactly the same proof gives column conservation.
theorem column_conservation (c d total : Int) (widths : List Int)
    (hc : 0≤c) (hcd : c≤d) (hd : d≤total)
    (hs : widths.sum=total) (hw : ∀ w ∈ widths, 0≤w) :
    overlapSum c d 0 widths = d-c :=
  row_conservation c d total widths hc hcd hd hs hw

-- Local uniqueness of the first transport entry under a noncrossing condition.
theorem ordered_first_entry (r c x rr cc : Int)
    (hr : 0≤rr) (hc : 0≤cc) (hrow : x+rr=r) (hcol : x+cc=c)
    (hnoncross : rr=0 ∨ cc=0) : x=min r c := by
  rcases hnoncross with h|h <;> omega

theorem ordered_first_entry_product (r c x rr cc : Int)
    (hr : 0≤rr) (hc : 0≤cc) (hrow : x+rr=r) (hcol : x+cc=c)
    (hnoncross : rr*cc=0) : x=min r c :=
  ordered_first_entry r c x rr cc hr hc hrow hcol (Int.mul_eq_zero.mp hnoncross)

-- General finite projection conservation, independent of dimension.
def totalWeight {T : Type} (w : T → Int) (xs : List T) : Int := (xs.map w).sum

def projected {T U : Type} (f : T → U) (w : T → Int) (xs : List T) : List (U × Int) :=
  xs.map (fun x => (f x,w x))

theorem projection_conservation {T U : Type} (f : T → U) (w : T → Int) (xs : List T) :
    totalWeight Prod.snd (projected f w xs)=totalWeight w xs := by
  simp [totalWeight,projected,List.map_map,Function.comp_def]

-- The sum in a selected fiber, not merely a list of projected weights.
def fiberWeight {T U : Type} [DecidableEq U] (f : T → U) (w : T → Int)
    (u : U) (xs : List T) : Int :=
  ((xs.filter (fun x => f x == u)).map w).sum

theorem fiber_split {T U : Type} [DecidableEq U] (f : T → U) (w : T → Int)
    (u : U) (xs : List T) :
    fiberWeight f w u xs +
      (((xs.filter (fun x => !(f x == u))).map w).sum) = totalWeight w xs := by
  induction xs with
  | nil => simp [fiberWeight,totalWeight]
  | cons x xs ih =>
    by_cases h : f x=u
    · simp [fiberWeight,totalWeight,h] at *
      omega
    · simp [fiberWeight,totalWeight,h] at *
      omega

-- Common interval refinement of any three partitions.
def tripleOverlap (a b c d e f : Int) : Int :=
  max 0 (min (min b d) f - max (max a c) e)
theorem triple_overlap_as_pair (a b c d e f : Int) :
    tripleOverlap a b c d e f =
      overlap (max a c) (min b d) e f := rfl

theorem triple_overlap_zero_when_first_pair_empty (a b c d e f : Int)
    (h : min b d ≤ max a c) : tripleOverlap a b c d e f=0 := by
  simp only [tripleOverlap]
  omega

theorem triple_projection_row (a b c d total : Int) (widths : List Int)
    (ha : 0≤a) (hc : 0≤c) (hb : b≤total) (hd : d≤total)
    (hs : widths.sum=total) (hw : ∀ w ∈ widths, 0≤w)
    (h : max a c≤min b d) :
    overlapSum (max a c) (min b d) 0 widths = overlap a b c d := by
  rw [row_conservation _ _ total widths (by omega) h (by omega) hs hw]
  simp only [overlap]
  omega

end ROVGRID.Vessels

namespace ROVGRID.Vessels

-- Any cumulative transport that satisfies the noncrossing block condition
-- has the same prefix rectangle weights; taking differences fixes every entry.
theorem prefix_rectangle_unique (r c v : Int)
    (hr : v≤r) (hc : v≤c) (h : (r-v)*(c-v)=0) : v=min r c := by
  rcases Int.mul_eq_zero.mp h with h₁|h₂ <;> omega

theorem rectangle_difference_overlap (a b c d : Int)
    (hab : a≤b) (hcd : c≤d) :
    min b d-min a d-min b c+min a c = overlap a b c d := by
  simp only [overlap]
  omega

theorem ordered_matrix_entry_unique (R C : Nat → Int) (F : Nat → Nat → Int)
    (hR : ∀ i, R i ≤ R (i+1)) (hC : ∀ j, C j ≤ C (j+1))
    (hr : ∀ i j, F i j≤R i) (hc : ∀ i j, F i j≤C j)
    (hn : ∀ i j, (R i-F i j)*(C j-F i j)=0) (i j : Nat) :
    F (i+1) (j+1)-F i (j+1)-F (i+1) j+F i j =
      overlap (R i) (R (i+1)) (C j) (C (j+1)) := by
  have hp : ∀ i j, F i j=min (R i) (C j) :=
    fun i j => prefix_rectangle_unique _ _ _ (hr i j) (hc i j) (hn i j)
  simp only [hp]
  exact rectangle_difference_overlap _ _ _ _ (hR i) (hC j)

def countKey {U : Type} [DecidableEq U] (u : U) : List U → Int
  | [] => 0
  | v::vs => (if u=v then 1 else 0) + countKey u vs

def totalFibers {T U : Type} [DecidableEq U] (f : T → U) (w : T → Int)
    (xs : List T) (keys : List U) : Int :=
  (keys.map (fun k => fiberWeight f w k xs)).sum

theorem fiber_cons {T U : Type} [DecidableEq U] (f : T → U) (w : T → Int)
    (u : U) (x : T) (xs : List T) :
    fiberWeight f w u (x::xs) = (if f x=u then w x else 0) + fiberWeight f w u xs := by
  by_cases h : f x=u <;> simp [fiberWeight,h]

theorem total_fibers_cons {T U : Type} [DecidableEq U] (f : T → U) (w : T → Int)
    (x : T) (xs : List T) (keys : List U) :
    totalFibers f w (x::xs) keys = totalFibers f w xs keys + countKey (f x) keys*w x := by
  induction keys with
  | nil => simp [totalFibers,countKey]
  | cons u us ih =>
    simp only [totalFibers,List.map_cons,List.sum_cons,countKey] at *
    rw [fiber_cons,ih]
    by_cases h : f x=u <;> simp [h] <;> grind

theorem grouped_projection_conservation {T U : Type} [DecidableEq U] (f : T → U)
    (w : T → Int) (xs : List T) (keys : List U)
    (h : ∀ x ∈ xs, countKey (f x) keys=1) :
    totalFibers f w xs keys=totalWeight w xs := by
  induction xs with
  | nil =>
    induction keys with
    | nil => rfl
    | cons u us ih => simp [totalFibers,fiberWeight,totalWeight] at *; exact ih
  | cons x xs ih =>
    rw [total_fibers_cons, h x (by simp), ih (fun x hx => h x (by simp [hx]))]
    simp [totalWeight, Int.add_comm]

end ROVGRID.Vessels
