import Lean

namespace ROVGRID.LocalCommutationReconstruction

abbrev State (n : Nat) (A : Fin n → Type u) := (i : Fin n) → A i

variable {n : Nat} {A : Fin n → Type u}

def Change (i : Fin n) (x y : State n A) : Prop :=
  ∀ j, j ≠ i → x j = y j

def replace (x : State n A) (i : Fin n) (v : A i) : State n A :=
  fun j => if h : i = j then h ▸ v else x j

@[simp] theorem replace_same (x : State n A) (i : Fin n) (v : A i) :
    replace x i v i = v := by simp [replace]

theorem replace_other (x : State n A) (i j : Fin n) (v : A i)
    (h : j ≠ i) : replace x i v j = x j := by
  simp [replace, Ne.symm h]

theorem replace_self (x : State n A) (i : Fin n) :
    replace x i (x i) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · exact replace_other x i j (x i) h

theorem replace_change (x : State n A) (i : Fin n) (v : A i) :
    Change i x (replace x i v) := by
  intro j h
  exact (replace_other x i j v h).symm

theorem replace_same_axis {x y : State n A} {i : Fin n}
    (h : Change i x y) (v : A i) : replace x i v = replace y i v := by
  funext j
  by_cases e : j = i
  · subst j; simp
  · rw [replace_other x i j v e, replace_other y i j v e, h j e]

-- The edge relation allows a degenerate no-op; genuine changes differ in exactly one coordinate.
-- For distinct axes, the local square completion says the opposite corner stays admissible.
def SquareClosed (S : State n A → Prop) : Prop :=
  ∀ x y (i j : Fin n) (v : A i),
    S x → S y → Change j x y → i ≠ j →
    S (replace x i v) → S (replace y i v)

inductive Reach (S : State n A → Prop) : State n A → State n A → Prop
  | refl {x} : S x → Reach S x x
  | snoc {x y z} : Reach S x y → S z → (i : Fin n) → Change i y z → Reach S x z

theorem reach_members {S : State n A → Prop} {x y : State n A}
    (h : Reach S x y) : S x ∧ S y := by
  induction h with
  | refl hx => exact ⟨hx,hx⟩
  | snoc _ hz _ _ ih => exact ⟨ih.1,hz⟩

theorem reach_trans {S : State n A → Prop} {x y z : State n A}
    (h : Reach S x y) (g : Reach S y z) : Reach S x z := by
  induction g with
  | refl _ => exact h
  | snoc _ hz i hc ih => exact Reach.snoc ih hz i hc

theorem reach_symm {S : State n A → Prop} {x y : State n A}
    (h : Reach S x y) : Reach S y x := by
  induction h with
  | refl hx => exact Reach.refl hx
  | @snoc y z hxy hz i hc ih =>
    have hy := (reach_members hxy).2
    have hzy : Reach S z y := Reach.snoc (Reach.refl hz) hy i (fun j hj => (hc j hj).symm)
    exact reach_trans hzy ih

-- Transport an admissible change in one fixed axis along ANY finite path.
theorem transport {S : State n A → Prop} (hs : SquareClosed S)
    {x y : State n A} (h : Reach S x y) (i : Fin n) (v : A i)
    (hx : S (replace x i v)) : S (replace y i v) := by
  induction h with
  | refl _ => exact hx
  | @snoc y z hxy hz j hc ih =>
    by_cases e : i = j
    · subst j
      rw [← replace_same_axis hc v]
      exact ih
    · exact hs y z i j v (reach_members hxy).2 hz hc e ih

-- If a coordinate value occurs anywhere in a component, it may be inserted into any of its states.
theorem insert_coordinate {S : State n A → Prop} (hs : SquareClosed S)
    {root x w : State n A} (hx : Reach S root x) (hw : Reach S root w)
    (i : Fin n) : Reach S root (replace x i (w i)) := by
  have hsw : S (replace w i (w i)) := by
    rw [replace_self]
    exact (reach_members hw).2
  have hpath : Reach S w x := reach_trans (reach_symm hw) hx
  exact Reach.snoc hx (transport hs hpath i (w i) hsw) i (replace_change x i (w i))

def mix (k : Nat) (x y : State n A) : State n A :=
  fun i => if i.val < k then y i else x i

theorem mix_zero (x y : State n A) : mix 0 x y = x := by
  funext i; simp [mix]

theorem mix_all (x y : State n A) : mix n x y = y := by
  funext i; simp [mix, i.isLt]

theorem mix_succ (x y : State n A) (k : Nat) (hk : k < n) :
    mix (k+1) x y = replace (mix k x y) ⟨k,hk⟩ (y ⟨k,hk⟩) := by
  funext i
  by_cases e : i = ⟨k,hk⟩
  · subst i
    simp [mix]
  · rw [replace_other _ _ _ _ e]
    have hn : i.val ≠ k := by
      intro h
      apply e
      exact Fin.ext h
    by_cases h : i.val < k
    · simp [mix,h,show i.val < k+1 by omega]
    · simp [mix,h,show ¬ i.val < k+1 by omega]

def AxisProjection (S : State n A → Prop) (root : State n A)
    (i : Fin n) (v : A i) : Prop :=
  ∃ w, Reach S root w ∧ w i = v

theorem component_product {S : State n A → Prop} (hs : SquareClosed S)
    {root : State n A} (hr : S root) (target : State n A) :
    Reach S root target ↔ ∀ i, AxisProjection S root i (target i) := by
  constructor
  · intro h i
    exact ⟨target,h,rfl⟩
  · intro h
    have H : ∀ k, k ≤ n → Reach S root (mix k root target) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [mix_zero]
        exact Reach.refl hr
      | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        obtain ⟨w,hw,he⟩ := h ⟨k,hkn⟩
        rw [mix_succ root target k hkn]
        rw [← he]
        exact insert_coordinate hs (ih (by omega)) hw ⟨k,hkn⟩
    rw [← mix_all root target]
    exact H n (Nat.le_refl _)

-- Conversely a system whose every admissible component is a product is square-closed.
theorem square_necessary {S : State n A → Prop}
    (h : ∀ root, S root → ∀ target,
      (∀ i, AxisProjection S root i (target i)) → Reach S root target) :
    SquareClosed S := by
  intro x y i j v hx hy hc hij hv
  have hxy : Reach S x y := Reach.snoc (Reach.refl hx) hy j hc
  have hxv : Reach S x (replace x i v) :=
    Reach.snoc (Reach.refl hx) hv i (replace_change x i v)
  apply (reach_members (h x hx (replace y i v) ?_)).2
  intro k
  by_cases e : k = i
  · subst k
    exact ⟨replace x i v,hxv,by simp⟩
  · exact ⟨y,hxy,(replace_other y i k v e).symm⟩

theorem square_iff_component_product {S : State n A → Prop} :
    SquareClosed S ↔ ∀ root, S root → ∀ target,
      Reach S root target ↔ ∀ i, AxisProjection S root i (target i) := by
  constructor
  · intro h root hr target
    exact component_product h hr target
  · intro h
    exact square_necessary (fun root hr target ht => (h root hr target).mpr ht)

-- Generalization: permitted moves may be a strict subset of the induced single-axis moves.
-- Both directions and the actual second legs of every completed square are required.
namespace RestrictedMoves

variable (Move : Fin n → State n A → State n A → Prop)

def Reversible : Prop := ∀ i x y, Move i x y → Move i y x
def CoordinateRespecting : Prop := ∀ i x y, Move i x y → Change i x y
def Diamond : Prop :=
  ∀ i j x y z, i ≠ j → Move i x y → Move j x z →
    ∃ w, Move j y w ∧ Move i z w

inductive Path (allowed : Fin n → Prop) : State n A → State n A → Prop
  | refl (x) : Path allowed x x
  | snoc {x y z} : Path allowed x y → (i : Fin n) → allowed i →
    Move i y z → Path allowed x z

abbrev AllPath := Path Move (fun _ => True)

theorem path_trans {allowed : Fin n → Prop} {x y z : State n A}
    (h : Path Move allowed x y) (g : Path Move allowed y z) : Path Move allowed x z := by
  induction g with
  | refl => exact h
  | snoc _ i hi e ih => exact Path.snoc ih i hi e

theorem path_reverse (rev : Reversible Move) {allowed : Fin n → Prop} {x y : State n A}
    (h : Path Move allowed x y) : Path Move allowed y x := by
  induction h with
  | refl => exact Path.refl x
  | @snoc y z hxy i hi e ih =>
    exact path_trans Move (Path.snoc (Path.refl z) i hi (rev i y z e)) ih

theorem path_weaken {allowed : Fin n → Prop} {x y : State n A}
    (h : Path Move allowed x y) : AllPath Move x y := by
  induction h with
  | refl => exact Path.refl x
  | snoc _ i _ e ih => exact Path.snoc ih i trivial e

theorem path_preserves (respect : CoordinateRespecting Move)
    {allowed : Fin n → Prop} {x y : State n A} (h : Path Move allowed x y)
    (k : Fin n) (hk : ¬ allowed k) : x k = y k := by
  induction h with
  | refl => rfl
  | snoc _ i hi e ih =>
    have ne : k ≠ i := by intro he; subst i; exact hk hi
    exact ih.trans (respect i _ _ e k ne)

-- Exchange an actual pair of successive differently labelled moves.
theorem swap (rev : Reversible Move) (diamond : Diamond Move)
    {x y z : State n A} {i j : Fin n} (hne : i ≠ j)
    (a : Move i x y) (b : Move j y z) :
    ∃ w, Move j x w ∧ Move i w z := by
  obtain ⟨w, h1, h2⟩ := diamond i j y x z hne (rev i x y a) b
  exact ⟨w,h1,rev i z w h2⟩

-- Bubble one move leftwards through a path containing only disjoint labels.
theorem bubble (rev : Reversible Move) (diamond : Diamond Move)
    {allowed : Fin n → Prop} {a b : State n A}
    (h : Path Move (fun j => ¬ allowed j) a b) {i : Fin n} (hi : allowed i) :
    ∀ c, Move i b c → ∃ d, Move i a d ∧ Path Move (fun j => ¬ allowed j) d c := by
  induction h with
  | refl =>
    intro c e
    exact ⟨c,e,Path.refl c⟩
  | @snoc y z hxy j hj e ih =>
    intro c f
    have ne : j ≠ i := by intro he; subst j; exact hj hi
    obtain ⟨w, e1, e2⟩ := swap Move rev diamond ne e f
    obtain ⟨d,g,p⟩ := ih w e1
    exact ⟨d,g,Path.snoc p j hj e2⟩

theorem reorder (rev : Reversible Move) (diamond : Diamond Move)
    {allowed : Fin n → Prop} [DecidablePred allowed]
    {x y : State n A} (h : AllPath Move x y) :
    ∃ z, Path Move allowed x z ∧ Path Move (fun i => ¬ allowed i) z y := by
  induction h with
  | refl => exact ⟨x,Path.refl x,Path.refl x⟩
  | @snoc y z hxy i _ e ih =>
    obtain ⟨w,p,q⟩ := ih
    by_cases hi : allowed i
    · obtain ⟨d,f,q'⟩ := bubble Move rev diamond q hi z e
      exact ⟨d,Path.snoc p i hi f,q'⟩
    · exact ⟨w,p,Path.snoc q i hi e⟩

theorem insert_from_path (rev : Reversible Move) (respect : CoordinateRespecting Move)
    (diamond : Diamond Move) {root x w : State n A}
    (hx : AllPath Move root x) (hw : AllPath Move root w) (i : Fin n) :
    AllPath Move root (replace x i (w i)) := by
  have h := path_trans Move (path_reverse Move rev hw) hx
  obtain ⟨z,p,q⟩ := reorder Move rev diamond (allowed := fun j => j ≠ i) h
  have he : z = replace x i (w i) := by
    funext j
    by_cases ej : j=i
    · subst j
      rw [replace_same]
      exact (path_preserves Move respect p i (by simp)).symm
    · rw [replace_other _ _ _ _ ej]
      exact path_preserves Move respect q j (by simp [ej])
  rw [← he]
  exact path_trans Move hw (path_weaken Move p)

-- Full theorem for arbitrary reversible and locally commuting coordinate moves.
theorem arbitrary_move_component_product (rev : Reversible Move)
    (respect : CoordinateRespecting Move) (diamond : Diamond Move)
    (root target : State n A) :
    AllPath Move root target ↔ ∀ i, ∃ w, AllPath Move root w ∧ w i = target i := by
  constructor
  · intro h i; exact ⟨target,h,rfl⟩
  · intro h
    have H : ∀ k, k ≤ n → AllPath Move root (mix k root target) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [mix_zero]
        exact Path.refl root
      | succ k ih =>
        intro hk
        have hkn : k < n := by omega
        obtain ⟨w,hw,he⟩ := h ⟨k,hkn⟩
        rw [mix_succ root target k hkn, ← he]
        exact insert_from_path Move rev respect diamond (ih (by omega)) hw ⟨k,hkn⟩
    rw [← mix_all root target]
    exact H n (Nat.le_refl _)

#print axioms arbitrary_move_component_product
end RestrictedMoves

-- Concrete three cumulative skeleton address sizes.
def axisSize (i : Fin 3) : Nat :=
  if i.val = 0 then 8 else if i.val = 1 then 8+12 else 8+12+6

abbrev BoxState := State 3 (fun i => Fin (axisSize i))
abbrev Box := Fin 8 × Fin 20 × Fin 26

def toBox (x : BoxState) : Box := (x 0, x 1, x 2)
def fromBox (p : Box) (i : Fin 3) : Fin (axisSize i) :=
  ⟨if i.val = 0 then p.1.val else if i.val = 1 then p.2.1.val else p.2.2.val, by
    unfold axisSize
    split <;> try exact p.1.isLt
    split
    · exact p.2.1.isLt
    · exact p.2.2.isLt⟩

theorem from_to_box (x : BoxState) : fromBox (toBox x) = x := by
  funext i
  have ei : i = 0 ∨ i = 1 ∨ i = 2 := by
    have hi := i.isLt
    have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hv with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases ei with h|h|h <;> subst i <;> rfl

theorem to_from_box (p : Box) : toBox (fromBox p) = p := by
  cases p
  rfl

theorem full_box_component {S : BoxState → Prop} (hs : SquareClosed S)
    (root : BoxState) (hr : S root)
    (hfull : ∀ i v, AxisProjection S root i v) :
    ∀ p : Box, Reach S root (fromBox p) := by
  intro p
  apply (component_product hs hr (fromBox p)).mpr
  intro i
  exact hfull i _

theorem full_box_reachable {S : BoxState → Prop} (hs : SquareClosed S)
    (root : BoxState) (hr : S root)
    (hfull : ∀ i v, AxisProjection S root i v) :
    ∀ x : BoxState, Reach S root x := by
  intro x
  rw [← from_to_box x]
  exact full_box_component hs root hr hfull (toBox x)

def boxEncode (p : Box) : Fin 4160 :=
  ⟨520*p.1.val + 26*p.2.1.val + p.2.2.val, by
    have ha := p.1.isLt
    have hb := p.2.1.isLt
    have hc := p.2.2.isLt
    omega⟩

def boxDecode (k : Fin 4160) : Box :=
  (⟨k.val/520, by have hk := k.isLt; omega⟩,
   ⟨k.val/26%20, Nat.mod_lt _ (by decide)⟩,
   ⟨k.val%26, Nat.mod_lt _ (by decide)⟩)

theorem box_decode_encode (p : Box) : boxDecode (boxEncode p) = p := by
  rcases p with ⟨a,b,c⟩
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  apply Prod.ext
  · apply Fin.ext
    simp [boxDecode, boxEncode]
    omega
  · apply Prod.ext
    · apply Fin.ext
      simp [boxDecode, boxEncode]
      omega
    · apply Fin.ext
      simp [boxDecode, boxEncode]
      omega

theorem box_encode_decode (k : Fin 4160) : boxEncode (boxDecode k) = k := by
  apply Fin.ext
  have hk := k.isLt
  simp [boxEncode,boxDecode]
  omega

-- Labeled maximal coordinate lines: fixed other two coordinates.
abbrev Line := Sum (Fin 20 × Fin 26) (Sum (Fin 8 × Fin 26) (Fin 8 × Fin 20))

def lineEncode : Line → Fin 888
  | .inl (y,z) => ⟨26*y.val+z.val, by have hy:=y.isLt; have hz:=z.isLt; omega⟩
  | .inr (.inl (x,z)) => ⟨520+26*x.val+z.val, by have hx:=x.isLt; have hz:=z.isLt; omega⟩
  | .inr (.inr (x,y)) => ⟨728+20*x.val+y.val, by have hx:=x.isLt; have hy:=y.isLt; omega⟩

def lineDecode (k : Fin 888) : Line :=
  if h : k.val < 520 then
    .inl (⟨k.val/26, by omega⟩, ⟨k.val%26, Nat.mod_lt _ (by decide)⟩)
  else if h' : k.val < 728 then
    .inr (.inl (⟨(k.val-520)/26, by omega⟩,⟨(k.val-520)%26, Nat.mod_lt _ (by decide)⟩))
  else
    .inr (.inr (⟨(k.val-728)/20, by have hk:=k.isLt; omega⟩,
      ⟨(k.val-728)%20, Nat.mod_lt _ (by decide)⟩))

theorem line_decode_encode (l : Line) : lineDecode (lineEncode l) = l := by
  rcases l with ⟨y,z⟩|⟨x,z⟩|⟨x,y⟩
  · have hy:=y.isLt; have hz:=z.isLt
    unfold lineDecode
    split <;> rename_i h
    · apply congrArg Sum.inl
      apply Prod.ext <;> apply Fin.ext <;> simp [lineEncode] <;> omega
    · simp [lineEncode] at h
      omega
  · have hx:=x.isLt; have hz:=z.isLt
    unfold lineDecode
    split <;> rename_i h
    · simp [lineEncode] at h; omega
    · split <;> rename_i h'
      · apply congrArg Sum.inr
        apply congrArg Sum.inl
        apply Prod.ext <;> apply Fin.ext <;> simp [lineEncode] <;> omega
      · simp [lineEncode] at h'; omega
  · have hx:=x.isLt; have hy:=y.isLt
    unfold lineDecode
    split <;> rename_i h
    · simp [lineEncode] at h; omega
    · split <;> rename_i h'
      · simp [lineEncode] at h'; omega
      · apply congrArg Sum.inr
        apply congrArg Sum.inr
        apply Prod.ext <;> apply Fin.ext <;> simp [lineEncode] <;> omega

theorem line_encode_decode (k : Fin 888) : lineEncode (lineDecode k) = k := by
  have hk := k.isLt
  unfold lineDecode
  split <;> rename_i h
  · apply Fin.ext; simp [lineEncode]; omega
  · split <;> rename_i h'
    · apply Fin.ext; simp [lineEncode]; omega
    · apply Fin.ext; simp [lineEncode]; omega

theorem concrete_counts :
    8*20*26 = 4160 ∧ 20*26+8*26+8*20 = 888 := by decide

def lineContains : Line → Box → Prop
  | .inl (y,z), p => p.2.1=y ∧ p.2.2=z
  | .inr (.inl (x,z)), p => p.1=x ∧ p.2.2=z
  | .inr (.inr (x,y)), p => p.1=x ∧ p.2.1=y

def boxAdjacent (p q : Box) : Prop :=
  (p.1≠q.1 ∧ p.2.1=q.2.1 ∧ p.2.2=q.2.2) ∨
  (p.1=q.1 ∧ p.2.1≠q.2.1 ∧ p.2.2=q.2.2) ∨
  (p.1=q.1 ∧ p.2.1=q.2.1 ∧ p.2.2≠q.2.2)

theorem box_edge_unique_line (p q : Box) (h : boxAdjacent p q) :
    ∃ l, lineContains l p ∧ lineContains l q ∧
      ∀ m, lineContains m p → lineContains m q → m=l := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  unfold boxAdjacent at h
  simp only at h
  rcases h with ⟨hne,he,hf⟩|⟨hd,hne,hf⟩|⟨hd,he,hne⟩
  · refine ⟨.inl (b,c), ⟨rfl,rfl⟩, ⟨he.symm,hf.symm⟩, ?_⟩
    intro m hp hq
    rcases m with ⟨y,z⟩|⟨x,z⟩|⟨x,y⟩ <;> simp [lineContains] at hp hq ⊢ <;> simp_all
  · refine ⟨.inr (.inl (a,c)), ⟨rfl,rfl⟩, ⟨hd.symm,hf.symm⟩, ?_⟩
    intro m hp hq
    rcases m with ⟨y,z⟩|⟨x,z⟩|⟨x,y⟩ <;> simp [lineContains] at hp hq ⊢ <;> simp_all
  · refine ⟨.inr (.inr (a,b)), ⟨rfl,rfl⟩, ⟨hd.symm,he.symm⟩, ?_⟩
    intro m hp hq
    rcases m with ⟨y,z⟩|⟨x,z⟩|⟨x,y⟩ <;> simp [lineContains] at hp hq ⊢ <;> simp_all

theorem every_line_has_edge (l : Line) :
    ∃ p q, boxAdjacent p q ∧ lineContains l p ∧ lineContains l q := by
  rcases l with ⟨y,z⟩|⟨x,z⟩|⟨x,y⟩
  · refine ⟨(0,y,z),(1,y,z),?_,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact Or.inl ⟨by change (0 : Fin 8) ≠ 1; decide,rfl,rfl⟩
  · refine ⟨(x,0,z),(x,1,z),?_,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact Or.inr (Or.inl ⟨rfl,by change (0 : Fin 20) ≠ 1; decide,rfl⟩)
  · refine ⟨(x,y,0),(x,y,1),?_,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
    exact Or.inr (Or.inr ⟨rfl,rfl,by change (0 : Fin 26) ≠ 1; decide⟩)

theorem line_sets_distinct (l m : Line)
    (h : ∀ p, lineContains l p ↔ lineContains m p) : l=m := by
  obtain ⟨p,q,he,hp,hq⟩ := every_line_has_edge l
  obtain ⟨k,_,_,hu⟩ := box_edge_unique_line p q he
  exact (hu l hp hq).trans (hu m ((h p).mp hp) ((h q).mp hq)).symm

#print axioms box_edge_unique_line
#print axioms every_line_has_edge
#print axioms line_sets_distinct

-- Negative controls: connected L-shape lacks a square; disconnected diagonal has local closure.
abbrev Demo := State 2 (fun _ => Bool)
def pt (a b : Bool) : Demo := fun i => if i.val = 0 then a else b

theorem demo_axis (i : Fin 2) : i = 0 ∨ i = 1 := by
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 := by omega
  rcases h with h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem pt_eta (x : Demo) : pt (x 0) (x 1) = x := by
  funext i
  rcases demo_axis i with h|h <;> subst i <;> rfl

theorem change0 (a b c : Bool) : Change 0 (pt a b) (pt c b) := by
  intro j h
  rcases demo_axis j with e|e
  · exact False.elim (h e)
  · subst j; rfl

theorem change1 (a b c : Bool) : Change 1 (pt a b) (pt a c) := by
  intro j h
  rcases demo_axis j with e|e
  · subst j; rfl
  · exact False.elim (h e)

def Lshape (x : Demo) : Prop := x 0 = false ∨ x 1 = false

theorem Lshape_connected (x : Demo) (h : Lshape x) :
    Reach Lshape (pt false false) x := by
  have hr : Lshape (pt false false) := Or.inl rfl
  rcases h with h0|h1
  · have e : x = pt false (x 1) := by
      rw [← h0]; exact (pt_eta x).symm
    rw [e]
    exact Reach.snoc (Reach.refl hr) (Or.inl rfl) 1 (change1 false false (x 1))
  · have e : x = pt (x 0) false := by
      rw [← h1]; exact (pt_eta x).symm
    rw [e]
    exact Reach.snoc (Reach.refl hr) (Or.inr rfl) 0 (change0 false false (x 0))

theorem Lshape_full_axes : ∀ i v, AxisProjection Lshape (pt false false) i v := by
  intro i v
  rcases demo_axis i with h|h
  · subst i
    exact ⟨pt v false, Lshape_connected _ (Or.inr rfl), rfl⟩
  · subst i
    exact ⟨pt false v, Lshape_connected _ (Or.inl rfl), rfl⟩

theorem Lshape_missing : ¬ Lshape (pt true true) := by
  unfold Lshape
  decide

theorem Lshape_not_square_closed : ¬ SquareClosed Lshape := by
  intro hs
  have h : Reach Lshape (pt false false) (pt true true) :=
    (component_product hs (Or.inl rfl) _).mpr (fun i => Lshape_full_axes i _)
  exact Lshape_missing (reach_members h).2

def Diagonal (x : Demo) : Prop := x 0 = x 1

theorem diagonal_change_trivial {x y : Demo} {j : Fin 2}
    (hx : Diagonal x) (hy : Diagonal y) (h : Change j x y) : x = y := by
  funext i
  unfold Diagonal at hx hy
  rcases demo_axis j with e|e
  · subst j
    have h1 := h 1 (by decide)
    rcases demo_axis i with e|e
    · subst i; exact hx.trans (h1.trans hy.symm)
    · subst i; exact h1
  · subst j
    have h0 := h 0 (by decide)
    rcases demo_axis i with e|e
    · subst i; exact h0
    · subst i; exact hx.symm.trans (h0.trans hy)

theorem diagonal_square_closed : SquareClosed Diagonal := by
  intro x y i j v hx hy hc _ hv
  rw [← diagonal_change_trivial hx hy hc]
  exact hv

theorem diagonal_reachable_equal {x y : Demo} (h : Reach Diagonal x y) : x=y := by
  induction h with
  | refl _ => rfl
  | @snoc y z hxy hz j hc ih =>
    exact ih.trans (diagonal_change_trivial (reach_members hxy).2 hz hc)

theorem diagonal_not_connected : ¬ Reach Diagonal (pt false false) (pt true true) := by
  intro hr
  have h := congrArg (fun p : Demo => p 0) (diagonal_reachable_equal hr)
  contradiction

theorem diagonal_full_global_axes :
    ∀ i (v : Bool), ∃ x : Demo, Diagonal x ∧ x i = v := by
  intro i v
  refine ⟨pt v v,rfl,?_⟩
  simp [pt]

-- Converse fails for arbitrary restricted moves even when the state set is a full product.
-- Axis 0 is always traversable, axis 1 only in the column with first coordinate false.
def RestrictedDemo (i : Fin 2) (x y : Demo) : Prop :=
  Change i x y ∧ (i=0 ∨ x 0=false)

theorem restricted_demo_reversible : RestrictedMoves.Reversible RestrictedDemo := by
  intro i x y h
  refine ⟨fun j hj => (h.1 j hj).symm,?_⟩
  rcases h.2 with hi|hx
  · exact Or.inl hi
  · by_cases hi : i=0
    · exact Or.inl hi
    · exact Or.inr ((h.1 0 (Ne.symm hi)).symm.trans hx)

theorem restricted_demo_coordinate : RestrictedMoves.CoordinateRespecting RestrictedDemo :=
  fun _ _ _ h => h.1

theorem restricted_demo_full (x : Demo) :
    RestrictedMoves.AllPath RestrictedDemo (pt false false) x := by
  have step1 : RestrictedDemo 1 (pt false false) (pt false (x 1)) :=
    ⟨change1 false false (x 1),Or.inr rfl⟩
  have step0 : RestrictedDemo 0 (pt false (x 1)) (pt (x 0) (x 1)) :=
    ⟨change0 false (x 1) (x 0),Or.inl rfl⟩
  rw [← pt_eta x]
  exact RestrictedMoves.Path.snoc
    (RestrictedMoves.Path.snoc (RestrictedMoves.Path.refl _) 1 trivial step1)
    0 trivial step0

theorem restricted_demo_not_diamond : ¬ RestrictedMoves.Diamond RestrictedDemo := by
  intro h
  have e0 : RestrictedDemo 0 (pt false false) (pt true false) :=
    ⟨change0 false false true,Or.inl rfl⟩
  have e1 : RestrictedDemo 1 (pt false false) (pt false true) :=
    ⟨change1 false false true,Or.inr rfl⟩
  obtain ⟨w, h1, _⟩ := h 0 1 _ _ _ (by decide) e0 e1
  rcases h1.2 with he|he
  · contradiction
  · contradiction

#print axioms restricted_demo_reversible
#print axioms restricted_demo_coordinate
#print axioms restricted_demo_full
#print axioms restricted_demo_not_diamond
#print axioms Lshape_connected
#print axioms Lshape_full_axes
#print axioms Lshape_not_square_closed
#print axioms diagonal_square_closed
#print axioms diagonal_not_connected
#print axioms diagonal_full_global_axes
#print axioms full_box_component
#print axioms from_to_box
#print axioms to_from_box
#print axioms box_decode_encode
#print axioms box_encode_decode
#print axioms line_decode_encode
#print axioms line_encode_decode
#print axioms concrete_counts
#print axioms component_product
#print axioms square_necessary
#print axioms square_iff_component_product
end ROVGRID.LocalCommutationReconstruction
