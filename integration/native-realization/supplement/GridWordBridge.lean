import SimultaneousBridge

namespace ROVGRID.GridWordBridge
open ROVGRID.SpectralGeometricBridge ROVGRID.TensorSpectralBridge ROVGRID.SimultaneousBridge

def digit (q : Q4) : Fin 4 :=
  ⟨(if q.1 then 2 else 0) + (if q.2 then 1 else 0), by
    obtain ⟨a,b⟩ := q; cases a <;> cases b <;> decide⟩

def undigit (x : Fin 4) : Q4 := (decide (2 ≤ x.val), decide (x.val % 2 = 1))

theorem undigit_digit (q : Q4) : undigit (digit q) = q := by
  obtain ⟨a,b⟩ := q; cases a <;> cases b <;> decide

theorem digit_undigit (x : Fin 4) : digit (undigit x) = x := by
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
  rcases h with h | h | h | h
  · have he : x = (0 : Fin 4) := Fin.ext h
    subst x; decide
  · have he : x = (1 : Fin 4) := Fin.ext h
    subst x; decide
  · have he : x = (2 : Fin 4) := Fin.ext h
    subst x; decide
  · have he : x = (3 : Fin 4) := Fin.ext h
    subst x; decide

def encode : (n : Nat) → Word n → Fin (4^n)
  | 0, _ => ⟨0, by decide⟩
  | n+1, x => ⟨4*(encode n x.2).val + (digit x.1).val, by
      rw [Nat.pow_succ]
      have h₁ := (encode n x.2).isLt
      have h₂ := (digit x.1).isLt
      omega⟩

def decode : (n : Nat) → Fin (4^n) → Word n
  | 0, _ => ()
  | n+1, x =>
    (undigit ⟨x.val % 4, by omega⟩,
      decode n ⟨x.val / 4, by
        have h : x.val < 4^n * 4 := by simpa only [Nat.pow_succ] using x.isLt
        omega⟩)

theorem decode_encode (n : Nat) (x : Word n) : decode n (encode n x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    obtain ⟨q,y⟩ := x
    have h₁ : (4 * (encode n y).val + (digit q).val) % 4 = (digit q).val := by
      have h := (digit q).isLt
      omega
    have h₂ : (4 * (encode n y).val + (digit q).val) / 4 = (encode n y).val := by
      have h := (digit q).isLt
      omega
    simp only [encode,decode]
    have hq : (⟨(4 * (encode n y).val + (digit q).val) % 4, by omega⟩ : Fin 4) = digit q :=
      Fin.ext h₁
    have hy : (⟨(4 * (encode n y).val + (digit q).val) / 4, by
        have h := (encode n y).isLt
        have h' := (digit q).isLt
        omega⟩ : Fin (4^n)) = encode n y := Fin.ext h₂
    rw [hq,hy,undigit_digit,ih]

theorem encode_decode (n : Nat) (x : Fin (4^n)) : encode n (decode n x) = x := by
  induction n with
  | zero =>
    apply Fin.ext
    have h := x.isLt
    simp at h
    omega
  | succ n ih =>
    apply Fin.ext
    simp only [encode, decode, ih, digit_undigit]
    omega

def wordLift (m : Nat) (f : Grid (4^m)) : C m :=
  fun a b k => gridTransport (4^m) f (encode m a) (encode m b) k

def wordDrop (m : Nat) (f : C m) : Grid (4^m) :=
  gridRecover (4^m) (fun a b k => f (decode m a) (decode m b) k)

theorem lift_drop (m : Nat) (f : C m) : wordLift m (wordDrop m f) = f := by
  funext a b k
  obtain ⟨s,t⟩ := k
  simp [wordLift,wordDrop,gridTransport,gridRecover,
    fold_unfold_radius,fold_unfold_sign,decode_encode]

theorem drop_lift (m : Nat) (f : Grid (4^m)) : wordDrop m (wordLift m f) = f := by
  funext x y
  simp [wordLift,wordDrop,gridTransport,gridRecover,encode_decode,unfold_fold]

theorem lift_d4 (m : Nat) (f : Grid (4^m)) :
    wordLift m (gridD4 (4^m) f) = d4sum (wordLift m f) := by
  funext a b k
  unfold wordLift
  rw [grid_transport_d4]
  rfl

-- The graph on the ordinary square produced by changing one quaternary
-- coordinate of either folded radius or the two central signs together.
def gridHamming (m : Nat) (f : Grid (4^m)) : Grid (4^m) :=
  wordDrop m (G m (wordLift m f))

def toSpectrum (m : Nat) (f : Grid (4^m)) : C m := U m (wordLift m f)
def fromSpectrumScaled (m : Nat) (f : C m) : Grid (4^m) := wordDrop m (V m f)

theorem transform_grid_d4 (m : Nat) (f : Grid (4^m)) :
    toSpectrum m (gridD4 (4^m) f) = contrastClosure (toSpectrum m f) := by
  rw [toSpectrum,lift_d4,U_d4]
  rfl

-- The same U gives a map from the spectral coordinates onto actual
-- geometric coordinates, with a common exact inverse scale.
def toGrid (m : Nat) (f : C m) : Grid (4^m) := wordDrop m (U m f)

theorem actual_hamming (m : Nat) (f : C m) :
    gridHamming m (toGrid m f) = toGrid m (H m f) := by
  simp only [gridHamming,toGrid,lift_drop,U_H]

-- Both directions of the D4 conjugacy, checked independently.
theorem bridge_closure (m : Nat) (f : C m) :
    bridge (contrastClosure f) = d4sum (bridge f) := by
  funext a b k
  obtain ⟨s,t⟩ := k
  cases s <;> cases t <;>
    simp [bridge,contrastClosure,d4sum,sum4,walsh,z] <;> omega

theorem outer_d4 (m : Nat) (f : C m) :
    outerW m (d4sum f) = d4sum (outerW m f) := by
  funext a b k
  simp only [outerW,leftW,rightW,d4sum,sum4,Fourier_add]
  rw [Fourier_swap m m (fun u v => f v u (false,false)) a b,
    Fourier_swap m m (fun u v => f v u (false,true)) a b,
    Fourier_swap m m (fun u v => f v u (true,false)) a b,
    Fourier_swap m m (fun u v => f v u (true,true)) a b]

theorem U_closure (m : Nat) (f : C m) :
    U m (contrastClosure f) = d4sum (U m f) := by
  change outerW m (bridge (contrastClosure f)) = d4sum (outerW m (bridge f))
  rw [bridge_closure,outer_d4]

theorem actual_d4 (m : Nat) (f : C m) :
    gridD4 (4^m) (toGrid m f) = toGrid m (contrastClosure f) := by
  have hh := congrArg (wordDrop m) (lift_d4 m (toGrid m f))
  simp only [drop_lift,toGrid,lift_drop] at hh
  simp only [toGrid,U_closure]
  exact hh

def recoverGridScaled (m : Nat) (f : Grid (4^m)) : C m := V m (wordLift m f)

theorem recover_toGrid_scaled (m : Nat) (f : C m) :
    recoverGridScaled m (toGrid m f) =
      scalar ((4:Int)^m) (scalar ((4:Int)^m) (scalar 4 f)) := by
  simp only [recoverGridScaled,toGrid,lift_drop,VU]

def gridScalar (N : Nat) (r : Int) (f : Grid N) : Grid N := fun x y => r * f x y

theorem wordDrop_scale (m : Nat) (r : Int) (f : C m) :
    wordDrop m (scalar r f) = gridScalar (4^m) r (wordDrop m f) := rfl

theorem toGrid_recover_scaled (m : Nat) (f : Grid (4^m)) :
    toGrid m (recoverGridScaled m f) =
      gridScalar (4^m) 4 (gridScalar (4^m) ((4:Int)^m)
        (gridScalar (4^m) ((4:Int)^m) f)) := by
  simp only [toGrid,recoverGridScaled,UV,wordDrop_scale,drop_lift]

-- Core source's blockWeight on Fin 16; the word code derives the same type
-- of weights, not only the same multiset of six eigenvalues.
def sourceBlockWeight (a : Fin 16) : Nat :=
    (if a.val / 4 = 0 then 0 else 1) + (if a.val % 4 = 0 then 0 else 1)

theorem weight2_exact_dictionary (x : Word 2) :
    weight 2 x = (sourceBlockWeight (encode 2 x) : Int) := by
  obtain ⟨⟨a,b⟩,⟨⟨c,d⟩,e⟩⟩ := x
  cases e
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem H_matches_source_at_level_two (f : C 2) (a b : Word 2) (k : Q4) :
    H 2 f a b k = (15-4*((sourceBlockWeight (encode 2 a) : Int) +
      (sourceBlockWeight (encode 2 b) : Int) + (if k = z then 0 else 1))) * f a b k := by
  rw [H_formula,weight2_exact_dictionary,weight2_exact_dictionary]
  rfl

-- A concrete negative control: the actual graph has a long jump across two
-- square-grid coordinates.  It is NOT the ordinary nearest-neighbor graph.
def delta (N : Nat) (p q : Fin (N+N)) : Grid N :=
  fun x y => if x=p ∧ y=q then 1 else 0

theorem long_jump_on_square :
    gridHamming 1 (delta 4 (2 : Fin 8) (0 : Fin 8)) (0 : Fin 8) (0 : Fin 8) = 1 := by
  decide

theorem ordinary_neighbor_excludes_long_jump :
    ¬ ((2:Nat)=0+1 ∨ 0=2+1) := by decide

theorem full_simultaneous_geometric_realization (m : Nat) (f : C m) :
    gridD4 (4^m) (toGrid m f) = toGrid m (contrastClosure f) ∧
    gridHamming m (toGrid m f) = toGrid m (H m f) ∧
    recoverGridScaled m (toGrid m f) =
      scalar ((4:Int)^m) (scalar ((4:Int)^m) (scalar 4 f)) :=
  ⟨actual_d4 m f, actual_hamming m f, recover_toGrid_scaled m f⟩

#print axioms bridge_closure
#print axioms outer_d4
#print axioms U_closure
#print axioms actual_d4
#print axioms recover_toGrid_scaled
#print axioms toGrid_recover_scaled
#print axioms weight2_exact_dictionary
#print axioms H_matches_source_at_level_two
#print axioms long_jump_on_square
#print axioms ordinary_neighbor_excludes_long_jump
#print axioms full_simultaneous_geometric_realization
#print axioms decode_encode
#print axioms encode_decode
#print axioms lift_drop
#print axioms drop_lift
#print axioms lift_d4
#print axioms transform_grid_d4
#print axioms actual_hamming
end ROVGRID.GridWordBridge
