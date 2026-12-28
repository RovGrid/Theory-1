import OrbitReconstruction

namespace ROVGRID.ProjectedEvolution
open ROVGRID.SpectralGeometricBridge ROVGRID.TensorSpectralBridge
open ROVGRID.SimultaneousBridge ROVGRID.GridWordBridge ROVGRID.OrbitReconstruction

theorem H_closure_commute (m : Nat) (f : C m) :
    H m (contrastClosure f) = contrastClosure (H m f) := by
  funext a b k
  by_cases h : k=z
  · subst k
    simp [H,plus,dl,dr,dc,contrastClosure,eigen]
    grind
  · simp [H,plus,dl,dr,dc,contrastClosure,h]

theorem adjacency_scale (n : Nat) (r : Int) (f : Word n → Int) (x : Word n) :
    adjacency n (fun y => r*f y) x = r*adjacency n f x := by
  induction n with
  | zero => simp [adjacency]
  | succ n ih => simp [adjacency,localAdj,sum4,ih,Int.mul_add,Int.mul_sub]

theorem G_scale (m : Nat) (r : Int) (f : C m) :
    G m (scalar r f) = scalar r (G m f) := by
  funext a b k
  simp [G,plus,al,ar,ac,scalar,adjacency_scale,localAdj,sum4,Int.mul_add,Int.mul_sub]

theorem D_scale (m : Nat) (r : Int) (f : C m) :
    d4sum (scalar r f) = scalar r (d4sum f) := by
  funext a b k
  simp [scalar,d4sum,sum4,Int.mul_add]

theorem G_D4_on_U (m : Nat) (f : C m) :
    G m (d4sum (U m f)) = d4sum (G m (U m f)) := by
  rw [← U_closure,← U_H,H_closure_commute,U_closure,U_H]

theorem scalar_injective (m : Nat) (r : Int) (hr : r≠0)
    (f g : C m) (h : scalar r f = scalar r g) : f=g := by
  funext a b k
  have q := congrFun (congrFun (congrFun h a) b) k
  exact (Int.mul_eq_mul_left_iff hr).mp q

theorem G_D4 (m : Nat) (f : C m) : G m (d4sum f) = d4sum (G m f) := by
  have h := G_D4_on_U m (V m f)
  rw [UV] at h
  simp only [D_scale,G_scale] at h
  have hp : (4:Int)^m ≠ 0 := Int.pow_ne_zero (by decide)
  exact scalar_injective m _ hp _ _
    (scalar_injective m _ hp _ _ (scalar_injective m 4 (by decide) _ _ h))

theorem gridHamming_commutes_D4 (m : Nat) (f : Grid (4^m)) :
    gridHamming m (gridD4 (4^m) f) = gridD4 (4^m) (gridHamming m f) := by
  have h : wordLift m (gridHamming m (gridD4 (4^m) f)) =
      wordLift m (gridD4 (4^m) (gridHamming m f)) := by
    simp only [gridHamming,lift_drop,lift_d4,G_D4]
  have hh := congrArg (wordDrop m) h
  simpa only [drop_lift] using hh

def uniformGrid (N : Nat) (μ : Means N) : Grid N :=
  fun x y => μ (foldRadius N x) (foldRadius N y)

theorem D4_as_uniform_mean (N : Nat) (f : Grid N) :
    gridD4 N f = uniformGrid N (gridMean N f) := by
  have h := congrArg (gridRecover N) (grid_transport_d4 N f)
  rw [transport_inverse] at h
  exact h

-- A projected dynamical law defined solely on the mean coordinates.
-- It does not access or assume the hidden residual values.
def projectedStep (m : Nat) (μ : Means (4^m)) : Means (4^m) :=
  fun a b => gridHamming m (uniformGrid (4^m) μ)
    (unfoldCoord (4^m) a false) (unfoldCoord (4^m) b false)

theorem projected_evolution (m : Nat) (f : Grid (4^m)) :
    gridMean (4^m) (gridHamming m f) = projectedStep m (gridMean (4^m) f) := by
  have h := (gridHamming_commutes_D4 m f).symm
  rw [D4_as_uniform_mean,D4_as_uniform_mean] at h
  funext a b
  have hh := congrFun (congrFun h (unfoldCoord (4^m) a false)) (unfoldCoord (4^m) b false)
  simpa only [uniformGrid,fold_unfold_radius,projectedStep] using hh

theorem same_shape_same_evolution (m : Nat) (f g : Grid (4^m))
    (h : gridMean (4^m) f = gridMean (4^m) g) :
    gridMean (4^m) (gridHamming m f) = gridMean (4^m) (gridHamming m g) := by
  rw [projected_evolution,projected_evolution,h]

def iterate {X : Type} (T : X→X) : Nat→X→X
  | 0, x => x
  | n+1, x => T (iterate T n x)

theorem projected_evolution_all_time (m t : Nat) (f : Grid (4^m)) :
    gridMean (4^m) (iterate (gridHamming m) t f) =
      iterate (projectedStep m) t (gridMean (4^m) f) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate,projected_evolution,ih]

theorem same_shape_all_time (m t : Nat) (f g : Grid (4^m))
    (h : gridMean (4^m) f = gridMean (4^m) g) :
    gridMean (4^m) (iterate (gridHamming m) t f) =
      gridMean (4^m) (iterate (gridHamming m) t g) := by
  rw [projected_evolution_all_time,projected_evolution_all_time,h]

-- Initial data supported in the kernel never enters the visible mean
-- component.  Zero is preserved by the linear evolution.
theorem kernel_preserved (m : Nat) (f : Grid (4^m))
    (h : ∀ a b, gridMean (4^m) f a b = 0) :
    ∀ a b, gridMean (4^m) (gridHamming m f) a b = 0 := by
  have hz : ∀ x y, gridD4 (4^m) f x y = 0 :=
    (kernel_iff_zero_means (4^m) f).mpr h
  have hz' : gridD4 (4^m) f = fun _ _ => 0 := by
    funext x y; exact hz x y
  apply (kernel_iff_zero_means (4^m) (gridHamming m f)).mp
  rw [← gridHamming_commutes_D4,hz']
  intro x y
  -- Prove zero preservation without appealing to an external solver.
  have zAdj (n : Nat) (p : Word n) : adjacency n (fun _ => 0) p = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [adjacency,localAdj,sum4,ih]
  simp [gridHamming,wordLift,wordDrop,gridTransport,gridRecover,G,plus,al,ar,ac,localAdj,sum4,zAdj]

-- Explicit evolution law on the orbit means, avoiding expansion to the grid:
-- two m-letter Hamming operators and a uniform central contribution.
theorem projectedStep_formula (m : Nat) (μ : Means (4^m)) (a b : Word m) :
    projectedStep m μ (encode m a) (encode m b) =
      adjacency m (fun u => μ (encode m u) (encode m b)) a +
      adjacency m (fun v => μ (encode m a) (encode m v)) b +
      3 * μ (encode m a) (encode m b) := by
  simp [projectedStep,gridHamming,wordDrop,gridRecover,wordLift,uniformGrid,
    gridTransport,fold_unfold_radius,fold_unfold_sign,decode_encode,
    G,plus,al,ar,ac,localAdj,sum4]
  omega

theorem symmetry_remains (m : Nat) (μ : Means (4^m)) (h : SymMeans μ) :
    SymMeans (projectedStep m μ) := by
  intro x y
  let a := decode m x
  let b := decode m y
  have hx : encode m a = x := encode_decode m x
  have hy : encode m b = y := encode_decode m y
  rw [← hx,← hy,projectedStep_formula,projectedStep_formula]
  have h1 : (fun u => μ (encode m u) (encode m b)) =
      (fun u => μ (encode m b) (encode m u)) := by
    funext u; exact h _ _
  have h2 : (fun u => μ (encode m a) (encode m u)) =
      (fun u => μ (encode m u) (encode m a)) := by
    funext u; exact h _ _
  rw [h1,h2,h (encode m a) (encode m b)]
  omega

theorem adjacency_constant (n : Nat) (c : Int) (x : Word n) :
    adjacency n (fun _ => c) x = (3*(n:Int))*c := by
  induction n with
  | zero => simp [adjacency]
  | succ n ih =>
    simp only [adjacency,localAdj,sum4,ih]
    grind

theorem uniform_growth_eigen (m : Nat) (c : Int) (x y : Fin (4^m)) :
    projectedStep m (fun _ _ => c) x y = (3*(2*(m:Int)+1))*c := by
  have hx := encode_decode m x
  have hy := encode_decode m y
  rw [← hx,← hy,projectedStep_formula,adjacency_constant,adjacency_constant]
  grind

-- All spectral eigenvalues are odd: the ambient and quotient time step
-- defined by this operator has no zero eigenvalue at any growth level.
theorem eigen_ne_zero (m : Nat) (a b : Word m) (k : Q4) :
    3*(2*(m:Int)+1) -
      4*(weight m a + weight m b + (if k=z then 0 else 1)) ≠ 0 := by omega

theorem H_injective (m : Nat) : Function.Injective (H m) := by
  intro f g h
  funext a b k
  have hh := congrFun (congrFun (congrFun h a) b) k
  rw [H_formula,H_formula] at hh
  exact (Int.mul_eq_mul_left_iff (eigen_ne_zero m a b k)).mp hh

theorem U_injective (m : Nat) : Function.Injective (U m) := by
  intro f g h
  have hh := congrArg (V m) h
  rw [VU,VU] at hh
  have hp : (4:Int)^m ≠ 0 := Int.pow_ne_zero (by decide)
  exact scalar_injective m 4 (by decide) _ _
    (scalar_injective m _ hp _ _ (scalar_injective m _ hp _ _ hh))

theorem V_injective (m : Nat) : Function.Injective (V m) := by
  intro f g h
  have hh := congrArg (U m) h
  rw [UV,UV] at hh
  have hp : (4:Int)^m ≠ 0 := Int.pow_ne_zero (by decide)
  exact scalar_injective m _ hp _ _
    (scalar_injective m _ hp _ _ (scalar_injective m 4 (by decide) _ _ hh))

theorem G_injective (m : Nat) : Function.Injective (G m) := by
  intro f g h
  have hh : G m (U m (V m f)) = G m (U m (V m g)) := by
    rw [UV,UV]
    simp only [G_scale,h]
  rw [← U_H,← U_H] at hh
  exact V_injective m (H_injective m (U_injective m hh))

theorem gridHamming_injective (m : Nat) : Function.Injective (gridHamming m) := by
  intro f g h
  have hh := congrArg (wordLift m) h
  simp only [gridHamming,lift_drop] at hh
  have hfg := congrArg (wordDrop m) (G_injective m hh)
  simpa only [drop_lift] using hfg

theorem uniform_evolution (m : Nat) (μ : Means (4^m)) :
    gridHamming m (uniformGrid (4^m) μ) = uniformGrid (4^m) (projectedStep m μ) := by
  funext x y
  simp [gridHamming,uniformGrid,projectedStep,wordDrop,gridRecover,wordLift,gridTransport,
    fold_unfold_radius,fold_unfold_sign,G,plus,al,ar,ac,localAdj,sum4]
  <;> omega

theorem projectedStep_injective (m : Nat) : Function.Injective (projectedStep m) := by
  intro μ ν h
  have hh : gridHamming m (uniformGrid (4^m) μ) =
      gridHamming m (uniformGrid (4^m) ν) := by
    rw [uniform_evolution,uniform_evolution,h]
  have h' := gridHamming_injective m hh
  funext a b
  have h'' := congrFun (congrFun h' (unfoldCoord (4^m) a false)) (unfoldCoord (4^m) b false)
  simpa only [uniformGrid,fold_unfold_radius] using h''

#print axioms eigen_ne_zero
#print axioms H_injective
#print axioms G_injective
#print axioms gridHamming_injective
#print axioms projectedStep_injective
#print axioms projectedStep_formula
#print axioms symmetry_remains
#print axioms uniform_growth_eigen
#print axioms H_closure_commute
#print axioms G_D4
#print axioms gridHamming_commutes_D4
#print axioms projected_evolution
#print axioms same_shape_same_evolution
#print axioms projected_evolution_all_time
#print axioms same_shape_all_time
#print axioms kernel_preserved
end ROVGRID.ProjectedEvolution
