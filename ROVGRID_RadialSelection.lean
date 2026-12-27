import Mathlib

/-! Body-diagonal projection of a sign cube. The radial condition is an
explicit selection hypothesis, not an assertion about physical space. The
integer 3D projection is scaled by 3 to avoid rounding. -/
namespace ROVGRID.RadialSelection

def radialSq (d k : ℚ) : ℚ := 4*k*(d-k)/d

/-- The two coordinate classes have multiplicities d-k and k. Their
centering along the all-ones direction gives the squared radial norm. -/
theorem norm_from_counts (d k : ℚ) (hd : d ≠ 0) :
    (d-k)*(1-(d-2*k)/d)^2 + k*(-1-(d-2*k)/d)^2 = radialSq d k := by
  unfold radialSq
  field_simp [hd] <;> ring

theorem two_shells_select (d : ℚ) (hd : 3 ≤ d) :
    radialSq d 1 = radialSq d 2 ↔ d = 3 := by
  have hn : d ≠ 0 := by linarith
  constructor
  · intro h
    unfold radialSq at h
    field_simp [hn] at h
    linarith
  · intro h
    subst d
    norm_num [radialSq]

/-- All noncentral sign classes have equal radius iff d=3, for d≥3. -/
theorem uniform_shell_iff (d : ℕ) (hd : 3 ≤ d) :
    (∀ k : ℕ, 0 < k → k < d → radialSq (d : ℚ) (k : ℚ) = radialSq (d : ℚ) 1) ↔ d = 3 := by
  constructor
  · intro h
    have hq : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have he : radialSq (d : ℚ) 2 = radialSq (d : ℚ) 1 := by
      simpa using h 2 (by omega) (by omega)
    have hs := (two_shells_select (d : ℚ) hq).mp he.symm
    exact_mod_cast hs
  · intro h
    subst d
    intro k hk hkd
    interval_cases k <;> norm_num [radialSq]

/-- The d≥3 premise matters: d=2 has only one noncentral sign class. -/
theorem square_exception :
    ∀ k : ℕ, 0 < k → k < 2 → radialSq 2 (k : ℚ) = radialSq 2 1 := by
  intro k hk hkd
  interval_cases k <;> norm_num [radialSq]

abbrev V := ℤ × ℤ × ℤ
def cube : List V :=
  [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),
   (-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
def project (v : V) : V :=
  let (a,b,c) := v
  let s := a+b+c
  (3*a-s,3*b-s,3*c-s)
def dot (v w : V) : ℤ := v.1*w.1+v.2.1*w.2.1+v.2.2*w.2.2
def hexagon : List V :=
  [(2,2,-4),(-2,4,-2),(-4,2,2),(-2,-2,4),(2,-4,2),(4,-2,-2)]
def tetra : List V := cube.filter (fun v => v.1*v.2.1*v.2.2 == 1)

theorem projection_in_plane (v : V) :
    let w := project v
    w.1+w.2.1+w.2.2 = 0 := by
  rcases v with ⟨a,b,c⟩
  simp only [project]
  ring

theorem projected_vertices :
    cube.map project =
      [(0,0,0),(2,2,-4),(2,-4,2),(4,-2,-2),(-4,2,2),(-2,4,-2),(-2,-2,4),(0,0,0)] := by
  decide

theorem projected_count :
    cube.length = 8 ∧ (cube.map project).eraseDups.length = 7 ∧
    ((cube.map project).filter (fun v => v == (0,0,0))).length = 2 := by
  decide

theorem hexagon_geometry :
    hexagon.length = 6 ∧ hexagon.eraseDups.length = 6 ∧
    hexagon.all (fun v => (cube.map project).contains v && dot v v == 24) = true ∧
    (hexagon.zip (hexagon.drop 1 ++ hexagon.take 1)).all
      (fun p => dot p.1 p.2 == 12) = true := by
  decide

/-- Equal squared lengths 3 and off-diagonal inner product -1 give
normalized cosine -1/3 (not a numerical degree approximation). -/
theorem tetra_geometry :
    tetra.length = 4 ∧ tetra.eraseDups.length = 4 ∧
    tetra.all (fun v => dot v v == 3) = true ∧
    tetra.all (fun v => tetra.all (fun w => (v == w) || (dot v w == -1))) = true := by
  decide

theorem normalized_ratios :
    (-1 : ℚ)/3 = - (1/3) ∧ (12 : ℚ)/24 = 1/2 ∧
    (1 : ℚ)/(2^3-1) = 1/7 := by norm_num

theorem dimension_four_counterexample : radialSq 4 1 ≠ radialSq 4 2 := by
  norm_num [radialSq]

#print axioms norm_from_counts
#print axioms two_shells_select
#print axioms uniform_shell_iff
#print axioms square_exception
#print axioms projection_in_plane
#print axioms projected_vertices
#print axioms projected_count
#print axioms hexagon_geometry
#print axioms tetra_geometry
#print axioms normalized_ratios
#print axioms dimension_four_counterexample

end ROVGRID.RadialSelection
