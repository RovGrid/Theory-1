import VesselCyclic
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace ROVGRID.Vessels

-- All data are integer fifths of the original 21-unit vessel.
abbrev Coord := Nat × Nat × Nat
abbrev Voxel := Coord × Int
def vessel3 : List Voxel :=
 [((0,0,0),20),((0,1,0),1),((0,1,1),4),
  ((1,1,1),15),((1,2,1),2),((1,2,2),8),((2,2,2),5),
  ((3,2,2),8),((3,2,3),2),((3,3,3),15),
  ((4,3,3),4),((4,3,4),1),((4,4,4),20)]

def xy (v : Voxel) : Nat × Nat := (v.1.1,v.1.2.1)
def xz (v : Voxel) : Nat × Nat := (v.1.1,v.1.2.2)
def yz (v : Voxel) : Nat × Nat := v.1.2
def gridKeys (a : Nat) : List (Nat × Nat) :=
  (List.range a).flatMap (fun i => (List.range a).map (fun j => (i,j)))

def projectionMatrix (n : Nat) (f : Voxel → Nat × Nat) (v : List Voxel) : List (List Int) :=
  (List.range n).map (fun i => (List.range n).map (fun j => fiberWeight f Prod.snd (i,j) v))

def originalMatrix5 : List (List Int) :=
  [[20,5,0,0,0],[0,15,10,0,0],[0,0,5,0,0],[0,0,10,15,0],[0,0,0,5,20]]

theorem original_return_exact : projectionMatrix 5 xy vessel3=originalMatrix5 := by decide
theorem original_total_exact : totalWeight Prod.snd vessel3=105 := by decide
theorem original_13_cells : vessel3.length=13 := by decide
theorem original_center_preserved : fiberWeight Prod.fst Prod.snd (2,2,2) vessel3=5 := by decide
theorem original_three_totals :
    totalFibers xy Prod.snd vessel3 (gridKeys 5)=105 ∧
    totalFibers xz Prod.snd vessel3 (gridKeys 5)=105 ∧
    totalFibers yz Prod.snd vessel3 (gridKeys 5)=105 := by decide
theorem original_xz_matrix : projectionMatrix 5 xz vessel3 =
  [[21,4,0,0,0],[0,17,8,0,0],[0,0,5,0,0],[0,0,8,17,0],[0,0,0,4,21]] := by decide
theorem original_yz_matrix : projectionMatrix 5 yz vessel3 =
  [[20,0,0,0,0],[1,19,0,0,0],[0,2,21,2,0],[0,0,0,19,1],[0,0,0,0,20]] := by decide

def parityA : List Voxel := [((0,0,0),1),((0,1,1),1),((1,0,1),1),((1,1,0),1)]
def parityB : List Voxel := [((0,0,1),1),((0,1,0),1),((1,0,0),1),((1,1,1),1)]
theorem three_projections_not_injective :
    parityA ≠ parityB ∧
    projectionMatrix 5 xy parityA=projectionMatrix 5 xy parityB ∧
    projectionMatrix 5 xz parityA=projectionMatrix 5 xz parityB ∧
    projectionMatrix 5 yz parityA=projectionMatrix 5 yz parityB := by decide
theorem parity_shapes_differ_at_origin :
    fiberWeight Prod.fst Prod.snd (0,0,0) parityA=1 ∧
    fiberWeight Prod.fst Prod.snd (0,0,0) parityB=0 := by decide

-- A monotone unit step is exactly one of the three coordinate increments.
inductive Step where
  | X | Y | Z
  deriving DecidableEq, Repr

def advance (p : Coord) (s : Step) : Coord :=
  match s with
  | .X => (p.1+1,p.2.1,p.2.2)
  | .Y => (p.1,p.2.1+1,p.2.2)
  | .Z => (p.1,p.2.1,p.2.2+1)

def pathPoints (p : Coord) : List Step → List Coord
  | [] => [p]
  | s::ss => p :: pathPoints (advance p s) ss

def coordSum (p : Coord) : Nat := p.1+p.2.1+p.2.2
theorem unit_step_size (p : Coord) (s : Step) : coordSum (advance p s)=coordSum p+1 := by
  cases s <;> simp [coordSum,advance] <;> omega

theorem path_size (p : Coord) (s : List Step) : (pathPoints p s).length=s.length+1 := by
  induction s generalizing p with
  | nil => rfl
  | cons s ss ih => simp [pathPoints,ih]

theorem path_endpoint_size (p : Coord) (s : List Step) :
    coordSum (s.foldl advance p)=coordSum p+s.length := by
  induction s generalizing p with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldl_cons,List.length_cons,ih,unit_step_size]
    omega

theorem cube_path_count_cells (a : Nat) (s : List Step)
    (h : s.foldl advance (0,0,0)=(a,a,a)) :
    (pathPoints (0,0,0) s).length=3*a+1 := by
  have q := path_endpoint_size (0,0,0) s
  rw [h] at q
  simp [coordSum] at q
  rw [path_size]
  omega

-- An exact combinatorial count by assigning the positions of X and Y;
-- the remaining positions are Z, using binom's Pascal recurrence.
def pathCount (x y z : Nat) : Nat := binom (x+y+z) x * binom (y+z) y
theorem cube_path_counts_example :
    pathCount 4 4 4=34650 ∧
    pathCount 2 2 2=90 ∧
    (pathCount 2 2 2)^2=8100 := by decide

-- The ordered 2D trace retains vertical dwell numbers. A representation
-- as blocks of Z steps interleaved with X/Y moves is explicitly invertible.
inductive PlanarStep where
 | X | Y
 deriving DecidableEq, Repr
def liftStep (p : PlanarStep) : Step :=
  match p with | .X => .X | .Y => .Y

def encodeDwell : List Step → Nat × List (PlanarStep × Nat)
 | [] => (0,[])
 | .Z::ss => let t := encodeDwell ss; (t.1+1,t.2)
 | .X::ss => let t := encodeDwell ss; (0,(.X,t.1)::t.2)
 | .Y::ss => let t := encodeDwell ss; (0,(.Y,t.1)::t.2)

def decodeDwell (n : Nat) (tail : List (PlanarStep × Nat)) : List Step :=
  List.replicate n .Z ++ tail.flatMap (fun q => liftStep q.1 :: List.replicate q.2 .Z)

theorem dwell_roundtrip (s : List Step) :
    decodeDwell (encodeDwell s).1 (encodeDwell s).2=s := by
  induction s with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | X => simpa [encodeDwell,decodeDwell,liftStep] using congrArg (List.cons Step.X) ih
    | Y => simpa [encodeDwell,decodeDwell,liftStep] using congrArg (List.cons Step.Y) ih
    | Z => simpa [encodeDwell,decodeDwell,List.replicate_succ] using congrArg (List.cons Step.Z) ih

theorem dwell_encoding_injective (u v : List Step) (h : encodeDwell u=encodeDwell v) : u=v := by
  have hu := dwell_roundtrip u
  have hv := dwell_roundtrip v
  rw [h] at hu
  exact hu.symm.trans hv

theorem shell_growth_4_to_5 : (5:Nat)^3-4^3=61 ∧ 61=3*4^2+3*4+1 := by decide

end ROVGRID.Vessels
