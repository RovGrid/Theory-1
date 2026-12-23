import Mathlib
import ROVGRID_AffineCubeE8

/-!
D4 orbit representatives of the 32 by 32 board and an explicit bijection
from its off-diagonal triangle to the antipodal root axes of the existing
affine-code Construction A model of E8. Integer coordinates are scaled by
sqrt(2), hence squared norm 4. No claim of global D4/E8 equivariance.
-/
namespace ROVGRID.D4E8Frames
open ROVGRID.AffineCubeE8
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Cell := Nat × Nat
abbrev Root := List Int

def square : List Cell :=
  (List.range 32).flatMap fun x => (List.range 32).map fun y => (x,y)

def triangle : List Cell :=
  (List.range 16).flatMap fun x =>
    ((List.range 16).filter fun y => x ≤ y).map fun y => (x,y)

def diagonal : List Cell := triangle.filter fun p => p.1 == p.2
def offDiagonal : List Cell := triangle.filter fun p => p.1 < p.2

def foldCoord (x : Nat) : Nat := min x (31-x)
def representative (p : Cell) : Cell :=
  (min (foldCoord p.1) (foldCoord p.2), max (foldCoord p.1) (foldCoord p.2))

def moves (p : Cell) : List Cell :=
  let x := p.1
  let y := p.2
  [(x,y),(31-x,y),(x,31-y),(31-x,31-y),
   (y,x),(31-y,x),(y,31-x),(31-y,31-x)]

def differences : List Nat := (List.range 15).map (· + 1)
def xorPairs (d : Nat) : List Cell :=
  offDiagonal.filter fun p => Nat.xor p.1 p.2 == d

theorem square_triangle_counts :
    square.length = 1024 ∧ triangle.length = 136 ∧
    diagonal.length = 16 ∧ offDiagonal.length = 120 := by decide +kernel

-- The representative is in the original orbit, constant along that orbit,
-- and each triangle cell is its own representative and on the original board.
theorem orbit_certificate :
    square.all (fun p =>
      (triangle.contains (representative p)) &&
      ((moves p).contains (representative p)) &&
      (moves p).all (fun q => representative q == representative p)) = true ∧
    triangle.all (fun p => square.contains p && representative p == p) = true := by
  decide +kernel

def support (a : Nat) : List Nat :=
  (List.range 8).filter fun v => bit (mask ⟨a % 16, Nat.mod_lt _ (by decide)⟩).val v == 1

def coordinateAxis (i : Nat) : Root :=
  (List.range 8).map fun v => if v = i then 2 else 0

def signParity (s : Nat) : Nat :=
  ((List.range 4).map fun i => bit s i).sum % 2

def signedSupport (a s : Nat) : Root :=
  (List.range 8).map fun v =>
    if (support a).contains v then
      if bit s ((support a).filter fun w => w < v).length = 0 then 1 else -1
    else 0

def negateRoot (r : Root) : Root := r.map fun x => -x
def antipodes (r : Root) : List Root := [r,negateRoot r]

-- Frame 1: eight coordinate axes. Frames 2..15: seven complementary
-- affine support pairs, each split by sign parity. Fix the first sign
-- positive to choose one root of each antipodal pair.
def frameAxes (d : Nat) : List Root :=
  if d = 1 then (List.range 8).map coordinateAxis
  else
    let a := 1+(d-2)/2
    let p := (d-2)%2
    [a,a+8].flatMap fun b =>
      ((List.range 16).filter fun s => bit s 0 == 0 && signParity s == p).map
        (signedSupport b)

def pairedAxes (d : Nat) : List (Cell × Root) := (xorPairs d).zip (frameAxes d)
def bridge : List (Cell × Root) := differences.flatMap pairedAxes
def allAxes : List Root := differences.flatMap frameAxes
def allRoots : List Root := allAxes.flatMap antipodes

-- Independently enumerate every norm-four vector in the existing
-- Construction A support model: ±2e_i and all signs on weight-four codewords.
def referenceRoots : List Root :=
  ((List.range 8).map coordinateAxis).flatMap antipodes ++
    (((List.range 16).filter fun a => (support a).length == 4).flatMap fun a =>
      (List.range 16).map (signedSupport a))

def inner (r s : Root) : Int := (List.zipWith (· * ·) r s).sum

def orthogonalFrame (f : List Root) : Bool :=
  (List.range f.length).all fun i =>
    (List.range f.length).all fun j =>
      decide (i ≥ j ∨ inner f[i]! f[j]! = 0)

theorem xor_partition :
    differences.all (fun d => (xorPairs d).length == 8) = true ∧
    (differences.flatMap xorPairs).Nodup ∧
    offDiagonal.all (fun p => (differences.flatMap xorPairs).contains p) = true := by
  decide +kernel

theorem frame_sizes :
    differences.all (fun d => (frameAxes d).length == 8) = true ∧
    allAxes.length = 120 := by decide +kernel

theorem triangle_axis_bijection :
    bridge.length = 120 ∧ (bridge.map Prod.fst).Nodup ∧
    (bridge.map Prod.snd).Nodup ∧
    offDiagonal.all (fun p => (bridge.map Prod.fst).contains p) = true ∧
    allAxes.all (fun r => (bridge.map Prod.snd).contains r) = true := by
  decide +kernel

theorem norm_certificate :
    allRoots.all (fun r => r.length == 8 && inner r r == 4) = true := by
  decide +kernel

theorem orthogonality_certificate :
    differences.all (fun d => orthogonalFrame (frameAxes d)) = true ∧
    (differences.map (fun d => (frameAxes d).length * ((frameAxes d).length-1) / 2)).sum = 420 := by
  decide +kernel

theorem root_coverage :
    allRoots.length = 240 ∧ allRoots.Nodup ∧ referenceRoots.length = 240 ∧
    referenceRoots.all (fun r => allRoots.contains r) = true ∧
    allRoots.all (fun r => referenceRoots.contains r) = true := by
  decide +kernel

theorem bridge_count :
    allRoots.length = 2 * offDiagonal.length ∧
    square.length - triangle.length = 888 := by decide +kernel

#print axioms square_triangle_counts
#print axioms orbit_certificate
#print axioms xor_partition
#print axioms frame_sizes
#print axioms triangle_axis_bijection
#print axioms norm_certificate
#print axioms orthogonality_certificate
#print axioms root_coverage
#print axioms bridge_count
end ROVGRID.D4E8Frames
