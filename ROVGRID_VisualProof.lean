import Mathlib
import ProofWidgets.Data.Svg
import ProofWidgets.Component.HtmlDisplay

/-! ROVGRID visual proof: the certified data below is the single source
for the triangle displayed in the Lean InfoView. Rendering is not a proof. -/
namespace ROVGRID.VisualProof

def base : ℕ := 35 * 24
def height : ℕ := 12 * 24
def hypotenuse : ℕ := 37 * 24

def pointA : ℤ × ℤ := (0, 0)
def pointB : ℤ × ℤ := (base, 0)
def pointC : ℤ × ℤ := (base, height)

def squaredDistance (p q : ℤ × ℤ) : ℤ :=
  (q.1 - p.1)^2 + (q.2 - p.2)^2

theorem edge_lengths :
    squaredDistance pointA pointB = (base : ℤ)^2 ∧
    squaredDistance pointB pointC = (height : ℤ)^2 ∧
    squaredDistance pointA pointC = (hypotenuse : ℤ)^2 := by decide

theorem right_angle :
    (pointA.1 - pointB.1)*(pointC.1 - pointB.1) +
    (pointA.2 - pointB.2)*(pointC.2 - pointB.2) = 0 := by decide

theorem nondegenerate : 0 < base ∧ 0 < height := by decide

#print axioms edge_lengths
#print axioms right_angle
#print axioms nondegenerate

open ProofWidgets Svg

private def frame : Frame where
  xmin := 0
  ymin := 0
  xSize := 1000
  width := 600
  height := 400

private def screenPoint (p : ℤ × ℤ) : Float × Float :=
  (p.1.toFloat + 60, p.2.toFloat + 60)

private def triangle : Svg frame :=
  { elements := #[
      polygon #[screenPoint pointA, screenPoint pointB, screenPoint pointC]
        |>.setFill (0.08, 0.32, 0.62)
        |>.setStroke (0.34, 0.61, 0.88) (.px 2),
      text ((480 : Float), (35 : Float)) (toString base) (.px 16)
        |>.setFill (0.5, 0.5, 0.5),
      text ((920 : Float), (200 : Float)) (toString height) (.px 16)
        |>.setFill (0.5, 0.5, 0.5),
      text ((420 : Float), (240 : Float)) (toString hypotenuse) (.px 16)
        |>.setFill (0.5, 0.5, 0.5)
    ] }

#html triangle.toHtml

end ROVGRID.VisualProof
