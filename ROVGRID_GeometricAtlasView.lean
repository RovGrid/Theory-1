import ROVGRID_GeometricAtlas
import ProofWidgets.Data.Svg
import ProofWidgets.Component.HtmlDisplay

/-! Visual projections of the exact source data. 2D projections of higher
dimensional objects are labelled as projections, not metric embeddings. -/
namespace ROVGRID.GeometricAtlasView

open ProofWidgets Svg

private def frame : Frame where
  xmin := 0
  ymin := 0
  xSize := 660
  width := 660
  height := 340

private def cell : Svg frame :=
  { elements := (ROVGRID.GeometricAtlas.distinctionVertices.map fun p =>
      circle (80+p.1.toFloat*170,80+p.2.toFloat*170) (.px 8)
        |>.setFill (0.08,0.32,0.62)).toArray }

#html cell.toHtml

private def binaryGrid : Svg frame :=
  { elements := (ROVGRID.BooleanDistinction.states.map fun n =>
      let p := ROVGRID.GeometricAtlas.stateXY n
      circle (20+p.1.toFloat*9,20+p.2.toFloat*9) (.px 4)
        |>.setFill (if ROVGRID.BooleanDistinction.distinction n
          then (0.1,0.5,0.9) else (0.72,0.72,0.72))).toArray }

#html binaryGrid.toHtml

private def shellProjection : Svg frame :=
  { elements := (ROVGRID.HopfEnumeration.X.map fun v =>
      let (a,b,c,d) := v
      circle (170+30*a.toFloat+12*c.toFloat,170+30*b.toFloat+12*d.toFloat) (.px 2)
        |>.setFill (0.08,0.32,0.62)).toArray }

#html shellProjection.toHtml

private def hopfProjection : Svg frame :=
  { elements := (ROVGRID.HopfEnumeration.X.map fun v =>
      let h := ROVGRID.GeometricAtlas.hopfXYZ v
      let n := (ROVGRID.GeometricAtlas.norm4 v).toFloat
      circle (170+140*h.1.toFloat/n,170+140*h.2.1.toFloat/n) (.px 2)
        |>.setFill (if h.2.2 < 0 then (0.6,0.6,0.6) else (0.08,0.32,0.62))).toArray }

#html hopfProjection.toHtml

/-- The sixteen code words as rows of eight affine cube vertices. -/
private def affineProjection : Svg frame :=
  { elements := ((ROVGRID.AffineCubeE8.code.zipIdx).flatMap fun (w,i) =>
      (List.range 8).map fun j =>
        circle (20+j.toFloat*18,20+i.toFloat*18) (.px 6)
          |>.setFill (if ROVGRID.AffineCubeE8.bit w.val j = 1
            then (0.08,0.32,0.62) else (0.75,0.75,0.75))).toArray }

#html affineProjection.toHtml

/-- The exact integral source function sampled for display only. -/
private def integralCurve : Svg frame :=
  { elements := #[
      polyline ((List.range 71).map (fun i =>
        let x : Float := i.toFloat/10
        ((20+40*x,20+0.4*(2*x*x*x)) : Point frame))).toArray
        |>.setStroke (0.08,0.32,0.62) (.px 2),
      polygon (#[(220.0,20.0),(220.0,120.0),(300.0,294.4),(300.0,20.0)] : Array (Point frame))
        |>.setFill (0.12,0.42,0.72)
    ] }

#html integralCurve.toHtml

private def rationalFloat (x : ℚ) : Float := x.num.toFloat/x.den.toFloat

private def boxScreen (p : ℚ × ℚ × ℚ) : Float × Float :=
  let (x,y,z) := p
  (40+8*rationalFloat x+4*rationalFloat z,
    35+8*rationalFloat y+3*rationalFloat z)

private def boxProjection : Svg frame :=
  { elements :=
      ((ROVGRID.GeometricAtlas.boxVertices 16).flatMap fun p =>
        ((ROVGRID.GeometricAtlas.boxVertices 16).filter fun q =>
          decide ((if p.1 != q.1 then 1 else 0 : Nat) +
          (if p.2.1 != q.2.1 then 1 else 0 : Nat) +
          (if p.2.2 != q.2.2 then 1 else 0 : Nat) = 1)).map fun q =>
            line (boxScreen p) (boxScreen q)
              |>.setStroke (0.08,0.32,0.62) (.px 2)).toArray }

#html boxProjection.toHtml

/-- Rational lattice points in a diagram local to the selected index.
Both plotted coordinates are produced by the original N and D functions. -/
private def latticeProjection : Svg frame :=
  { elements := ((List.range 13).map fun i =>
      let t := 660+i
      let x := (ROVGRID.LatticeGap.D 3 t).toFloat
      let y := (ROVGRID.LatticeGap.N 3 t).toFloat
      circle (40+(x-4669)*4,30+(y-14668)*0.7) (.px 4)
        |>.setFill (if t=666 ∨ t=670 then (0.08,0.32,0.62)
          else (0.65,0.65,0.65))).toArray }

#html latticeProjection.toHtml

/-- A section of the ideal Giza design (cubits), not a survey of the
monument. The 440 and 280 values are the documented model parameters. -/
private def pyramidSection : Svg frame :=
  { elements := #[
      polygon (#[(20.0,20.0),(460.0,20.0),(240.0,300.0)] : Array (Point frame))
        |>.setFill (0.08,0.32,0.62)
        |>.setStroke (0.34,0.61,0.88) (.px 2),
      line ((240.0,20.0) : Point frame) ((240.0,300.0) : Point frame)
        |>.setStroke (0.85,0.85,0.85) (.px 2),
      text ((240.0,5.0) : Point frame) "440 cubits" (.px 13),
      text ((255.0,150.0) : Point frame) "280" (.px 13)
    ] }

#html pyramidSection.toHtml

end ROVGRID.GeometricAtlasView
