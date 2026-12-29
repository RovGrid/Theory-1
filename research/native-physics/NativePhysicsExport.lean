import NativePhysics
open ROVGRID.AxisReverseComplement ROVGRID.Link ROVGRID.NativePhysics
def word5Code (w : Word5) : Nat :=
  [w.a,w.b,w.c,w.d,w.e].foldl (fun n s => n*symbols.length+symbolVal s) 0
def stateCode (s : State) : Nat := ROVGRID.Five.code s.1 * symbols.length + symbolVal s.2
def rowsOuter : List (List Nat) := words4.map fun w =>
  [wordVal w, wordVal (rc w), ROVGRID.Five.code (send w),
   ROVGRID.Five.code (ROVGRID.Five.whole (send w)), wordVal (back (send w))]
def rowsExtended : List (List Nat) := (states.map lower5).map fun w =>
  [word5Code w, word5Code (rc5 w), stateCode (lift5 w),
   stateCode (action comp (lift5 w)), stateCode (action swap (lift5 w)),
   word5Code (lower5 (lift5 w)), wordVal (dropCenter w)]
def main : IO Unit :=
  IO.println (Lean.Json.compress (Lean.toJson [rowsOuter, rowsExtended]))
