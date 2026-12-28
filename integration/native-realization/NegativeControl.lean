import NativeRealization
open ROVGRID.NativeRealization
-- A false concrete equality; decide must reject it, not fail to synthesize a decision procedure.
example : occupied 1 ≠ occupied 2 := by decide
