import WholeFromRelations
open ROVGRID.WholeFromRelations
-- Two nonzero roots with different endpoints have no difference root.
example : differenceIsRoot 0 1 2 3 := by
  unfold differenceIsRoot root unit
  decide +kernel
