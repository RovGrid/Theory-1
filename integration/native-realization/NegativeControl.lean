import NativeRealization
open ROVGRID.NativeRealization
-- False claim: occupancy determines every threshold.
example : ∃ f : Bool → Bool, ∀ n, f (occupied n)=threshold 2 n := by
  decide
