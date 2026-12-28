import Lean
import CommonSelectionKernel
import LocalDimensionBridge
import GeometryCompressionBridge
import ReadoutDuplicateBridge
open Lean Elab Command

-- Insert the reconstructed proof at the original elaborated kernel type.
-- The original declaration is never replaced. Names of universe parameters
-- may differ; the original universe parameters are passed positionally.
run_cmd do
  let pairs := [
    (``ROVGRID.SourceFirst.source_selection, ``ROVGRID.NativeCompression.source_first_selection_reconstructed),
    (``ROVGRID.Review.selected, ``ROVGRID.NativeCompression.review_selected_reconstructed),
    (``ROVGRID.Review.starSelected, ``ROVGRID.NativeCompression.review_star_reconstructed),
    (``ROVGRID.SourceFirst.pair_balance_factor, ``ROVGRID.NativeCompression.source_first_pair_reconstructed),
    (``ROVGRID.SourceFirst.stabilizer_same_discrepancy, ``ROVGRID.NativeCompression.source_first_stabilizer_reconstructed),
    (``ROVGRID.SourceFirst.shell_square_difference, ``ROVGRID.NativeCompression.source_first_shell_reconstructed),
    (``ROVGRID.SourceFirst.shell_square_select, ``ROVGRID.NativeCompression.source_first_shell_select_reconstructed),
    (``ROVGRID.SourceFirst.joint_source_selection, ``ROVGRID.NativeCompression.source_first_joint_reconstructed),
    (``ROVGRID.LocalDimension.positiveBalance, ``ROVGRID.NativeCompression.local_positive_reconstructed),
    (``ROVGRID.LocalDimension.relationBalance, ``ROVGRID.NativeCompression.local_relation_reconstructed),
    (``ROVGRID.LocalDimension.sectorBalance, ``ROVGRID.NativeCompression.local_sector_reconstructed),
    (``ROVGRID.LocalDimension.jointBalance, ``ROVGRID.NativeCompression.local_joint_reconstructed),
    (``ROVGRID.LocalDimension.normalizedActualRelations, ``ROVGRID.NativeCompression.local_actual_relations_reconstructed),
    (``ROVGRID.LocalDimension.jointActualBalance, ``ROVGRID.NativeCompression.local_joint_actual_reconstructed),
    (``ROVGRID.BinduDoubleSelection.folding_cancellation, ``ROVGRID.NativeCompression.folding_cancellation_reconstructed),
    (``ROVGRID.RadialSelection.two_shells_select, ``ROVGRID.NativeCompression.radial_two_shells_reconstructed),
    (``ROVGRID.RadialSelection.uniform_shell_iff, ``ROVGRID.NativeCompression.radial_uniform_reconstructed),
    (``ROVGRID.HarmonicAudit.toggle_involutive, ``ROVGRID.NativeCompression.toggle_reconstructed),
    (``ROVGRID.HarmonicAudit.dense_family_pair, ``ROVGRID.NativeCompression.dense_pair_reconstructed),
    (``ROVGRID.HarmonicAudit.dense_subset_edge, ``ROVGRID.NativeCompression.dense_edge_reconstructed),
    (``ROVGRID.HarmonicAudit.edge_reconstruct, ``ROVGRID.NativeCompression.edge_reconstructed)]
  for (old, new) in pairs do
    let env ← getEnv
    let some c := env.find? old | throwError "old declaration missing"
    let some d := env.find? new | throwError "new declaration missing"
    unless c.levelParams.length == d.levelParams.length do throwError "universe arity mismatch"
    let proof := mkConst new (c.levelParams.map mkLevelParam)
    let name := Name.str `ROVGRID.NativeCompression.AllTypePreserved old.toString
    liftCoreM <| addDecl (.thmDecl {name, levelParams := c.levelParams, type := c.type, value := proof})
    logInfo m!"EXACT_OLD_TYPE_ACCEPTED {old} -> {new}"
