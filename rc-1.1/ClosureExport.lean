import LeanExport.Basic
open Lean

def sourceModules : List String := ["ROVGRID_V13_ClosureAudit","ROVGRID_CentralCompatibility","ROVGRID_BooleanDistinction","ROVGRID_Hopf160Concrete","FiberDeletion","ContainmentV13","ROVGRID_E8FoldBridge","ROVGRID_BooleanLowerBound","ROVGRID_TrigonometricEquivalence","CentralAxis55","RovGrid12","HarmonicDimension","ResearchBridges20261225","ROVGRID_DynamicClosure","ROVGRID_Alpha","ROVGRID_GenesisContainerUniqueness","StructuralFunnel","ROVGRID_FoldingClosure","ROVGRID_DynamicsAudit","DimensionalShellsCandidate","PrimeLucasReconstruction","ROVGRID_IntegralCanalization","VisualProofMath","LeanLab","ROVGRID_IntegralCuboidClosure","ROVGRID_GeometricInvariance","ROVGRID_E8Phase","GreekHebrewCycle","HarmonicAuditBridge","ROVGRID_NecessityScale","ROVGRID_OEIS_Reduced","BaseInvariance20261225","FiniteDynamics","GeneralRationalClosure","RovGrid12Closure","ROVGRID_GoldenBridge","BinduDoubleSelection","CubicProjectionAppendix","HarmonicReconstruction","EisensteinBridge","ROVGRID_Hopf160","WitnessAndTriangle","ROVGRID_AffineCubeE8","ROVGRID_Complete","ROVGRID_Cyclic_Cognitive_Closure","DynamicClosureSpectrum","RovGrid12Integral","ROVGRID_E8Fingerprint","AIQBKRSelection","ROVGRID_SpectralCanalization","ROVGRID_MinimalKernel","ROVGRID_BinduNecessity","ROVGRID_MinimalAffineClosure","ReducedGeometricSelection","GeneralRationalClosureFurther","ROVGRID_GeneticSelection","UniversalReconstruction","ROVGRID_GeometryExtension","ROVGRID_BinduIncidence","ROVGRID_IdentifiabilityAudit","PhasedCollision","GeometryLab20261224","RecoveredContainment","LatestGeometry20261225","Increment","Spirit","Temporal","Mirror20261224","Codex_Handoff","RecoveredSymmetry","MomentCore","JudgeIndependent","RecoveredTranslation","LocalDimension","PlanarMinimum","ROVGRID_AxisReverseComplement","VesselCore","VesselOverlap","LetterValues","ROVGRID_Euler_Totient","ROVGRID_TraceUniqueness","RecordedValues","CipherTotals","ROVGRID_IndependentStructure","ROVGRID_ParityLock","OrdinalEnergy","DynamicNestedClosure","ProofAtlas30Math","ROVGRID_HopfEnumeration","ROVGRID_GenesisGeometry","UnifiedBridge20261225","Readings","DeltaContinuation","Continuation","ROVGRID_AxisTenBitClosure","FoundationObstruction","VesselCyclic","ROVGRID_FoundationAudit","E8SectionBridge","GlueBridge","ROVGRID_GenesisDNA","VesselSpatial","ROVGRID_Foundation2","ExchangeBridgeBase","GlueClosureBridge","ROVGRID_GenesisIntegral","ROVGRID_CentralDynamics","VesselBridge","ROVGRID_SingleClosure","ROVGRID_NecessitySearch","Exchange_fixed_word_card","Exchange_low_closed","Exchange_word_involution_filter","Exchange_word_closed","ExchangeUpperTables","ExchangePairDefs","GlueNonSplit","TextIntegral","TheoryOfVessels","ROVGRID_LatticeGap","ROVGRID_RationalIntegralClosure","ExchangeTable_upper_involution_filter","ExchangeTable_upper_closed","ExchangeTable_fixed_upper_card","Exchange_word_pair_surj","ExchangeTable_upper_pair_surj","ROVGRIDUnifiedLocal","ROVGRID_CombinatorialPairs","ROVGRID_GeometricAtlas","ExchangeBridge","StrictChain","ROVGRID_V13_IntegratedChain","FullMathematics","FullGeometry","FullAtlas","FullAggregate","LocalMathematics","LocalGeometry","LocalAtlas","LocalAggregate","Proofs","Algebra","Support","Main","Axis","Link","AtlasExcerpt","BinaryExchange","FiveLaws","CoreMaster","AfterFive","Torus","Relations","Integrated","SourceFirst","ROVGRID_TorusClosure","GeneralTorus","CycleGrowth","Mathematics","Geometry","Theology","IntegratedSupplement","AllTogether","AuthorUpdates","FinalAll","DynamicCuboidClosure","ROVGRID_RadialSelection","ExactVesselReconstruction","IndependentTransitionCover","VesselLaplacian","HarmonicSelectionInternal","QuadraticGrowthClosure","LocalCommutationReconstruction","ProjectionDynamicsCompatibility","ReversibleCreationSelection","MasterAll"]

def nameParts : Name → List Json
  | .anonymous => []
  | .str p s => nameParts p ++ [toJson s]
  | .num p n => nameParts p ++ [toJson n]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `MasterAll}] {}
  let mut roots : List Name := []
  let mut unique : NameSet := {}
  let mut seen : List String := []
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!.toString
    if sourceModules.contains mod then
      seen := mod :: seen
      IO.eprintln s!"MODULE|{mod}"
      for c in env.header.moduleData[i]!.constants do
        if c.isTheorem || c.isAxiom || (!c.isUnsafe && !c.name.isInternal) then
          if c.isUnsafe then
            throw (IO.userError s!"Unsafe theorem or axiom: {c.name}")
          -- The final environment is the identity authority. Compare full
          -- ConstantInfo, including the proof/type, before sharing a root.
          let some final := env.find? c.name
            | throw (IO.userError s!"Root missing from final environment: {mod}|{c.name}")
          unless c == final do
            throw (IO.userError s!"Root identity mismatch: {mod}|{c.name}")
          unless unique.contains c.name do
            unique := unique.insert c.name
            roots := c.name :: roots
          -- Retain every module occurrence, even for an already selected root.
          let record := Json.mkObj [("module", toJson mod), ("name", toJson (nameParts c.name)),
            ("display", toJson c.name.toString), ("audited", toJson (c.isTheorem || c.isAxiom)),
            ("identity_verified", toJson true)]
          IO.eprintln ("ROOT|" ++ record.compress)
  unless seen.length == sourceModules.length && sourceModules.all (fun n => seen.contains n) do
    throw (IO.userError "Not all manifest modules present")
  if roots.isEmpty then throw (IO.userError "Empty export")
  LeanExport.dumpEnv env (some roots.reverse)
