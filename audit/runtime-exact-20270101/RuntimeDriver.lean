import LeanParanoia
import Lean
import Lean.Data.Json
open Lean LeanParanoia
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | mod :: rest =>
    if rest.isEmpty then throw (IO.userError "missing declaration names")
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := mod.toName}] {} 0
    let csimpCache ← IO.mkRef LeanParanoia.mkCSimpCache
    let sourceCache ← IO.mkRef (Std.HashMap.emptyWithCapacity : LeanParanoia.SourceFileCache)
    let mut failed := false
    for nm in rest do
      let decl := nm.toName
      unless (env.find? decl).isSome do throw (IO.userError s!"declaration not found: {nm}")
      IO.println s!"EXACT_RUNTIME_ROOT {mod} {nm}"
      let failures ← LeanParanoia.runChecks VerificationConfig.default env decl csimpCache sourceCache
      let result := VerificationResult.fromFailures failures
      IO.println ((Lean.toJson result).compress)
      if !result.success then failed := true
    return if failed then 1 else 0
  | [] => throw (IO.userError "expected module and declaration names")
