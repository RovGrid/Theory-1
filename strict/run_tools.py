#!/usr/bin/env python3
"""Attempt each pinned checker on the current proof or on explicit smoke fixtures.
A smoke or build result is never promoted to a full mathematical certificate.
"""
import json, os, pathlib, subprocess, sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
OUT=ROOT/"strict-evidence"
OUT.mkdir(exist_ok=True)
LOCK=json.loads((ROOT/"strict/tools.lock.json").read_text())
TOOLS={t["name"]:t for t in LOCK["tools"]}
SOURCES=pathlib.Path(os.environ.get("RUNNER_TEMP",str(ROOT/".strict-tools")))/"rovgrid-tools"
SOURCES.mkdir(parents=True,exist_ok=True)
LIB=ROOT/".lake/build/lib/lean"
def run(args, cwd=ROOT, stdin=None, allow_failure=False, env=None):
    print("+",*map(str,args),flush=True)
    p=subprocess.run(list(map(str,args)),cwd=cwd,input=stdin,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900,env=env)
    print(p.stdout,flush=True)
    if p.returncode and not allow_failure: raise RuntimeError("nonzero exit: "+str(p.returncode))
    return p
def fetch(name):
    t=TOOLS[name]; dest=SOURCES/name
    if not dest.exists():
        run(["git","init",dest])
        run(["git","remote","add","origin","https://github.com/"+t["repo"]+".git"],dest)
        run(["git","fetch","--depth","1","origin",t["revision"]],dest)
        run(["git","checkout","--detach","FETCH_HEAD"],dest)
    actual=run(["git","rev-parse","HEAD"],dest).stdout.strip()
    if actual!=t["revision"]: raise RuntimeError("revision mismatch")
    return dest
def build_lean(name):
    dest=fetch(name)
    # Port the checker, never downgrade the ROVGRID project.
    (dest/"lean-toolchain").write_text(LOCK["project_toolchain"]+"\n")
    if name=="LeanDepViz":
        p=dest/"LeanDepViz/Main.lean"
        source=p.read_text()
        assert source.count("String.trim")==2 and source.count("part.trim")==1
        p.write_text(source.replace("part.trim","part.trimAscii.copy").replace("String.trim","(fun s : String => s.trimAscii.copy)"))
    if name=="LeanParanoia":
        p=dest/"LeanParanoia/Checker.lean"
        source=p.read_text()
        assert source.count("line.trim.startsWith")==1
        p.write_text(source.replace("line.trim.startsWith","line.trimAscii.copy.startsWith"))
        # Port replay to the upstream Lean 4.36.0 LeanChecker.lean algorithm.
        # Read all olean parts; the most private part subsumes prior parts.
        checker=p.read_text()
        checker=checker.replace("import Lean4Checker.Replay\n","import Lean.Replay\n")
        start=checker.index("      let (mod, region) ← readModuleData mFile")
        end=checker.index("      region.free",start)+len("      region.free")
        checker=checker[:start]+"""      let mut fnames := #[mFile]
      let sFile := OLeanLevel.server.adjustFileName mFile
      if (← sFile.pathExists) then
        fnames := fnames.push sFile
        let pFile := OLeanLevel.private.adjustFileName mFile
        if (← pFile.pathExists) then
          fnames := fnames.push pFile
      let parts ← readModuleDataParts fnames
      if h : parts.size = 0 then
        throw <| IO.userError "failed to read module data"
      else
        let (mod, _) := parts[0]
        let (_, s) ← importModulesCore mod.imports |>.run
        let baseEnv ← finalizeImport s mod.imports {} 0 false false (isModule := true)
        let mut newConstants := {}
        for constName in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
          newConstants := newConstants.insert constName ci
        discard <| baseEnv.toKernelEnv.replay newConstants
        baseEnv.freeRegions
""".rstrip()+checker[end:]
        # Retain all legacy checks, including the runtime implementation walk.
        # Independently record the official kernel axiom list and a type/body
        # only walk so compiler implementation edges cannot be confused with
        # logical dependencies. No result is suppressed or reclassified PASS.
        anchor="    let failuresRef ← IO.mkRef #[]"
        assert checker.count(anchor)==1
        checker=checker.replace(anchor,"""    let kernelAxioms ← (Lean.collectAxioms name : CoreM (Array Name)).toIO' {fileName := "", fileMap := default} {env := env}
    IO.println s!"KERNEL_AXIOMS {name}: {kernelAxioms}"
    let logicalIssues ← IO.mkRef (#[] : Array String)
    let logicalVisitor (depName : Name) (depInfo : ConstantInfo) : IO (Option CheckFailure) := do
      if depInfo.isUnsafe then
        logicalIssues.modify (·.push s!"unsafe: {depName}")
      if depInfo.isPartial then
        logicalIssues.modify (·.push s!"partial: {depName}")
      if isAxiom depInfo then
        logicalIssues.modify (·.push s!"axiom: {depName}")
      return none
    let (_, logicalDeps) ← visitTransitiveDeps env name logicalVisitor (allowOpaqueBodies := true) (followCompilerImpl := false)
    IO.println s!"TYPE_BODY_WALK {name}: {logicalDeps.toList.length} declarations; issues: {← logicalIssues.get}"
"""+anchor)
        # Keep the original runtime audit as the default. A second explicitly
        # scoped mode follows every logical edge and every non-core replacement.
        traversal="      let (failure?, deps) ← visitTransitiveDeps env name visitor ∅ config.trustModules allowOpaqueBodies"
        assert checker.count(traversal)==1
        checker=checker.replace(traversal,"""      let proofScope := (← IO.getEnv "ROVGRID_PARANOIA_SCOPE") == some "proof"
      let (failure?, deps) ← visitTransitiveDeps env name visitor ∅ config.trustModules allowOpaqueBodies (skipCoreImpl := proofScope)""")
        p.write_text(checker)
        helper=dest/"LeanParanoia/Helpers.lean"
        source=helper.read_text()
        before="(allowOpaqueBodies : Bool := true) : IO (Option CheckFailure × NameSet) := do"
        assert source.count(before)==1
        source=source.replace(before,"(allowOpaqueBodies : Bool := true) (followCompilerImpl : Bool := true) (skipCoreImpl : Bool := false) : IO (Option CheckFailure × NameSet) := do")
        before="match Lean.Compiler.implementedByAttr.getParam? env current with"
        assert source.count(before)==1
        source=source.replace(before,"""match (if followCompilerImpl then Lean.Compiler.implementedByAttr.getParam? env current else none) with""")
        edge="                | some implName => pending.enqueueIfNew skip implName"
        assert source.count(edge)==1
        source=source.replace(edge,"""                | some implName =>
                  let isPinnedCore (n : Name) : Bool :=
                    match getConstantModule env n with
                    | some m => let r := moduleRoot m; r == `Init || r == `Lean || r == `Std
                    | none => false
                  if skipCoreImpl && isPinnedCore current && isPinnedCore implName then
                    pending
                  else pending.enqueueIfNew skip implName""")
        helper.write_text(source)
        # Pin the legacy replay library before applying the 4.36 API port.
        p=dest/"lakefile.toml"
        source=p.read_text()
        assert 'rev = "master"' in source
        p.write_text(source.replace('rev = "master"', 'rev = "'+TOOLS["Lean4Checker"]["revision"]+'"'))
    if name=="SafeVerify":
        p=dest/"lakefile.lean"
        source=p.read_text()
        assert source.count('"v4.27.0"')==2
        # Cli must come transitively from the pinned Mathlib manifest: a direct
        # requirement under a different URL makes the cache reject the workspace.
        cli='require Cli from git\n  "https://github.com/leanprover/lean4-cli.git" @ "v4.27.0"\n'
        assert cli in source
        p.write_text(source.replace(cli,"").replace('"v4.27.0"','"v4.36.0"'))
        # Use the public, kernel-derived axiom API in Lean 4.36.
        # Preserve every axiom returned by Lean and the original allowlist.
        p=dest/"Main.lean"
        source=p.read_text()
        changes=[
            ("def processFileDeclarations (env : Environment) : HashMap Name Info := Id.run do",
             "def processFileDeclarations (env : Environment) : IO (HashMap Name Info) := do",1),
            ("let (_, s) := (CollectAxioms.collect ci.name).run env |>.run {}",
             "let axs ← (Lean.collectAxioms ci.name : CoreM (Array Name)).toIO' {fileName := \"\", fileMap := default} {env := env}",1),
            ("out := out.insert ci.name ⟨ci, s.axioms⟩",
             "out := out.insert ci.name ⟨ci, axs⟩",1),
            ("return (processFileDeclarations env, env)",
             "return (← processFileDeclarations env, env)",2),
            ("let (_, s) := (CollectAxioms.collect name).run submissionEnv |>.run {}",
             "let axs ← (Lean.collectAxioms name : CoreM (Array Name)).toIO' {fileName := \"\", fileMap := default} {env := submissionEnv}",1),
            ("supplementedDecls := supplementedDecls.insert name ⟨ci, s.axioms⟩",
             "supplementedDecls := supplementedDecls.insert name ⟨ci, axs⟩",1),
        ]
        for before,after,count in changes:
            assert source.count(before)==count, before
            source=source.replace(before,after)
        p.write_text(source)
    run(["lake","update","--keep-toolchain"],dest)
    if name=="LeanParanoia":
        p=dest/".lake/packages/lean4checker/Lean4Checker/Replay.lean"
        source=p.read_text()
        before="env.addDeclCore 0 d (cancelTk? := none)"
        assert source.count(before)==1
        # 4.36 added a maxRecDepth argument. Kernel checking remains enabled.
        p.write_text(source.replace(before,"env.addDeclCore 0 0 d (cancelTk? := none)"))
    if name=="SafeVerify":
        run(["lake","exe","cache","get"],dest)
    targets={"LeanDepViz":"depviz","LeanParanoia":"paranoia","SafeVerify":"safe_verify","Result-Graph":"result-graph"}
    run(["lake","build",targets[name]],dest)
    manifest=dest/"lake-manifest.json"
    if manifest.exists(): (OUT/(name+"-manifest.json")).write_text(manifest.read_text())
    return dest/".lake/build/bin"
def lean_tool(name):
    if name=="Lean4Checker":
        run(["lake","env","leanchecker","strict.StrictChain"])
        return "SCOPED_PASS"
    bins=build_lean(name)
    if name=="Result-Graph":
        run(["lake","env",bins/"result-graph","--root","strict.StrictChain","--json",OUT/"result-graph.json","--stats"])
        run(["lake","env",bins/"result-graph","--root","ROVGRID_V13_IntegratedChain","--json",OUT/"result-graph-baseline.json","--stats"])
        for f in ["result-graph.json","result-graph-baseline.json"]:
            if not (OUT/f).stat().st_size: raise RuntimeError("empty graph")
    elif name=="LeanDepViz":
        run(["lake","env",bins/"depviz","--roots","strict.StrictChain","--json-out",OUT/"depviz.json","--dot-out",OUT/"depviz.dot"])
        if not (OUT/"depviz.json").stat().st_size: raise RuntimeError("empty graph")
    elif name=="LeanParanoia":
        # The proof and original runtime results are separate evidence. Never
        # turn a runtime failure into a success for the existing strict gate.
        targets=["derived_triangular","derived_cyclotomic","derived_face_compatibility","constructed_chain"]
        prefix="ROVGRID.StrictCandidate."
        allowed={"propext","Classical.choice","Quot.sound"}
        runtime_env=os.environ.copy()
        runtime_env.pop("ROVGRID_PARANOIA_SCOPE",None)
        proof_env={**runtime_env,"ROVGRID_PARANOIA_SCOPE":"proof"}
        def audit(label, theorem, env):
            p=run(["lake","env",bins/"paranoia",theorem],allow_failure=True,env=env)
            (OUT/("paranoia-"+label+".log")).write_text(p.stdout)
            lines=p.stdout.strip().splitlines()
            verdict=json.loads(lines[-1])
            if not isinstance(verdict.get("success"),bool) or verdict["success"] != (p.returncode==0):
                raise RuntimeError("inconsistent Paranoia verdict: "+label)
            marker="KERNEL_AXIOMS "+theorem+": #["
            axiom_lines=[line for line in lines if line.startswith(marker) and line.endswith("]")]
            if len(axiom_lines)!=1:
                raise RuntimeError("missing kernel axiom report: "+label)
            axioms={a.strip() for a in axiom_lines[0][len(marker):-1].split(",") if a.strip()}
            return {"success":verdict["success"],"failures":verdict.get("failures",{}),"kernel_axioms":sorted(axioms)}
        # Compile a separate fixture; it is never imported by the project proofs.
        fixture="strict/fixtures/ParanoiaControls.lean"
        target=LIB/"strict/fixtures/ParanoiaControls.olean"
        target.parent.mkdir(parents=True,exist_ok=True)
        run(["lake","env","lean","-DwarningAsError=true","-o",target,fixture])
        controls={}
        for n in ["good","bad_direct","bad_transitive"]:
            v=audit("proof-control-"+n,"strict.fixtures.ParanoiaControls."+n,proof_env)
            controls[n]=v
            if n=="good":
                if not v["success"] or not set(v["kernel_axioms"])<=allowed:
                    raise RuntimeError("positive control rejected")
            else:
                if v["success"] or not (set(v["kernel_axioms"])-allowed) or not v["failures"].get("CustomAxioms"):
                    raise RuntimeError("forbidden axiom control not rejected: "+n)
        results={}
        for n in targets:
            proof=audit("proof-"+n,prefix+n,proof_env)
            runtime=audit("runtime-"+n,prefix+n,runtime_env)
            results[n]={"proof":proof,"runtime":runtime}
        proof_ok=all(v["proof"]["success"] and set(v["proof"]["kernel_axioms"])<=allowed for v in results.values())
        runtime_ok=all(v["runtime"]["success"] and set(v["runtime"]["kernel_axioms"])<=allowed for v in results.values())
        report={"scope":"four candidate theorems, pinned core implementation edges separated only in proof mode",
                "proof_status":"SCOPED_PASS" if proof_ok else "BLOCKED",
                "runtime_status":"SCOPED_PASS" if runtime_ok else "BLOCKED",
                "controls":controls,"theorems":results}
        (OUT/"paranoia-dual-audit.json").write_text(json.dumps(report,indent=2)+"\n")
        print("PARANOIA_PROOF_SCOPE:",report["proof_status"],flush=True)
        print("PARANOIA_RUNTIME_SCOPE:",report["runtime_status"],flush=True)
        if not proof_ok or not runtime_ok:
            raise RuntimeError("Paranoia scope incomplete; see separate proof and runtime evidence")
    elif name=="SafeVerify":
        # Compile the independently frozen reference source, then compare its declarations.
        target=OUT/"reference"; target.mkdir(exist_ok=True)
        source=target/"ROVGRID_V13_IntegratedChain.lean"
        source.write_text(run(["git","show",LOCK["baseline"]+":ROVGRID_V13_IntegratedChain.lean"]).stdout)
        ref=target/"ROVGRID_V13_IntegratedChain.olean"
        run(["lake","env","lean","-o",ref,source])
        report=OUT/"safeverify.json"
        run(["lake","env",bins/"safe_verify","--save",report,ref,LIB/"ROVGRID_V13_IntegratedChain.olean"])
        rows=json.loads(report.read_text())
        if not isinstance(rows,list) or not rows:
            raise RuntimeError("missing reference comparisons")
        # SafeVerify exports HashMap.toArray: [declarationName, outcome] pairs.
        for row in rows:
            if not isinstance(row,list) or len(row)!=2 or not isinstance(row[1],dict):
                raise RuntimeError("unexpected reference comparison format")
            outcome=row[1]
            if outcome.get("failureMode") is not None or outcome.get("solutionInfo") is None or outcome.get("targetInfo") is None:
                raise RuntimeError("missing or failed reference comparison")
    else: raise RuntimeError("unknown checker")
    return "SCOPED_PASS"
def mm_tool(name):
    dest=fetch(name)
    good=ROOT/"strict/metamath/valid.mm"; bad=ROOT/"strict/metamath/invalid.mm"
    if name=="MMVerify":
        cmd=lambda f:[sys.executable,dest/"mmverify.py",f]
    elif name=="Metamath-Knife":
        run(["cargo","build","--release","--locked"],dest)
        cmd=lambda f:[dest/"target/release/metamath-knife","--verify",f]
    else:
        run(["bash","build.sh"],dest)
        exes=[p for p in [dest/"metamath",dest/"build/src/metamath"] if p.is_file() and os.access(p,os.X_OK)]
        if not exes: raise RuntimeError("metamath executable not found")
        def verify(f):
            return run([exes[0]],stdin=f'set scroll continuous\nread "{f}"\nverify proof *\nexit\n',allow_failure=True)
        p=verify(good); q=verify(bad)
        marker="all proofs in the database were verified"
        if p.returncode or marker not in p.stdout.lower() or "?error" in p.stdout.lower() or "?fatal" in p.stdout.lower():
            raise RuntimeError("positive fixture not confirmed")
        # Require a proof-specific diagnostic, not a READ/command failure.
        bad_output=q.stdout.lower()
        if bad_output.count("?error") != 1 or "?fatal" in bad_output or not ("unification with the hypotheses" in bad_output or "does not match the statement being proved" in bad_output or ("?error on line" in bad_output and 'label "chain", type "$p"' in bad_output and "cannot be unified" in bad_output and "at proof step" in bad_output)):
            raise RuntimeError("invalid proof rejection not confirmed")
        return "SMOKE_PASS"
    run(cmd(good))
    p=run(cmd(bad),allow_failure=True)
    if not p.returncode: raise RuntimeError("invalid proof not rejected by exit status")
    return "SMOKE_PASS"
def main():
    name=sys.argv[1]
    report={"tool":name,"status":"BLOCKED","scope":"candidate or abstract smoke only"}
    try:
        report["status"]=mm_tool(name) if name in ["Metamath","Metamath-Knife","MMVerify"] else lean_tool(name)
    except Exception as e:
        report["detail"]=str(e)
        print("BLOCKED:",e,flush=True)
    finally:
        (OUT/(name+"-status.json")).write_text(json.dumps(report,indent=2)+"\n")
    return int(report["status"]=="BLOCKED")
if __name__=="__main__": sys.exit(main())
