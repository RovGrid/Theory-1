#!/usr/bin/env python3
"""Attempt each pinned checker on the current proof or on explicit smoke fixtures.
A smoke or build result is never promoted to a full mathematical certificate.
"""
import hashlib, json, os, pathlib, signal, subprocess, sys, tempfile, time
ROOT=pathlib.Path(__file__).resolve().parents[1]
OUT=ROOT/"strict-evidence"
OUT.mkdir(exist_ok=True)
LOCK=json.loads((ROOT/"strict/tools.lock.json").read_text())
TOOLS={t["name"]:t for t in LOCK["tools"]}
SOURCES=pathlib.Path(os.environ.get("RUNNER_TEMP",str(ROOT/".strict-tools")))/"rovgrid-tools"
SOURCES.mkdir(parents=True,exist_ok=True)
LIB=ROOT/".lake/build/lib/lean"
def run(args, cwd=ROOT, stdin=None, allow_failure=False, timeout=900):
    # Keep the original return-code policy, but retain live output and timings
    # even if the runner is interrupted or the upstream checker times out.
    argv=list(map(str,args))
    print("+",*argv,flush=True)
    logs=OUT/"commands"
    logs.mkdir(exist_ok=True)
    fd,name=tempfile.mkstemp(prefix="command-",suffix=".log",dir=logs)
    os.close(fd)
    logfile=pathlib.Path(name)
    t0=time.monotonic()
    with tempfile.TemporaryFile(mode="w+t") as input_file, logfile.open("w") as sink, logfile.open("r",errors="replace") as stream:
        if stdin is not None:
            input_file.write(stdin)
            input_file.seek(0)
        proc=subprocess.Popen(argv,cwd=cwd,stdin=input_file if stdin is not None else subprocess.DEVNULL,
            stdout=sink,stderr=subprocess.STDOUT,text=True,start_new_session=True)
        expired=False
        last_heartbeat=t0
        try:
            while proc.poll() is None:
                chunk=stream.read()
                if chunk: print(chunk,end="",flush=True)
                now=time.monotonic()
                if now-last_heartbeat >= 30:
                    print(f"CHECKER_HEARTBEAT elapsed={now-t0:.0f}s pid={proc.pid}",flush=True)
                    last_heartbeat=now
                if now-t0 > timeout:
                    expired=True
                    raise subprocess.TimeoutExpired(argv,timeout)
                time.sleep(0.1)
        finally:
            if proc.poll() is None:
                os.killpg(proc.pid,signal.SIGKILL)
                proc.wait()
            chunk=stream.read()
            if chunk: print(chunk,end="",flush=True)
            meta={"argv":argv,"returncode":proc.returncode,"seconds":round(time.monotonic()-t0,3),"timed_out":expired}
            logfile.with_suffix(".json").write_text(json.dumps(meta,indent=2)+"\n")
            print("COMMAND_RESULT",json.dumps(meta),flush=True)
    p=subprocess.CompletedProcess(argv,proc.returncode,logfile.read_text(errors="replace"))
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
        p.write_text(checker)
        helper=dest/"LeanParanoia/Helpers.lean"
        source=helper.read_text()
        before="(allowOpaqueBodies : Bool := true) : IO (Option CheckFailure × NameSet) := do"
        assert source.count(before)==1
        source=source.replace(before,"(allowOpaqueBodies : Bool := true) (followCompilerImpl : Bool := true) : IO (Option CheckFailure × NameSet) := do")
        before="match Lean.Compiler.implementedByAttr.getParam? env current with"
        assert source.count(before)==1
        source=source.replace(before,"match (if followCompilerImpl then Lean.Compiler.implementedByAttr.getParam? env current else none) with")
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
        # Exact, tested resource fix: share only identical immutable imports.
        # Every target and candidate declaration still undergoes separate replay.
        if hashlib.sha256(p.read_bytes()).hexdigest() != "0856dc0dab11c13033aaf67c3967dac437bf70620672f0169e79df7a71086417":
            raise RuntimeError("unexpected SafeVerify compatibility-port input")
        patch=ROOT/"strict/safeverify_shared_imports.patch"
        run(["git","apply","--check",patch],dest)
        run(["git","apply",patch],dest)
        if hashlib.sha256(p.read_bytes()).hexdigest() != "dae5f77d2137d71bfe3f25a451cf228d7408c23f298486f71a3be971de04325e":
            raise RuntimeError("unexpected SafeVerify resource-port output")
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
        failures=[]
        for n in ["derived_triangular","derived_cyclotomic","derived_face_compatibility","constructed_chain"]:
            p=run(["lake","env",bins/"paranoia","ROVGRID.StrictCandidate."+n],allow_failure=True)
            (OUT/("paranoia-"+n+".log")).write_text(p.stdout)
            if p.returncode or not json.loads(p.stdout.strip().splitlines()[-1]).get("success"):
                failures.append(n)
        if failures: raise RuntimeError("legacy checker rejected: "+", ".join(failures))
    elif name=="SafeVerify":
        run([sys.executable,ROOT/"strict/safeverify_controls.py",bins/"safe_verify",OUT/"safe-controls"])
        # Compile the independently frozen reference source, then compare its declarations.
        target=OUT/"reference"; target.mkdir(exist_ok=True)
        source=target/"ROVGRID_V13_IntegratedChain.lean"
        source.write_text(run(["git","show",LOCK["baseline"]+":ROVGRID_V13_IntegratedChain.lean"]).stdout)
        ref=target/"ROVGRID_V13_IntegratedChain.olean"
        run(["lake","env","lean","-o",ref,source])
        report=OUT/"safeverify.json"
        run(["lake","env",bins/"safe_verify","--verbose","--save",report,ref,LIB/"ROVGRID_V13_IntegratedChain.olean"],timeout=3600)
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
