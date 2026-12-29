#!/usr/bin/env python3
"""Rebuild exact source dependency closure for an independently budgeted checker."""
import pathlib, re, subprocess
root=pathlib.Path.cwd()
lib=root/".lake/build/lib/lean"
built,visiting=set(),set()
def build(mod):
    path=pathlib.Path(*mod.split(".")).with_suffix(".lean")
    if not path.is_file() or mod in built:
        return
    assert mod not in visiting,mod
    visiting.add(mod)
    for line in path.read_text().splitlines():
        m=re.match(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_. ]+)",line)
        if m:
            for dep in m.group(1).split():
                build(dep)
    target=lib/path.with_suffix(".olean")
    target.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(["lake","env","lean","-DwarningAsError=true","-o",str(target),str(path)],check=True)
    visiting.remove(mod)
    built.add(mod)
for mod in ["ROVGRID.StrictCandidate","ROVGRID_V13_IntegratedChain"]:
    build(mod)
print("EXACT_COMPILED_INPUTS",sorted(built))
