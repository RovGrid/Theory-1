#!/usr/bin/env python3
"""Fetch the explicitly pinned upstream sources locally; never build or run remote jobs."""
import argparse, json, pathlib, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]
LOCK = json.loads((ROOT / "strict/tools.lock.json").read_text())
def git(*args):
    return subprocess.check_output(["git", *map(str,args)], text=True).strip()
def main():
    p=argparse.ArgumentParser()
    p.add_argument("destination", type=pathlib.Path)
    args=p.parse_args()
    dest=args.destination.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    incompatible=[]
    for tool in LOCK["tools"]:
        path=dest/tool["name"]
        url="https://github.com/"+tool["repo"]+".git"
        if not path.exists():
            subprocess.run(["git","clone","--no-checkout",url,str(path)], check=True)
        if git("-C",path,"remote","get-url","origin") != url:
            raise RuntimeError("Unexpected origin: "+str(path))
        subprocess.run(["git","-C",str(path),"fetch","origin",tool["revision"]],check=True)
        subprocess.run(["git","-C",str(path),"checkout","--detach",tool["revision"]],check=True)
        if git("-C",path,"rev-parse","HEAD") != tool["revision"]:
            raise RuntimeError("Revision mismatch: "+tool["name"])
        if tool["toolchain"] and tool["toolchain"] != LOCK["project_toolchain"]:
            incompatible.append(tool["name"])
        print("FETCHED (not installed or verified):",tool["name"], flush=True)
    if incompatible:
        print("BLOCKED: toolchain ports required:",", ".join(incompatible))
        return 2
    return 0
if __name__=="__main__":
    sys.exit(main())
