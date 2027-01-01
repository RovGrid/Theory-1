#!/usr/bin/env python3
"""Observe the original verifier, never control or certify it."""
import datetime
import json
import os
import pathlib
import sys
import time
import urllib.request

def publish(label, state="pending"):
    token = os.environ.get("GH_TOKEN")
    if not token:
        return
    url = f'{os.environ["GITHUB_API_URL"]}/repos/{os.environ["GITHUB_REPOSITORY"]}/statuses/{os.environ["GITHUB_SHA"]}'
    data = dict(state=state, context="rovgrid/nanoda/heartbeat",
                description=label[:140],
                target_url=f'{os.environ["GITHUB_SERVER_URL"]}/{os.environ["GITHUB_REPOSITORY"]}/actions/runs/{os.environ["GITHUB_RUN_ID"]}')
    req = urllib.request.Request(url, data=json.dumps(data).encode(),
         headers={"Authorization": "Bearer " + token, "Content-Type": "application/json", "Accept": "application/vnd.github+json"}, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=10) as response:
            print("heartbeat published:", response.status, label, flush=True)
    except Exception as e:
        print("heartbeat publication unavailable:", type(e).__name__, flush=True)

def sample():
    result = []
    for p in pathlib.Path("/proc").iterdir():
        if not p.name.isdigit():
            continue
        try:
            if (p/"comm").read_text().strip() != "nanoda_bin":
                continue
            s = (p/"stat").read_text().rsplit(")", 1)[1].split()
            io = {}
            try:
                io = dict((k, int(v)) for k,v in (line.split(": ",1) for line in (p/"io").read_text().splitlines()))
            except (OSError, ValueError):
                pass
            result.append(dict(pid=int(p.name), start=int(s[19]), state=s[0],
                 ticks=int(s[11])+int(s[12]), rss_kib=int(s[21])*os.sysconf("SC_PAGE_SIZE")//1024,
                 rchar=io.get("rchar"), wchar=io.get("wchar"), read_bytes=io.get("read_bytes"), write_bytes=io.get("write_bytes")))
        except (OSError, ValueError, IndexError):
            continue
    return sorted(result, key=lambda x:x["pid"])

def activity_signature(rows):
    return [(r["pid"], r["start"], r["ticks"], r["rchar"], r["wchar"], r["read_bytes"], r["write_bytes"]) for r in rows]

if __name__ == "__main__":
    if sys.argv[1] == "--terminal":
        outcome = sys.argv[2]
        publish("COMPLETE: original replay gate passed" if outcome=="success" else "HELP: replay not accepted ("+outcome+")",
                "success" if outcome=="success" else "error")
        sys.exit(0)
    log = pathlib.Path(sys.argv[1])/"heartbeat.jsonl"
    previous = None
    changed = time.monotonic()
    last_sent = float("-inf")
    last_label = None
    while True:
        now = time.monotonic()
        rows = sample()
        signature = activity_signature(rows)
        if signature != previous:
            changed = now
        idle = int(now-changed)
        if not rows:
            label = "WAITING_FOR_PROCESS" if idle < 300 else "HELP_NO_PROCESS_OBSERVED"
        elif idle >= 300:
            label = "HELP_NO_CPU_IO_CHANGE_5MIN"
        elif previous is None or signature != previous:
            label = "ALIVE_CPU_OR_IO_ACTIVITY"
        else:
            label = "ALIVE_ACTIVITY_NOT_YET_OBSERVED"
        previous = signature
        record = dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                      status=label, unchanged_seconds=idle, processes=rows,
                      proof_progress=None)
        with log.open("a") as f:
            f.write(json.dumps(record)+"\n")
        print(json.dumps(record), flush=True)
        # Status changes are reported immediately, and a recurring pulse is
        # published every 30 minutes even if the classification is unchanged.
        # CPU/IO activity does not imply that a proof has passed.
        if now-last_sent >= 1800 or label != last_label:
            publish(label + f"; pid count={len(rows)}; proof count unknown")
            last_sent = now
            last_label = label
        time.sleep(30)
