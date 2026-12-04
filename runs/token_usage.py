#!/usr/bin/env python3
"""Token accounting from the Claude Code session transcripts (JSONL).

Reads every *.jsonl under ~/.claude/projects/ whose path mentions this repository (sub-agent
transcripts included), takes the `usage` object of every assistant message (deduplicated by message id:
a message is logged once per content block with the same usage), and sums
  input_tokens, output_tokens, cache_creation_input_tokens (split into 5-minute / 1-hour writes when the
  transcript says so) and cache_read_input_tokens,
in total and per phase (phase boundaries: runs/phases.json).  Prices: runs/prices.json.
The cost printed is an ESTIMATE ("estimated credit usage"); the authoritative figure is the account's
usage / billing page.

usage: runs/token_usage.py [--md]      (--md prints a markdown block for runs/usage.md / RESULT.md)
"""
import sys, os, json, glob, datetime
here = os.path.dirname(os.path.abspath(__file__))
root = os.path.expanduser("~/.claude/projects")
files = [f for f in glob.glob(os.path.join(root, "**", "*.jsonl"), recursive=True) if "Egyptian-Fraction" in f]
prices = json.load(open(os.path.join(here, "prices.json")))
phases = json.load(open(os.path.join(here, "phases.json")))["phases"]
def ts(s): return datetime.datetime.strptime(s[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=datetime.timezone.utc)
msgs = {}
for fn in files:
    for line in open(fn, errors="replace"):
        try: d = json.loads(line)
        except Exception: continue
        m = d.get("message")
        if not isinstance(m, dict) or not isinstance(m.get("usage"), dict) or not d.get("timestamp"): continue
        key = m.get("id") or d.get("uuid")
        u = m["usage"]; cc = u.get("cache_creation") or {}
        cw = u.get("cache_creation_input_tokens", 0) or 0
        w1h = cc.get("ephemeral_1h_input_tokens", 0) or 0; w5m = cc.get("ephemeral_5m_input_tokens", 0) or 0
        if w1h + w5m != cw: w5m = cw - w1h          # unknown split: count the rest as 5-minute writes
        rec = {"t": ts(d["timestamp"]), "in": u.get("input_tokens", 0) or 0, "out": u.get("output_tokens", 0) or 0,
               "w5m": w5m, "w1h": w1h, "rd": u.get("cache_read_input_tokens", 0) or 0, "model": m.get("model")}
        old = msgs.get(key)
        if old is None or rec["out"] >= old["out"]:
            if old is not None: rec["t"] = min(rec["t"], old["t"])
            msgs[key] = rec
def summarize(rs):
    s = {k: sum(r[k] for r in rs) for k in ("in", "out", "w5m", "w1h", "rd")}
    s["n"] = len(rs)
    s["cost"] = (s["in"] * prices["input"] + s["out"] * prices["output"] + s["w5m"] * prices["cache_write_5m"]
                 + s["w1h"] * prices["cache_write_1h"] + s["rd"] * prices["cache_read"]) / 1e6
    return s
rows = [("TOTAL", summarize(list(msgs.values())))]
now = datetime.datetime.now(datetime.timezone.utc)
for p in phases:
    a = ts(p["start"]); b = ts(p["end"]) if p.get("end") else now
    rows.append((p["name"] + f" [{p['start']} .. {p.get('end') or 'now'}]", summarize([r for r in msgs.values() if a <= r["t"] < b])))
models = sorted({str(r["model"]) for r in msgs.values()})
if not files:
    print("NO TRANSCRIPT FOUND under", root, "- token usage is not accessible; give a labelled ESTIMATE instead."); sys.exit(1)
md = "--md" in sys.argv
hdr = ["scope", "API calls", "input", "output", "cache write 5m", "cache write 1h", "cache read", "estimated credit usage (USD)"]
if md:
    print(f"Token usage as of {now.strftime('%Y-%m-%dT%H:%M:%SZ')} (source: {len(files)} transcript file(s) under ~/.claude/projects/, models: {', '.join(models)})\n")
    print("| " + " | ".join(hdr) + " |"); print("|" + "---|" * len(hdr))
    for name, s in rows: print(f"| {name} | {s['n']} | {s['in']:,} | {s['out']:,} | {s['w5m']:,} | {s['w1h']:,} | {s['rd']:,} | {s['cost']:.2f} |")
    print(f"\nPrices used ({prices['model']}, USD per MTok): input {prices['input']}, output {prices['output']}, cache write 5m {prices['cache_write_5m']}, "
          f"cache write 1h {prices['cache_write_1h']}, cache read {prices['cache_read']}; source {prices['source_url']} (retrieved {prices['retrieved_utc']}).")
    print("The cost column is an **estimate** (estimated credit usage); the authoritative figure is the account's usage/billing page.")
else:
    print(f"transcripts: {len(files)}; models: {models}; as of {now.isoformat()}")
    for name, s in rows:
        print(f"{name}\n   calls={s['n']} input={s['in']:,} output={s['out']:,} cache_write_5m={s['w5m']:,} cache_write_1h={s['w1h']:,} cache_read={s['rd']:,}  estimated credit usage = ${s['cost']:.2f}")
