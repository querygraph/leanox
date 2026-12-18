"""Compare LeanOx with stock Lean and slean, and draw the result.

    python3 tools/bench_compare.py run    results.json [--slean DIR]
    python3 tools/bench_compare.py render results.json chart.html

`run` times two things on this machine:

1. Kernel verification of the Init, Std and Lean import closures straight
   from the toolchain's .olean files: `leanchecker --fresh`, `leanox check`
   and `slean-kcheck check --olean`, on one thread and on eight.
2. Standalone .lean files from LeanOx's own examples, through each
   front end. This part is not like for like: `leanox native` has a small
   built-in prelude and does not generate code.

Every figure is the median wall time of three interleaved runs and the
largest peak resident size, except the one-thread stock baselines, which
run once. `render` writes one self-contained HTML page.
"""
from pathlib import Path
import argparse
import html
import json
import platform
import re
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LEANOX = ROOT / "_build/default/bin/main.exe"
THREADS = 8


def timed_output(cmd, env=None):
    """Wall seconds, peak resident bytes and output of one macOS run."""
    p = subprocess.run(["/usr/bin/time", "-l", *map(str, cmd)], capture_output=True, text=True, env=env)
    if p.returncode != 0:
        raise SystemExit(f"failed: {' '.join(map(str, cmd))}\n{p.stderr[-2000:]}")
    real = re.search(r"([\d.]+) real", p.stderr)
    rss = re.search(r"(\d+)\s+maximum resident set size", p.stderr)
    return float(real.group(1)), int(rss.group(1)), p.stdout + '\n' + p.stderr


def timed(cmd, env=None):
    seconds, rss, _ = timed_output(cmd, env)
    return seconds, rss


def measure(rows, repeat=3):
    """rows: label -> (command, runs). Interleaved, so drift hits all alike."""
    samples = {label: [] for label in rows}
    for i in range(repeat):
        for label, (cmd, runs) in rows.items():
            if i < runs:
                print(f"  {label} #{i + 1}", file=sys.stderr, flush=True)
                samples[label].append(timed(cmd))
    return [{"label": label,
             "seconds": statistics.median(t for t, _ in runs),
             "rss": max(r for _, r in runs),
             "runs": len(runs)} for label, runs in samples.items()]


def waves(width, depth):
    for level in range(depth):
        for lane in range(width):
            arg = "n" if level == 0 else f"wave{level - 1}_{lane} n"
            yield f"def wave{level}_{lane} (n : Nat) : Nat := {arg} + 1\n"


def cases(count, width):
    for i in range(count):
        name = f"Row{i}"
        yield f"inductive {name} where\n"
        for j in range(width):
            yield f"  | c{j} (x : Nat)\n"
        yield f"""
theorem recover{i} (a b : Nat) (h : {name}.c0 a = {name}.c0 b) : a = b := by
  injection h

theorem distinct{i} (a b : Nat) (h : {name}.c0 a = {name}.c{width-1} b) : False := by
  injection h

theorem tag{i} : {name}.ctorIdx ({name}.c{width-1} 0) = {width-1} := rfl

"""


def out(cmd):
    return subprocess.check_output(cmd, text=True, stderr=subprocess.STDOUT).strip()


def run(args):
    libdir = out(["lean", "--print-libdir"])
    slean = Path(args.slean)
    kcheck = slean / "target/release/slean-kcheck"
    front = slean / "target/release/slean"
    result = {
        "machine": out(["sysctl", "-n", "machdep.cpu.brand_string"]),
        "cores": int(out(["sysctl", "-n", "hw.ncpu"])),
        "memory_gib": round(int(out(["sysctl", "-n", "hw.memsize"])) / 2**30),
        "os": platform.platform(),
        "lean": out(["lean", "--version"]),
        "leanox": out(["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"]),
        "slean": out(["git", "-C", str(slean), "rev-parse", "--short", "HEAD"]),
        "threads": THREADS, "olean": [], "source": [],
    }
    for root, note in [("Init", "Core prelude & Init closure"), ("Std", "Standard library closure"),
                       ("Lean", None)]:
        print(f"{root}.olean", file=sys.stderr)
        checked = subprocess.run([LEANOX, "check", "-j", str(THREADS), f"{libdir}/{root}.olean"],
                                 capture_output=True, text=True).stderr
        count = int(re.search(r"(\d+) declarations, 0 errors", checked).group(1))
        rows = {"Stock Lean (1T)": (["leanchecker", "--fresh", root], 1)}
        for j in (1, THREADS):
            rows[f"LeanOx ({j}T)"] = ([LEANOX, "check", "-j", j, f"{libdir}/{root}.olean"], 3)
        for j in (1, THREADS):
            rows[f"slean ({j}T)"] = ([kcheck, "check", "--olean", f"--roots={root}", "-j", j, libdir], 3)
        result["olean"].append({"name": f"{root}.olean", "note": note or f"{count:,} declarations",
                                "declarations": count, "rows": measure(rows)})
    bench = ROOT / "_build/bench"
    bench.mkdir(parents=True, exist_ok=True)
    (bench / "Cases.lean").write_text("".join(cases(16, 32)))
    (bench / "Waves.lean").write_text("".join(waves(16, 128)))
    files = [(bench / "Cases.lean", "512 constructors + 48 proofs"),
             (bench / "Waves.lean", "128 × 16 = 2,048 simple defs"),
             (ROOT / "examples/Patterns.lean", "Pattern matching example"),
             (ROOT / "examples/Equations.lean", "Recursive equations example")]
    for path, note in files:
        print(path.name, file=sys.stderr)
        rows = {f"Stock Lean ({THREADS}T)": (["lean", "-j", THREADS, path], 3)}
        if front.exists():
            rows[f"slean ({THREADS}T)"] = ([front, "-j", THREADS, path], 3)
        for j in (1, THREADS):
            rows[f"LeanOx ({j}T)"] = ([LEANOX, "native", "-j", j, path], 3)
        result["source"].append({"name": path.name, "note": note, "rows": measure(rows)})
    Path(args.results).write_text(json.dumps(result, indent=1))


COLOR = {"Stock Lean": "#64748b", "LeanOx": "#ea580c", "slean": "#059669"}


def tool(label):
    return label.split(" (")[0]


def size(rss):
    return f"{rss / 2**30:.2f} GiB" if rss >= 2**30 else f"{rss / 2**20:.0f} MiB"


def secs(t, digits):
    return f"{t:.{digits}f} s"


def bars(rows, scale, digits, verdict=None):
    parts = []
    for r in rows:
        name = tool(r["label"])
        width = max(0.4, 100 * r["seconds"] / scale)
        note = f'<span class="win">{html.escape(verdict)}</span>' if verdict and r is rows[-1] else ""
        parts.append(
            f'<div class="row"><div class="label" style="color:{COLOR[name] if name != "Stock Lean" else "#475569"}">'
            f'{html.escape(r["label"])}</div><div class="track"><div class="bar" style="width:{width:.2f}%;'
            f'background:{COLOR[name]}"></div><span class="value">{secs(r["seconds"], digits)}</span>'
            f'<span class="rss">({size(r["rss"])})</span>{note}</div></div>')
    return "\n".join(parts)


def find(rows, label):
    return next(r["seconds"] for r in rows if r["label"] == label)


def render(args):
    d = json.loads(Path(args.results).read_text())
    version = html.escape(d["lean"].split("version ", 1)[1].split(",")[0])
    n = d["threads"]
    scale = max(r["seconds"] for g in d["olean"] for r in g["rows"]) * 1.32
    groups = []
    for g in d["olean"]:
        stock, ox1, oxn = (find(g["rows"], k) for k in ("Stock Lean (1T)", "LeanOx (1T)", f"LeanOx ({n}T)"))
        sl = find(g["rows"], f"slean ({n}T)")
        verdict = f"LeanOx {n}T: {stock / oxn:.1f}× faster than Stock · {oxn / sl:.2f}× the time of slean {n}T"
        order = ["Stock Lean (1T)", "slean (1T)", f"slean ({n}T)", "LeanOx (1T)", f"LeanOx ({n}T)"]
        rows = [next(r for r in g["rows"] if r["label"] == k) for k in order]
        groups.append(f'<div class="group"><div class="what"><div class="file">{g["name"]}</div>'
                      f'<div class="note">{html.escape(g["note"])}</div></div>'
                      f'<div class="rows">{bars(rows, scale, 2, verdict)}</div></div>')
    cards = []
    for g in d["source"]:
        top = max(r["seconds"] for r in g["rows"]) * 1.45
        cards.append(f'<div class="card"><div class="head"><span class="file">{g["name"]}</span>'
                     f'<span class="note">{html.escape(g["note"])}</span></div>{bars(g["rows"], top, 3)}</div>')
    has_slean_front = any(tool(r["label"]) == "slean" for g in d["source"] for r in g["rows"])
    missing = "" if has_slean_front else " The slean front end was not built on this machine, so it has no bars here."
    page = f"""<!doctype html><meta charset="utf-8"><title>slean vs. Stock Lean vs. LeanOx</title>
<style>
body {{ margin:0; background:#fff; color:#0f172a; font:15px/1.35 Inter,-apple-system,"Helvetica Neue",Arial,sans-serif; }}
.page {{ width:1000px; padding:28px 38px 22px; }}
.kicker {{ color:#059669; font-weight:700; font-size:10px; letter-spacing:.14em; text-transform:uppercase; }}
h1 {{ margin:4px 0 14px; font-size:25px; letter-spacing:-.03em; }}
.legend {{ float:right; margin-top:-38px; font-size:11.5px; font-weight:600; }}
.legend i {{ display:inline-block; width:9px; height:9px; border-radius:2px; margin:0 5px 0 14px; }}
h2 {{ font-size:12.5px; margin:14px 0 6px; clear:both; }}
.pill {{ float:right; font-size:9.5px; font-weight:700; padding:3px 9px; border-radius:99px; }}
.good {{ color:#047857; background:#ecfdf5; border:1px solid #a7f3d0; }}
.warn {{ color:#b45309; background:#fffbeb; border:1px solid #fde68a; }}
hr {{ border:0; border-top:1px solid #e2e8f0; margin:10px 0; }}
.group {{ display:flex; align-items:center; padding:7px 0; border-bottom:1px solid #f1f5f9; }}
.what {{ width:150px; }} .rows {{ flex:1; }}
.file {{ font:700 13px "SF Mono",Menlo,monospace; }} .note {{ color:#64748b; font-size:10px; }}
.row {{ display:flex; align-items:center; height:20px; }}
.label {{ width:104px; text-align:right; padding-right:10px; font-size:10px; font-weight:600; }}
.track {{ flex:1; display:flex; align-items:center; border-left:1px solid #e2e8f0; white-space:nowrap; }}
.bar {{ height:12px; border-radius:2px; }}
.value {{ font-weight:700; font-size:10.5px; margin-left:7px; }}
.rss {{ color:#64748b; font-size:9.5px; margin-left:4px; }}
.win {{ color:#c2410c; background:#fff7ed; font-size:9.5px; font-weight:700; margin-left:8px; padding:1px 6px; border-radius:3px; }}
.caveat {{ background:#fffbeb; border:1px solid #fde68a; border-radius:5px; padding:7px 11px; font-size:10px; color:#78350f; }}
.grid {{ display:grid; grid-template-columns:1fr 1fr; gap:10px 18px; margin-top:9px; }}
.card {{ background:#f8fafc; border:1px solid #e2e8f0; border-radius:5px; padding:8px 11px; }}
.card .head {{ display:flex; justify-content:space-between; align-items:baseline; margin-bottom:3px; }}
.card .label {{ width:84px; }} .card .track {{ border-left:0; }}
.foot {{ color:#64748b; font-size:9.5px; display:flex; justify-content:space-between; }}
.foot b {{ color:#0f172a; }}
</style>
<div class="page">
<div class="kicker">Lean {version} benchmark · {html.escape(d["machine"])} ({d["cores"]}-core, {d["memory_gib"]} GB) · lower is faster</div>
<h1>slean vs. Stock Lean vs. LeanOx</h1>
<div class="legend"><i style="background:{COLOR['Stock Lean']}"></i>Stock Lean<i style="background:{COLOR['LeanOx']}"></i>LeanOx<i style="background:{COLOR['slean']}"></i>slean</div>
<hr>
<h2>1. Direct .olean Full-Closure Kernel Verification
<span class="pill good">Like for like · the same stock v{version} .olean files, every declaration</span></h2>
{"".join(groups)}
<h2>2. Standalone .lean Source Files (from LeanOx's own examples)
<span class="pill warn">Not like for like · different scope</span></h2>
<div class="caveat"><b>Caveat:</b> <code>leanox native</code> runs a Lean subset with a small built-in prelude instead of importing <code>Init</code>, and does not generate code or run linters.{missing}</div>
<div class="grid">{"".join(cards)}</div>
<hr>
<div class="foot"><span><b>slean</b> {d["slean"]} (<code>slean-kcheck check --olean</code>) · <b>Stock Lean</b> v{version} (<code>leanchecker --fresh</code>) · <b>LeanOx</b> {d["leanox"]} (<code>leanox check</code>, OxCaml)</span>
<span>Median of 3 interleaved runs (1 run for 1T stock baselines) · peak RSS in parentheses · nT = checking threads; slean and LeanOx both decode the .olean files on every core</span></div>
</div>
"""
    Path(args.page).write_text(page)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run")
    r.add_argument("results")
    r.add_argument("--slean", default=str(ROOT / "_ref/slean"))
    r.set_defaults(go=run)
    v = sub.add_parser("render")
    v.add_argument("results")
    v.add_argument("page")
    v.set_defaults(go=render)
    args = p.parse_args()
    args.go(args)


if __name__ == "__main__":
    main()
