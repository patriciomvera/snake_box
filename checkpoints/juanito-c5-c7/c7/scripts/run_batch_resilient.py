#!/usr/bin/env python3
import json, re, shutil, sys, traceback
from pathlib import Path
sys.path.insert(0, "/workspace/snake-in-the-box-q7/reflective_replay_work/c7_store4_pipeline")
import convert_replay_and_verify as crv

def fix_lean433_and_ns(path: Path):
    txt = path.read_text()
    new_txt = (
        txt.replace("(hm : 0<m)", "(hm : 0 < m)")
           .replace("(hi : i<m) (hj : j<m)", "(hi : i < m) (hj : j < m)")
           .replace("(hi : i<m)", "(hi : i < m)")
    )
    # Normalize "end Reuse27" -> "end Q7.VReach.Reuse27" if namespace is Q7.VReach.Reuse*
    m_ns = re.search(r'^namespace (Q7\.VReach\.Reuse\d+)', new_txt, re.M)
    if m_ns:
        full_ns = m_ns.group(1)
        short_ns = full_ns.split(".")[-1]
        new_txt = re.sub(rf'^end {short_ns}\b', f'end {full_ns}', new_txt, flags=re.M)
    if new_txt != txt:
        path.write_text(new_txt)
        return True
    return False

keys = sys.argv[1:]
cases = json.loads((crv.PKG / "cases.json").read_text())
accepted, failed = [], []
for k in keys:
    try:
        orig = crv.PKG / cases[k]["file"]
        cand = crv.GEN_ROOT / Path(cases[k]["file"]).name
        txt = orig.read_text()
        oks = re.findall(r'theorem ok\d+ : fits \(run ', txt)
        if len(oks) == 0:
            shutil.copy2(orig, cand)
            patched = fix_lean433_and_ns(cand)
            print(f"Passthrough (0-step) {k}: bytes={cand.stat().st_size} patched={patched}", flush=True)
        else:
            info = crv.convert_replay_file(orig, cand)
            patched = fix_lean433_and_ns(cand)
            print(f"Converted {k}: orig={info['orig_bytes']} -> new={cand.stat().st_size} B, live={info['live_steps']}, slots={info['max_slots']}, depth={info['depth']} patched={patched}", flush=True)
        res = crv.verify_candidate(k, cand, cases)
        if res.get("verdict") == "accepted":
            accepted.append(k)
        else:
            failed.append((k, f"verdict={res.get('verdict')} reason={res.get('reason')}"))
    except Exception as e:
        failed.append((k, f"{type(e).__name__}: {e}"))
        print(f"[ERROR {k}] {type(e).__name__}: {e}", flush=True)
        traceback.print_exc()

print(json.dumps({"total": len(keys), "accepted_count": len(accepted), "failed_count": len(failed), "accepted": accepted, "failed": failed}, indent=2), flush=True)
