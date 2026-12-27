#!/usr/bin/env python3
"""Exact one-leaf adapter for the accepted compact214 emitter. No solver, no Lean.
Input: original public package directory and exact catalog subset (cases, pins).
Deps: immutable Juanito legacy_converter_v0 scripts (1465b76...). Output unverified
until unchanged OMA checker. Never run on already accepted/live targets."""
import argparse, hashlib, json, re, sys
from pathlib import Path
PINS={
 "emit_compact_214.py":"54504f41361bf882a924d93531cf4b27a3eab440a4c920708122c5ee072c279f",
 "generate_c7_splits.py":"d6da61503c6e45b3bc1f971502ffeeb37e31cd0c33f76421f3791f043913b7ab",
 "build_vseven_21433121_store4.py":"38679b59d3fe98a7d06d7890f996c95e83618e79b3b82362bb4f175a5ffd919f"}
def sha(b): return hashlib.sha256(b).hexdigest()
def replace_once(s,a,b):
 assert s.count(a)==1, a
 return s.replace(a,b,1)
def load_emitter(dep, pkg):
 for k,h in PINS.items(): assert sha((dep/k).read_bytes())==h, k
 src=(dep/"emit_compact_214.py").read_text(encoding="utf-8").split("def verify_compact_root(",1)[0]
 src=replace_once(src,"import argparse, fcntl,","import argparse,")
 src=replace_once(src,'W = Path("/workspace/snake-in-the-box-q7/reflective_replay_work")','W = Path('+repr(str(dep))+')')
 src=replace_once(src,'PKG = Path("/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal")','PKG = Path('+repr(str(pkg))+')')
 src=replace_once(src,'sys.path.insert(0, "/workspace/snake-in-the-box-q7/c7_delivery_work")','sys.path.insert(0, '+repr(str(dep))+')')
 src=replace_once(src,"out_path.write_text(full_text)",'out_path.write_text(full_text, encoding="utf-8", newline="\\n")')
 src=replace_once(src,"assert len(leaf_keys) >= 2", "assert leaf_keys == [root_key] and cases[root_key]['subgoals']==0")
 src=replace_once(src,"                dag.append((i, a, b, vc))","                assert a < i and b < i and vc == combine(va,vb)\n                dag.append((i, a, b, vc))\n            assert c == 0, 'nonzero encoded tail'")
 # Original lint demands literal 'theorem OMA.solution'; the accepted emitter
 # fully closes the qualified namespace before this root declaration.
 env={"__name__":"legacy_single_compact","__file__":str(dep/"emit_compact_214.py")}
 exec(compile(src,env["__file__"],"exec"),env)
 return env
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--deps",type=Path,required=True);ap.add_argument("--pkg",type=Path,required=True);ap.add_argument("--catalog",type=Path,required=True);ap.add_argument("--out",type=Path,required=True);ap.add_argument("keys",nargs="+")
 a=ap.parse_args();d=json.loads(a.catalog.read_text(encoding="utf-8"));cases=d["cases"];pins=d["pins"]
 a.out.mkdir(parents=True,exist_ok=True)
 env=load_emitter(a.deps.resolve(),a.pkg.resolve()); rows=[]
 for k in a.keys:
  c=cases[k]; assert c["subgoals"]==0
  for f in [c["file"],*c["inputs"]]:
   assert sha((a.pkg/f).read_bytes())==pins[f]["sha256"],f
  assert cases[k[:-1]]["file"]==c["inputs"][-1]
  old=(a.pkg/c["file"]).read_bytes().decode("utf-8")
  ns=re.search(r"^namespace (Q7\.VReach\.Reuse\w*)$",old,re.M).group(1)
  dest=a.out/"compact"/c["file"]
  try:
   row=env["emit_compact_root"](k,cases,dest)
   b=dest.read_bytes();s=b.decode("utf-8")
   assert sha(b)==row["sha256"] and len(b)==row["bytes"]<=524288 and row["leaves_covered"]==1 and row["max_slots"]<=8192
   assert re.search(r"^end "+re.escape(ns)+r"$",s,re.M) and s.count("theorem OMA.solution :")==1
   target="OMA.R_"+c["target"].rsplit(".H",1)[0].replace(".","_")+".H"+c["target"].rsplit(".H",1)[1]
   assert "theorem OMA.solution : "+target+" :=" in s
   assert s.splitlines()[0]==old.splitlines()[0]
   row.update({"actual_sha256":sha(b),"actual_bytes":len(b),"old_sha256":c["sha256"],"inputs":c["inputs"],"status":"source candidate, kernel pending"})
  except Exception as e:
   row={"key":k,"error":repr(e),"old_sha256":c["sha256"]}
  # Exact fallback: close full qualified namespace, preserve every other byte.
  short=ns.rsplit(".",1)[-1]
  if re.search(r"^end "+short+r"$",old,re.M):
   fb=replace_once(old,"\nend "+short+"\n","\nend "+ns+"\n")
   assert replace_once(fb,"\nend "+ns+"\n","\nend "+short+"\n")==old
   fp=a.out/"namespace-only"/c["file"];fp.parent.mkdir(parents=True,exist_ok=True);fp.write_bytes(fb.encode("utf-8"))
   row["namespace_only_sha256"]=sha(fp.read_bytes())
  rows.append(row)
  print(json.dumps(row,ensure_ascii=False),flush=True)
 (a.out/"manifest.json").write_text(json.dumps(rows,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
if __name__=="__main__":main()
