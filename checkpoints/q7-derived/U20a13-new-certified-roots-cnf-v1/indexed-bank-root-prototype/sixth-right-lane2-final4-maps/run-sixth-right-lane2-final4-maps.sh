#!/usr/bin/env bash
# Exact seven-gate sequential standard warm official checker. No solver/submission.
set -euo pipefail
umask 077
[[ $# = 4 ]]
[[ "$4" =~ ^shard[1-4]$ ]]
pkg="$(cd "$1" && pwd)";run="$2";oma="$3"
[[ "$run" == /* && ! -e "$run" ]]
mkdir -p "$run/receipts"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 GIT_TERMINAL_PROMPT=0
export PATH="$HOME/.elan/bin:$PATH"
export OMA_FC="$run/FC" OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519
unset LEAN_PATH LEAN_SRC_PATH OMA_LINT_BASE_FILES OMA_CHECK OMA_CHECK_GIT_SOURCE OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_PREVIEW_KEY MATHLIB_CACHE_GET_URL MATHLIB_CACHE_FROM
(cd "$pkg";sha256sum --quiet -c SHA256SUMS)
echo 'c770d4c2ad2456bb5213e26c6a31d6509ba0d5d737bd9a1541e1c9b9c5d13540  '"$pkg/PILOT-SCOPE.json" |sha256sum -c -
test "$(git -C "$oma" rev-parse HEAD)" = "$OMA_LINT_BASE"
test -z "$(git -C "$oma" status --porcelain)"
while read -r blob checksum name;do
  test "$(git -C "$oma" rev-parse "$OMA_LINT_BASE:$name")" = "$blob"
  test "$(git -C "$oma" hash-object "$oma/$name")" = "$blob"
  printf '%s  %s\n' "$checksum" "$oma/$name" |sha256sum --quiet -c -
done < "$pkg/oma-objects.txt"
python3 - "$pkg" "$run/keys.txt" "$4" <<'PY'
import pathlib,json,sys,hashlib,zipfile
p,o=map(pathlib.Path,sys.argv[1:3]); group=sys.argv[3]
m=json.loads((p/"PILOT-SCOPE.json").read_bytes());c=json.loads((p/"cases.json").read_bytes())
ks=m["selector"]
assert list(c)==ks==m["selector"] and c==m["cases"] and group in m["groups"]
mid=json.loads((p/"ACTUAL-EIGHT-MIDPOINTS.json").read_bytes())
assert mid["actual"]==8 and not mid["missing"] and not mid["duplicates"]
for row in mid["rows"]:
 k=row["key"];v=json.loads((p/(k+"-actual-verdict.json")).read_bytes());lin=json.loads((p/(k+"-actual-lineage.json")).read_bytes())
 assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and lin["rev"]==m["checker"] and lin["sha256"]==row["sourceSHA"]
 assert hashlib.sha256((p/(k+"-actual-verdict.json")).read_bytes()).hexdigest()==row["verdictSHA"]
 assert c[ks[0]]["sha256"]!=row["sourceSHA"]
row=next(r for r in mid["rows"] if r["key"]=="mid07")
assert row==m["caseMid07"] and row["sourceSHA"]=="3d2ae697b1925ea0b798382624d325ab3e3977fb8a21a58c1f5fa70c3b7ac39c"
prev=json.loads((p/"SECOND-TRANSITION-COMPLETE.json").read_bytes())
assert prev["actual"]==23 and prev["noMissing"] and prev["outputCut"]==2415 and prev["checker"]==m["checker"]
third=json.loads((p/"THIRD-LEFT-TRANSITION-COMPLETE.json").read_bytes())
assert third["actual"]==25 and third["noMissing"] and third["noDuplicates"] and third["outputCut"]==3106 and third["checker"]==m["checker"] and len(third["edges"])==24 and all(rr["guard"] for rr in third["rows"])
mid4=json.loads((p/"ACTUAL-FOURTH-MIDPOINT.json").read_bytes());assert mid4["actual"]==1 and mid4["checker"]==m["checker"]
row=mid4["rows"][0]
with zipfile.ZipFile(p/"ACTUAL-FOURTH-MIDPOINT.zip") as zz:
 assert zz.testzip() is None
 base="u13-lean-run/receipts/"+row["key"]+"/"
 for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
 v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
 assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
 assert row["sourceSHA"]=="758e9b7671d447ea731c00acc293d80f49aa69bbd1cecbcedc2297f92969aa86" and m["pins"][row["file"]]["sha"]==row["sourceSHA"]
rep=json.loads((p/"ACTUAL-FOURTH-REPRESENTATIVE.json").read_bytes());assert rep["actual"]==5 and rep["checker"]==m["checker"] and not rep["missing"] and not rep["duplicates"]
with zipfile.ZipFile(p/"ACTUAL-FOURTH-REPRESENTATIVE.zip") as zz:
 assert zz.testzip() is None
 for row in rep["rows"]:
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
r7=json.loads((p/"ACTUAL-FOURTH-ROOT6.json").read_bytes());assert r7["actual"]==6 and not r7["missing"] and not r7["duplicates"] and r7["checker"]==m["checker"]
with zipfile.ZipFile(p/"ACTUAL-FOURTH-ROOT6.zip") as zz:
 assert zz.testzip() is None
 for row in r7["rows"]:
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
audit=json.loads((p/"FOURTH-MAP-SOURCE-AUDIT.json").read_bytes())
assert audit["finalMapRanges"]==[[0,960],[960,1920],[1920,2880],[2880,3842]] and audit["mapRows"]==3842 and audit["appendRows"]==4297
assert audit["actualPacketsSeal"]=="00ce0945fa1e855a34326caf3e42da1d9ad02c4f"
roots=[r for r in rep["rows"] if r["file"].startswith("reductions/")]+r7["rows"]
assert len(roots)==10 and any(r["sourceSHA"]==audit["priorMapRootSHA"]=="505a1753eb832f7093c8c29e0cbef95eba8d47512f715b7781ff44af23453dde" for r in roots)
packet=json.loads((p/"ALL-NINE-PACKETS-COMPLETE.json").read_bytes())
assert packet["checker"]==m["checker"] and packet["originalPackets"]==9 and packet["effectiveChecks"]==11 and len(packet["rows"])==11
zipkeys={"ACTUAL-FOURTH-REPRESENTATIVE.zip":["fourth_rep05"],"ACTUAL-PACKET-SHARD1.zip":["fourth_packet09","fourth_packet04","fourth_packet02"],"ACTUAL-PACKET-SHARD3.zip":["fourth_packet07","fourth_packet06","fourth_packet03"],"ACTUAL-SPLIT08.zip":["fourth08_split_root","fourth08_split_h1","fourth08_split_h2"],"ACTUAL-PACKET05.zip":["fourth_packet05"]}
rowmap={r["key"]:r for r in packet["rows"]}
assert set(rowmap)==set(k for keys in zipkeys.values() for k in keys)
for file,keys in zipkeys.items():
 with zipfile.ZipFile(p/file) as zz:
  assert zz.testzip() is None
  for k in keys:
   row=rowmap[k];base="u13-lean-run/receipts/"+k+"/"
   for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
   assert m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
   for f,h in row["orderedAncestors"]: assert m["pins"]["reductions/"+f]["sha"]==h
left=json.loads((p/"FOURTH-LEFT-TRANSITION-COMPLETE.json").read_bytes())
assert left["checker"]==m["checker"] and left["actual"]==25 and left["noMissing"] and left["noDuplicates"] and left["inputCut"]==3106 and left["outputCut"]==3645 and left["edgeCount"]==24 and len(left["edges"])==24
assert len(left["rows"])==25 and len(set(r["sourceSHA"] for r in left["rows"]))==25 and all(r["guard"] for r in left["rows"])
for i in range(1,5):
 row=next(r for r in left["rows"] if r["key"]==f"fourth_map{i:02d}")
 with zipfile.ZipFile(p/f"ACTUAL-FOURTH-MAP{i}.zip") as zz:
  assert zz.testzip() is None
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
a=json.loads((p/"FIFTH-RIGHT-REP-SOURCE-AUDIT.json").read_bytes())
assert a["inputCut"]==3645 and a["outputCut"]==5379 and a["rows"]==1734 and a["hints"]==15992 and a["packetCount"]==21 and a["maxPacketHints"]==898
assert a["inputRows"]==3842 and a["exactFinalMapRows"]==3909 and a["appendRows"]==5576 and a["exactAllHintMasks"] and a["allOriginalRowsPreserved"]
assert a["parentSource"]["sha256"]=="758e9b7671d447ea731c00acc293d80f49aa69bbd1cecbcedc2297f92969aa86"
assert a["records"][0]["rows"]==32 and a["records"][0]["hints"]==894 and a["records"][0]["seeds"]==277
rep5=json.loads((p/"ACTUAL-FIFTH-REPRESENTATIVE.json").read_bytes())
assert rep5["actual"]==6 and rep5["checker"]==m["checker"] and not rep5["missing"]
with zipfile.ZipFile(p/"ACTUAL-FIFTH-REPRESENTATIVE.zip") as zz:
 assert zz.testzip() is None
 for row in rep5["rows"]:
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
r17=json.loads((p/"FIFTH-ROOT17-SOURCE-AUDIT.json").read_bytes())
assert r17["remainingRootCount"]==17 and r17["finalMapRanges"]==[[0,960],[960,1920],[1920,2880],[2880,3909]]
assert all(r17["priorRepFiles"][row["file"]]["sha256"]==row["sourceSHA"] for row in rep5["rows"])
assert r17["source"]["records"]==a["records"] and r17["source"]["finalMapOrdinals"]==a["finalMapOrdinals"]
ar17=json.loads((p/"ACTUAL-FIFTH-ROOT17.json").read_bytes())
assert ar17["actual"]==17 and ar17["checker"]==m["checker"] and not ar17["missing"]
with zipfile.ZipFile(p/"ACTUAL-FIFTH-ROOT17.zip") as zz:
 assert zz.testzip() is None
 for row in ar17["rows"]:
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert r17["files"][row["file"]]["sha256"]==row["sourceSHA"] and m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
pkt=json.loads((p/"FIFTH-PACKET20-SOURCE-AUDIT.json").read_bytes())
assert pkt["packetCount"]==20 and pkt["totalAdds"]==1702 and pkt["totalHints"]==15098 and pkt["maxHints"]==898 and pkt["exactAllHintMasks"] and pkt["finalMapHeld"]
assert pkt["actualRoot17Ref"]=="039c36f867295eea2a1ee6471abdc78cd0a81be4" and pkt["firstPacketSHA"]==rep5["rows"][-1]["sourceSHA"]
actualroots={r["file"]:r["sourceSHA"] for r in rep5["rows"]+ar17["rows"] if r["file"].startswith("reductions/")}
assert len(actualroots)==22 and actualroots==pkt["allRootHashes"]
allpkt=json.loads((p/"ALL21-PACKETS-COMPLETE.json").read_bytes())
assert allpkt["actual"]==21 and allpkt["checker"]==m["checker"] and len(allpkt["rows"])==21 and len(set(r["sourceSHA"] for r in allpkt["rows"]))==21
zipkeys={"ACTUAL-FIFTH-REPRESENTATIVE.zip":["fifth_rep06"],"FIFTH-FIRST6-SHARD1.zip":[f"fifth_packet{i:02d}" for i in range(2,5)],"FIFTH-FIRST6-SHARD2.zip":[f"fifth_packet{i:02d}" for i in range(5,8)],**{f"FIFTH-NEXT12-SHARD{i+1}.zip":[f"fifth_packet{j:02d}" for j in range(8+3*i,11+3*i)] for i in range(4)},"FIFTH-LAST2-SHARD1.zip":["fifth_packet20"],"FIFTH-LAST2-SHARD2.zip":["fifth_packet21"]}
rowmap={r["key"]:r for r in allpkt["rows"]};assert set(rowmap)==set(k for keys in zipkeys.values() for k in keys)
for file,keys in zipkeys.items():
 with zipfile.ZipFile(p/file) as zz:
  assert zz.testzip() is None
  for k in keys:
   row=rowmap[k];base="u13-lean-run/receipts/"+k+"/"
   for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
   assert m["pins"][row["file"]]["sha"]==row["sourceSHA"] and all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
   for f,h in row["orderedAncestors"]: assert m["pins"]["reductions/"+f]["sha"]==h
fm=json.loads((p/"FIFTH-MAP-SOURCE-AUDIT.json").read_bytes())
assert fm["finalMapRanges"]==[[0,960],[960,1920],[1920,2880],[2880,3909]] and fm["mapRows"]==3909 and fm["appendRows"]==5576 and fm["actualPacketsSeal"]=="28bdc5a08a0c5b13b96c4a188a2a29badb68e917"
assert fm["priorMapRootSHA"]=="4cd5db9c9584260af4c6c9ff6d213823edc059476a7747b9dced94f218d79247" and actualroots["reductions/"+fm["finalMapRoot"]+".lean"]==fm["priorMapRootSHA"]
right=json.loads((p/"FIFTH-RIGHT-TRANSITION-COMPLETE.json").read_bytes())
assert right["checker"]==m["checker"] and right["actual"]==47 and right["noMissing"] and right["noDuplicates"] and right["inputCut"]==3645 and right["outputCut"]==5379 and right["edgeCount"]==46 and len(right["edges"])==46
assert len(right["rows"])==47 and len(set(r["sourceSHA"] for r in right["rows"]))==47 and all(r["guard"] for r in right["rows"])
for i in range(1,5):
 row=next(r for r in right["rows"] if r["key"]==f"fifth_map{i:02d}")
 with zipfile.ZipFile(p/f"ACTUAL-FIFTH-MAP{i}.zip") as zz:
  assert zz.testzip() is None
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"] and m["pins"][row["file"]]["sha"]==row["sourceSHA"] and c[ks[0]]["sha256"]!=row["sourceSHA"]
a6=json.loads((p/"SIXTH-MIDPOINT-SOURCE-AUDIT.json").read_bytes())
assert a6["inputCut"]==5379 and a6["midpoint"]==5897 and a6["outputCut"]==8867 and a6["inputRows"]==3909 and a6["midRows"]==3928 and a6["outputRows"]==4460
assert a6["priorDecoderReproduced"] and a6["originalParentStatementExact"] and a6["sixthTransitionRows"]==518 and a6["sixthTransitionHints"]==15995
mid6=json.loads((p/"ACTUAL-SIXTH-MIDPOINT.json").read_bytes())
assert mid6["actual"]==1 and mid6["checker"]==m["checker"]
row=mid6["rows"][0]
with zipfile.ZipFile(p/"ACTUAL-SIXTH-MIDPOINT.zip") as zz:
 assert zz.testzip() is None
 base="u13-lean-run/receipts/"+row["key"]+"/"
 for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
 v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
 assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]=="779aebb6f806dbc183ace475aad8968b158646bd4f764cbfdece678d79cb2fd6"
 assert m["pins"][row["file"]]["sha"]==row["sourceSHA"]==a6["sourceSHA"]
o6=json.loads((p/"SIXTH-ORIGIN-ALL19-SOURCE-AUDIT.json").read_bytes())
assert o6["actualMidpointRef"]=="ff1d83771ce3f55fe5f811b3a267952043aee066" and o6["inputCut"]==5379 and o6["outputCut"]==5897 and o6["inputRows"]==3909 and o6["outputRows"]==3928 and o6["appendRows"]==4427
assert o6["packetCount"]==19 and o6["roots"]==20 and o6["rows"]==518 and o6["hints"]==15995 and o6["exactAllHintMasks"] and o6["directOriginOrdinalRoundtripAll"] and o6["allOriginalRowsPreserved"]
actualroot=json.loads((p/"ACTUAL-SIXTH-ORIGIN-ROOT.json").read_bytes())
assert actualroot["actual"]==1 and actualroot["checker"]==m["checker"]
rr=actualroot["rows"][0]
with zipfile.ZipFile(p/"ACTUAL-SIXTH-ORIGIN-ROOT.zip") as zz:
 assert zz.testzip() is None
 base="u13-lean-run/receipts/"+rr["key"]+"/"
 for name,h in rr["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
 v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
 assert rr["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==rr["sourceSHA"]=="67b580464ddd8197201d77f7273931d646a4512e91b1a5cdf812981906747462"
 assert m["pins"][rr["file"]]["sha"]==rr["sourceSHA"] and rr["file"]==o6["firstRoot"]
rep8=json.loads((p/"SIXTH-ORIGIN-REP8-SOURCE-AUDIT.json").read_bytes())
assert rep8["selectedPacket"]==8 and rep8["selectedRecord"]["rows"]==30 and rep8["selectedRecord"]["hints"]==889 and rep8["selectedRecord"]["seeds"]==242 and rep8["directOriginOrdinalRoundtrip"]==4125 and rep8["directOriginBank"] and rep8["exactAllHintMasks"]
assert rep8["selectedFiles"][rr["file"]]["sha256"]==rr["sourceSHA"]
ar8=json.loads((p/"ACTUAL-SIXTH-ORIGIN-REP8.json").read_bytes())
assert ar8["actual"]==6 and ar8["checker"]==m["checker"] and not ar8["missing"]
with zipfile.ZipFile(p/"ACTUAL-SIXTH-ORIGIN-REP8.zip") as zz:
 assert zz.testzip() is None
 for row in ar8["rows"]:
  base="u13-lean-run/receipts/"+row["key"]+"/"
  for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
  v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
  assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
  assert m["pins"][row["file"]]["sha"]==row["sourceSHA"]==rep8["selectedFiles"][row["file"]]["sha256"]
  assert all(c[k]["sha256"]!=row["sourceSHA"] for k in ks)
assert ar8["rows"][-1]["sourceSHA"]=="e39b15e5608e7ae4c527b74bdc154c021e2749b9bdf8e38593a09ff8a29d54b5"
d14=json.loads((p/"SIXTH-ORIGIN-RESIDUAL14-SELECTORS.json").read_bytes())
assert d14["rootCount"]==14 and list(map(len,d14["groups"].values()))==[1,9,3,1]
ar20=json.loads((p/"ACTUAL-SIXTH-ORIGIN-ALL20-ROOTS.json").read_bytes())
assert ar20["actual"]==20 and ar20["roots"]==20 and ar20["checker"]==m["checker"] and len(ar20["root14Rows"])==14 and len(ar20["rows"])==20
rowmap={r["key"]:r for r in ar20["root14Rows"]}
assert set(rowmap)==set(d14["selector"])
for i in range(1,5):
 groupname=f"shard{i}";fname=f"ACTUAL-SIXTH-ORIGIN-ROOT14-SHARD{i}.zip"
 with zipfile.ZipFile(p/fname) as zz:
  assert zz.testzip() is None
  assert zz.read("u13-lean-run/keys.txt").decode().split()==d14["groups"][groupname]
  for k in d14["groups"][groupname]:
   row=rowmap[k];base="u13-lean-run/receipts/"+k+"/"
   for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]
   assert m["pins"][row["file"]]["sha"]==row["sourceSHA"]==d14["cases"][k]["sha256"]==o6["files"][row["file"]]["sha256"]
actualroots={r["file"]:r["sourceSHA"] for r in ar20["rows"]}
assert len(actualroots)==20 and all(o6["files"][f]["sha256"]==h for f,h in actualroots.items())
packet=json.loads((p/"ALL19-PACKETS-COMPLETE.json").read_bytes())
assert packet["actual"]==19 and packet["rootActual"]==20 and packet["checker"]==m["checker"]
rowmap={r["key"]:r for r in packet["rows"]}
zipkeys=json.loads("{\"ACTUAL-SIXTH-PACKET-shard5.zip\":[\"sixth_packet10\",\"sixth_packet14\"],\"ACTUAL-SIXTH-PACKET-shard3.zip\":[\"sixth_packet04\",\"sixth_packet02\"],\"ACTUAL-SIXTH-PACKET-shard7.zip\":[\"sixth_packet09\",\"sixth_packet01\"],\"ACTUAL-SIXTH-PACKET-shard1.zip\":[\"sixth_packet07\",\"sixth_packet19\"],\"ACTUAL-SIXTH-PACKET-shard6.zip\":[\"sixth_packet16\",\"sixth_packet03\"],\"ACTUAL-SIXTH-PACKET-shard8.zip\":[\"sixth_packet11\",\"sixth_packet06\"],\"ACTUAL-SIXTH-PACKET-shard2.zip\":[\"sixth_packet13\",\"sixth_packet05\"],\"ACTUAL-SIXTH-PACKET-shard9.zip\":[\"sixth_packet18\",\"sixth_packet15\"],\"ACTUAL-SIXTH-PACKET-shard4.zip\":[\"sixth_packet17\",\"sixth_packet12\"],\"ACTUAL-SIXTH-ORIGIN-REP8.zip\":[\"sixth_origin_rep06\"]}")
assert set(rowmap)==set(k for keys in zipkeys.values() for k in keys)
for fn,keys in zipkeys.items():
 with zipfile.ZipFile(p/fn) as zz:
  assert zz.testzip() is None
  for k in keys:
   row=rowmap[k];base="u13-lean-run/receipts/"+k+"/"
   for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]==m["pins"][row["file"]]["sha"]
left6=json.loads((p/"SIXTH-LEFT-TRANSITION-COMPLETE.json").read_bytes())
assert left6["actual"]==43 and left6["roots"]==20 and left6["terminals"]==23 and left6["noMissing"] and left6["noDuplicates"] and len(left6["edges"])==42
assert left6["checker"]==m["checker"] and left6["inputCut"]==5379 and left6["outputCut"]==5897
assert {q["sourceSHA"] for q in left6["rows"] if q["file"].startswith("reductions/")}==set(actualroots.values())
assert {q["sourceSHA"] for q in left6["rows"] if q["key"] not in [k for ks in {"ACTUAL-SIXTH-MAP-shard2.zip":["sixth_map2"],"ACTUAL-SIXTH-MAP-shard1.zip":["sixth_map1"],"ACTUAL-SIXTH-MAP-shard4.zip":["sixth_map4"],"ACTUAL-SIXTH-MAP-shard3.zip":["sixth_map3"]}.values() for k in ks] and q["file"].startswith("proofs/")}=={q["sourceSHA"] for q in packet["rows"]}
maprows={q["key"]:q for q in left6["rows"] if q["key"].startswith("sixth_map")}
zmap=json.loads("{\"ACTUAL-SIXTH-MAP-shard2.zip\":[\"sixth_map2\"],\"ACTUAL-SIXTH-MAP-shard1.zip\":[\"sixth_map1\"],\"ACTUAL-SIXTH-MAP-shard4.zip\":[\"sixth_map4\"],\"ACTUAL-SIXTH-MAP-shard3.zip\":[\"sixth_map3\"]}")
assert set(maprows)==set(k for keys in zmap.values() for k in keys)
for fn,keys in zmap.items():
 with zipfile.ZipFile(p/fn) as zz:
  assert zz.testzip() is None
  for k in keys:
   row=maprows[k];base="u13-lean-run/receipts/"+k+"/"
   for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]==m["pins"][row["file"]]["sha"]
audit=json.loads((p/"SIXTH-RIGHT-FOUR-LANE-AUDIT.json").read_bytes())
assert audit["originalStatementExact"] and audit["priorDecoderReproduced"] and audit["cuts"]==[5897,6534,7231,7953,8867] and audit["allAdds"]==2970 and audit["allHints"]==79855
assert all(q["exactAllHintMasks"] and q["maxPacketHints"]<=900 and q["packetCount"]==23 for q in audit["lanes"])
ar=json.loads((p/"ACTUAL-SIXTH-RIGHT-LANE-ROOT.json").read_bytes())
assert ar["actual"]==1 and not ar["missing"] and ar["checker"]==m["checker"]
row=ar["rows"][0]
with zipfile.ZipFile(p/"ACTUAL-SIXTH-RIGHT-LANE-ROOT.zip") as zz:
 assert zz.testzip() is None
 base="u13-lean-run/receipts/"+row["key"]+"/"
 for name,h in row["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
 v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
 assert row["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==row["sourceSHA"]==audit["sourceSHA"]==m["pins"][row["file"]]["sha"]
ca=json.loads((p/"ALL100-COHORT-GATES-COMPLETE.json").read_bytes())
assert ca["actual"]==100 and ca["roots"]==96 and ca["representatives"]==4 and ca["noMissing"] and ca["noDuplicates"] and ca["checker"]==m["checker"]
allrows={}
for i in range(1,5):
 groupname=f"shard{i}"; fn=f"ACTUAL-LANE-{groupname}.zip"
 aa=json.loads((p/f"ACTUAL-LANE-{groupname}.json").read_bytes())
 assert aa["actual"]==25 and not aa["missing"] and aa["checker"]==m["checker"]
 with zipfile.ZipFile(p/fn) as zz:
  assert zz.testzip() is None
  assert hashlib.sha256((p/fn).read_bytes()).hexdigest()==aa["artifacts"][0]["zipSHA"]
  assert zz.read("u13-lean-run/keys.txt").decode().split()==[q["key"] for q in aa["rows"]]
  for q in aa["rows"]:
   base="u13-lean-run/receipts/"+q["key"]+"/"
   for name,h in q["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert q["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==q["sourceSHA"]==m["pins"][q["file"]]["sha"]
   assert q["file"] not in allrows
   allrows[q["file"]]=q
assert len(allrows)==100 and set(q["sourceSHA"] for q in ca["rows"])==set(q["sourceSHA"] for q in allrows.values())
pk=json.loads((p/"LANE2-ALL23-PACKETS-COMPLETE.json").read_bytes())
assert pk["actual"]==23 and pk["roots"]==24 and pk["noDuplicates"] and pk["checker"]==m["checker"]
zipkeys=json.loads("{\"ACTUAL-LANE2-PACKET-shard8.zip\":[\"lane2_packet12\",\"lane2_packet20\",\"lane2_packet17\",\"lane2_packet23\"],\"ACTUAL-LANE2-PACKET-shard7.zip\":[\"lane2_packet07\",\"lane2_packet03\",\"lane2_packet13\",\"lane2_packet16\"],\"ACTUAL-LANE2-PACKET-shard10.zip\":[\"lane2_packet15\",\"lane2_packet19\",\"lane2_packet18\",\"lane2_packet14\"],\"ACTUAL-LANE2-PACKET-shard11.zip\":[\"lane2_packet08\",\"lane2_packet11\",\"lane2_packet21\"],\"ACTUAL-LANE2-PACKET-shard9.zip\":[\"lane2_packet04\",\"lane2_packet06\",\"lane2_packet10\"],\"ACTUAL-LANE2-PACKET-shard12.zip\":[\"lane2_packet05\",\"lane2_packet02\",\"lane2_packet09\",\"lane2_packet22\"]}")
rowmap={q["key"]:q for q in pk["rows"]}
assert len(rowmap)==23 and set(rowmap)==set(k for v in zipkeys.values() for k in v)|{"lane2_rep25"}
rep=rowmap["lane2_rep25"]
assert rep["file"] in allrows and rep["sourceSHA"]==allrows[rep["file"]]["sourceSHA"]
for fn,keys in zipkeys.items():
 with zipfile.ZipFile(p/fn) as zz:
  assert zz.testzip() is None
  assert zz.read("u13-lean-run/keys.txt").decode().split()==keys
  for k in keys:
   q=rowmap[k];base="u13-lean-run/receipts/"+k+"/"
   for name,h in q["raw"].items(): assert hashlib.sha256(zz.read(base+name)).hexdigest()==h
   v=json.loads(zz.read(base+"verdict.json"));li=json.loads(zz.read(base+"tests/lineage.json"))
   assert q["guard"] and v["ok"] and v["verdict"]=="accepted" and "OMA guard: ok" in v["log"] and li["rev"]==m["checker"] and li["sha256"]==q["sourceSHA"]==m["pins"][q["file"]]["sha"]
am=json.loads((p/"LANE2-MAP-AUDIT.json").read_bytes())
assert am["actualPacketsSeal"]==m["actualLane2All23Ref"] and am["mapRows"]==4131 and am["ranges"]==[[0,960],[960,1920],[1920,2880],[2880,4131]]
assert ks==[f"lane2_map{i}" for i in range(1,5)] and len(m["groups"])==4 and all(len(x)==1 for x in m["groups"].values())
for k in ks:
 y=c[k]
 assert y["subgoals"]==0 and not y["requires"] and y["sha256"]==am["files"][y["file"]]["sha256"]==hashlib.sha256((p/y["file"]).read_bytes()).hexdigest()
 assert len(y["inputs"])==17 and all((p/x).is_file() and y["target"].startswith(pathlib.Path(x).stem+".H") for x in y["inputs"])
 assert allrows[y["inputs"][-1]]["sourceSHA"]==am["actualRoot"]==m["pins"][y["inputs"][-1]]["sha"]
 assert not any(y["sha256"]==q["sourceSHA"] for q in pk["rows"]+list(allrows.values()))
g=m["groups"][group]
o.write_text("\n".join(g)+"\n")
print("EXACT_SIXTH_RIGHT_LANE2_FINAL4_MAPS",group,*g)
PY
if [[ "${PLAN_ONLY:-0}" = 1 ]];then exit 0;fi
lean --version |grep -F '4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
# Transport-only: prefetch exactly pinned FC + every manifest dependency by shallow revision,
# bounded retry before official probe. Existing original checker and cache client unchanged.
fc="$run/FC"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
mkdir -p "$fc"
git init -q "$fc"
git -C "$fc" remote add origin https://github.com/google-deepmind/formal-conjectures.git
fetch_exact() {
  local folder="$1" rev="$2"
  for delay in 0 15 45; do
    sleep "$delay"
    if timeout 480 git -C "$folder" -c protocol.version=2 -c http.lowSpeedLimit=1024 -c http.lowSpeedTime=90 fetch --no-tags --depth=1 origin "$rev"; then
      git -C "$folder" checkout -q --detach "$rev"
      test "$(git -C "$folder" rev-parse HEAD)" = "$rev"
      test -z "$(git -C "$folder" status --porcelain --untracked-files=no)"
      return 0
    fi
  done
  echo "TRANSPORT_PREFETCH_FAILED $folder $rev";return 1
}
fetch_exact "$fc" "$pin"
(cd "$fc"; echo 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  lake-manifest.json' | sha256sum -c -)
python3 - "$fc" >"$run/pinned-deps.tsv" <<'PYDEP'
import json,sys,pathlib,re
p=pathlib.Path(sys.argv[1]);m=json.loads((p/'lake-manifest.json').read_bytes())
assert m['packagesDir']=='.lake/packages'
for d in m['packages']:
 assert d['type']=='git' and re.fullmatch(r'[A-Za-z0-9_-]+',d['name']) and re.fullmatch(r'[0-9a-f]{40}',d['rev'])
 assert re.fullmatch(r'https://github[.]com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+',d['url'])
 print(d['name'],d['url'],d['rev'],sep='\t')
PYDEP
while IFS=$'\t' read -r name url rev; do
  dst="$fc/.lake/packages/$name"
  mkdir -p "$dst"
  git init -q "$dst"
  git -C "$dst" remote add origin "$url"
  fetch_exact "$dst" "$rev"
done < "$run/pinned-deps.tsv"
(cd "$fc"; python3 -B "$pkg/pins.py")
echo "EXACT_PINNED_DEPENDENCIES_READY"
bash "$pkg/check-leaves.sh" probe "$run" 2>&1|tee "$run/01-probe.log"
bash "$pkg/check-leaves.sh" warm "$run" 2>&1|tee "$run/02-warm.log"
clean_generated() {
  local fc="$run/FC" save statuses
  statuses="$(git -C "$fc" status --porcelain)"
  [[ -z "$statuses" ]] && return 0
  if printf '%s\n' "$statuses" |grep -vE '^( M lakefile\.toml|\?\? OMA(Reductions|Statements)/)$'|grep -q .;then printf 'Unexpected FC changes:\n%s\n' "$statuses";return 1;fi
  save="$(mktemp -d "$run/generated.XXXXXXXX")"
  git -C "$fc" diff -- lakefile.toml > "$save/lakefile.diff"
  if [[ -n "$(git -C "$fc" diff -- lakefile.toml)" ]];then cp -a "$fc/lakefile.toml" "$save/lakefile.toml";git -C "$fc" restore --source=HEAD -- lakefile.toml;fi
  for d in OMAReductions OMAStatements;do [[ ! -d "$fc/$d" ]]||mv "$fc/$d" "$save/$d";done
  test -z "$(git -C "$fc" status --porcelain)"
}
cat > "$run/one.sh" <<'ONE_SH'
#!/usr/bin/env bash
set -euo pipefail
key="$1";pkg="$2";run="$3";oma="$4";dest="$run/receipts/$key"
mkdir "$dest"
cp -a "$oma" "$dest/oma"
cd "$dest/oma"
python3 -B "$pkg/validate.py" "$PWD" "$dest/tests" "$key" >"$dest/lint.log" 2>&1
candidate=$(cat "$dest/tests/candidate");id=$(cat "$dest/tests/identifier")
cmp "$candidate" "$pkg/$candidate"
test ! -e .oma/verdict.json
rc=0
/usr/bin/time -v -o "$dest/metrics.txt" bash tools/oma.sh check "$id" >"$dest/check.log" 2>&1 || rc=$?
echo "Client exit $rc" >> "$dest/check.log"
if [[ -f .oma/verdict.json ]];then mv .oma/verdict.json "$dest/verdict.json";fi
cmp "$candidate" "$pkg/$candidate"
test "$rc" = 0
python3 -I - "$dest/verdict.json" "$dest/tests/lint.json" <<'PY'
import sys,json,re
v,t=[json.load(open(f)) for f in sys.argv[1:]]
if v.get('verdict')!='accepted' or not v['ok'] or any(v.get(k)!=t.get(k) for k in ['file','theorem','imports','target','hypotheses','prerequisite','type','polarity']):raise SystemExit(1)
m=re.search(re.escape("'"+v['theorem']+"' depends on axioms:")+r'\s*\[([^\]]*)\]',v['log'])
if not m or 'OMA guard: ok' not in v['log'] or set(re.split(r',\s*',m[1].strip()))-{'propext','Classical.choice','Quot.sound'}:raise SystemExit('Unexpected audit')
PY
cd "$dest"
sha256sum check.log lint.log metrics.txt verdict.json tests/{identifier,ancestors.json,lint.json,lineage.json} > checked.sha256
sha256sum --quiet -c checked.sha256
echo "Q7_ACCEPTED $key"
ONE_SH
bash -n "$run/one.sh"
while IFS= read -r key;do
  clean_generated || exit 3
  python3 - "$pkg" "$run" "$key" <<'PY'
import json,pathlib,sys,subprocess
p,r=map(pathlib.Path,sys.argv[1:3]);k=sys.argv[3];c=json.loads((p/"cases.json").read_bytes())
for req in c[k]["requires"]:
 d=r/"receipts"/req
 assert json.loads((d/"verdict.json").read_bytes())["verdict"]=="accepted"
 subprocess.run(["sha256sum","--quiet","-c","checked.sha256"],cwd=d,check=True)
PY
  echo "Q7_BEGIN $key $(date -u)"
  rc=0
  sudo -n --preserve-env=ELAN_TOOLCHAIN,LEAN_NUM_THREADS,MALLOC_ARENA_MAX,GIT_TERMINAL_PROMPT,OMA_FC,OMA_LINT_BASE systemd-run --quiet --scope -p MemoryMax=12G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- env HOME="$HOME" PATH="$PATH" bash "$run/one.sh" "$key" "$pkg" "$run" "$oma" || rc=$?
  echo "Q7_END $key $rc"
  if ((rc!=0));then
    for l in lint.log check.log;do [[ ! -f "$run/receipts/$key/$l" ]]||tail -c 3000 "$run/receipts/$key/$l";done
    echo "FAIL_STOP $key further scopes withheld";exit "$rc"
  fi
  (cd "$run/receipts/$key";sha256sum --quiet -c checked.sha256)
done < "$run/keys.txt"
echo "U13_NEXT_PACKET_GROUP_ACTUAL_ACCEPTED"
