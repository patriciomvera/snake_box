#!/usr/bin/env python3
"""Build the ZH5.R1.H2 aggregate (c5_h2_h1.aggregate.v1) from published receipts.

No Lean, checker, SAT or search is run. A node is credited only when a receipt
records exactly the SHA-256 of the current source, the pinned checker 26b4f6bc,
verdict accepted, guard/lint OK, axioms within {propext, Classical.choice,
Quot.sound} (no sorryAx), and every ancestor in its ordered ancestry is itself
credited (or a pinned base ancestor).

Usage:
  python3 checkpoints/juanito-c5-c7/c5_h2_h1/scripts/build_zh5_r1_h2_aggregate.py \
      --out OUT.json [--preliminary] [--kai-git DIR]

Kai's evidence is read from immutable commits. By default the commits are
fetched (depth 1, blobless) from the repo's origin into a temporary bare repo.
"""
import argparse, collections, datetime, hashlib, io, json, os, re, subprocess, sys, tempfile, zipfile
from pathlib import Path

PIN = "26b4f6bc54ca49aa93a9f51111849daac01d9519"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CP = "checkpoints/juanito-c5-c7"
C5 = CP + "/c5_h2_h1"
PKG = CP + "/packages/zh5_R1_H2"
LEDGER = "checkpoints/q7-derived/acceptance-ledger"
ROOT44 = ("b3071a1e8fc87d1c6085885eb428d8968131c115", LEDGER + "/c5-reserved137-root44-52557697065/ACTUAL-ROOT44.json")
ALL93 = ("16f861b13e82488a2246df9007c0834a90c159eb", LEDGER + "/c5-reserved137-leaf-52561526155/ALL93-TERMINALS-ACTUAL.json")
WHOLE26 = ("52979f95e046e6e244df8be335ea447a9fe08f21", LEDGER + "/c5-reserved3-composition/WHOLE26-COMPLETE.json")
FOREST137 = ("c1f4ea6659fe54c2ffd9f6227657456010682924", LEDGER + "/c5-reserved137-composition/ALL137-STRICT-FOREST.json")
# Queue positions whose accepted sources must appear in Kai's ancestry where applicable.
GATES = {697: "8f161207054886566cbc900f778fae47cb732854f154f694219c42532312c542",
         837: "5345b63082ef884eaeceff721f75c9cd365cea415243b275ca864f54aab49e13"}


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git_blob(b):
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()


def jload(p):
    with open(p, "rb") as f:
        return json.load(f)


def git(repo, *a):
    return subprocess.run(["git", "-C", str(repo), *a], check=True, stdout=subprocess.PIPE).stdout


def ancestors(target, kind):
    """Ordered C5 ancestry (root first), same rule as check_c5_node.ancestor_c5_reds."""
    base = "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1"
    parts = target.split(".")
    end = len(parts) if kind == "reduction" else len(parts) + 1
    return [".".join(parts[:i]) for i in range(len(base.split(".")) + 1, end) if parts[i - 1] == "R1"]


def log_axioms(log):
    i = log.rfind("depends on axioms:")
    if i < 0:
        return [] if "does not depend on any axioms" in log else None
    lb = log.find("[", i); rb = log.find("]", lb + 1)
    if lb < 0 or rb < 0:
        return None
    return [x.strip() for x in log[lb + 1:rb].split(",") if x.strip()]


def check_verdict(v, lint, target, kind, parent, claimed_ax):
    e = []
    if v.get("verdict") != "accepted": e.append("verdict=%s" % v.get("verdict"))
    if v.get("ok") is not True or v.get("errors"): e.append("verdict ok/errors")
    if v.get("problem") != target: e.append("verdict problem mismatch")
    if v.get("type") != ("reduction" if kind == "reduction" else "step"): e.append("verdict type mismatch")
    if v.get("needsReduction") != parent: e.append("needsReduction mismatch")
    if lint is not None:
        if lint.get("ok") is not True or lint.get("errors"): e.append("lint not ok")
        if lint.get("problem") != target: e.append("lint problem mismatch")
    log = v.get("log") or ""
    if "OMA guard: ok" not in log: e.append("guard not ok")
    ax = log_axioms(log)
    if ax is None: e.append("no axiom audit")
    else:
        if not set(ax) <= ALLOWED or "sorryAx" in log: e.append("disallowed axioms %s" % ax)
        if claimed_ax is None or sorted(ax) != sorted(claimed_ax): e.append("axiom record mismatch")
    return e, ax


class Kai:
    def __init__(self, repo, kai_git):
        self.tmp = None
        if kai_git:
            self.repo = kai_git
        else:
            url = git(repo, "remote", "get-url", "origin").decode().strip()
            self.tmp = tempfile.TemporaryDirectory(prefix="kai_evidence_")
            self.repo = self.tmp.name
            git(self.repo, "init", "-q", "--bare")
            git(self.repo, "remote", "add", "origin", url)
        self.fetched = set()

    def read(self, commit, path):
        if commit not in self.fetched:
            r = subprocess.run(["git", "-C", str(self.repo), "cat-file", "-e", commit + "^{commit}"],
                               stderr=subprocess.DEVNULL)
            if r.returncode:
                git(self.repo, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", commit)
            self.fetched.add(commit)
        return git(self.repo, "cat-file", "blob", "%s:%s" % (commit, path))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=str(Path(__file__).resolve().parents[4]))
    ap.add_argument("--out", required=True)
    ap.add_argument("--preliminary", action="store_true")
    ap.add_argument("--kai-git")
    a = ap.parse_args()
    repo = Path(a.repo)
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    pkg = jload(repo / PKG / "package.json")
    nodes = pkg["nodes"]
    excl = pkg["already_accepted_excluded"]
    assert len(nodes) == 939 and pkg["checker_pin"] == PIN
    reserved = set((repo / C5 / "reservations/zh5_h2_kai/kai_reserved_zh5_h2.txt").read_text().split())
    assert len(reserved) == 137 and reserved <= {n["tag"] for n in nodes}
    findings = []

    # Pinned bases.
    bases = []
    for b in sorted(jload(repo / C5 / "base_ancestors/BASE_ANCESTORS.json")["base_ancestors"], key=lambda x: x["order"]):
        got = sha_file(repo / C5 / "base_ancestors" / b["file"])
        if got != b["sha256"]:
            sys.exit("base ancestor mismatch: " + b["file"])
        bases.append((b["target"], got))

    # Our receipts, indexed by target.
    ours = collections.defaultdict(list)
    rdir = repo / C5 / "receipts"
    for t in sorted(os.listdir(rdir)):
        mp = rdir / t / "metrics.json"
        if mp.exists():
            m = jload(mp)
            ours[m.get("target")].append((t, m))

    # Commit that last touched each receipt's metrics.json.
    added, cur = {}, None
    for line in git(repo, "log", "--format=@%H", "--name-only", "--", C5 + "/receipts/*/metrics.json").decode().splitlines():
        if line.startswith("@"): cur = line[1:]
        elif line.endswith("/metrics.json"): added.setdefault(line.split("/")[-2], cur)

    def our_receipt(target, kind, src_sha, parent):
        stale, bad = [], []
        for t, m in ours.get(target, []):
            ref = "%s:%s/receipts/%s/" % (added.get(t, head), C5, t)
            if m.get("sha256") != src_sha:
                stale.append({"tag": t, "receipt_source_sha256": m.get("sha256"), "verdict": m.get("verdict"),
                              "receipt_ref": ref, "note": "receipt source sha differs from current source; not credited"})
                continue
            d = rdir / t
            e = []
            if m.get("checker_pin") != PIN: e.append("checker pin")
            if m.get("verdict") != "accepted": e.append("metrics verdict=%s" % m.get("verdict"))
            if m.get("kind") != kind: e.append("kind")
            if m.get("lint_rc") != 0 or m.get("check_rc") != 0: e.append("nonzero rc")
            if m.get("axioms_ok") is not True: e.append("axioms_ok")
            v = jload(d / "verdict.json") if (d / "verdict.json").exists() else {}
            lint = jload(d / "lint.json") if (d / "lint.json").exists() else None
            ve, ax = check_verdict(v, lint, target, kind, parent, m.get("axioms"))
            e += ve
            if e:
                bad.append({"tag": t, "receipt_ref": ref, "errors": e}); continue
            return {"by": "juanito", "receipt_tag": t, "receipt_ref": ref, "receipt_source_sha256": src_sha,
                    "verdict_sha256": sha_file(d / "verdict.json"), "metrics_sha256": sha_file(d / "metrics.json"),
                    "axioms": ax}, stale, bad
        return None, stale, bad

    # Source table for ancestry.
    src = dict(bases)
    credited = {t for t, _ in bases}
    deps_out = []
    for d in pkg["dependencies_outside_package"]:
        t = d["target"]
        s1 = sha_file(repo / d["published_path"]); s2 = sha_file(repo / PKG / d["path"])
        if not (s1 == s2 == d["sha256"]): findings.append("dependency source mismatch " + t)
        anc = ancestors(t, "reduction")
        parent = anc[-1] if anc else bases[-1][0]
        r, st, bd = our_receipt(t, "reduction", s1, parent)
        ok = bool(r) and s1 == s2 == d["sha256"] and all(x in credited for x in anc)
        src[t] = s1
        if ok: credited.add(t)
        deps_out.append({"target": t, "current_source_sha256": s1, "current_source_path": d["published_path"],
                         "status": "accepted_exact_source" if ok else "NOT_ACCEPTED_FOR_CURRENT_SOURCE", **(r or {})})

    def source_of(n):
        p = PKG + "/" + n["source_path"]
        if (repo / p).exists(): return p
        return C5 + "/indexed_bank/zh5/" + n["source_path"]

    allnodes = excl + nodes
    by_t = {n["target"]: n for n in allnodes}
    for n in allnodes:
        p = source_of(n)
        s = sha_file(repo / p)
        if s != n["sha256"]: findings.append("package sha mismatch " + n["label"])
        n["_path"], n["_sha"] = p, s
        src[n["target"]] = s
        if n["kind"] == "reduction":
            alt = repo / C5 / "indexed_bank/zh5/reductions" / (n["target"] + ".lean")
            if alt.exists() and sha_file(alt) != s: findings.append("indexed_bank differs " + n["label"])
        if ancestors(n["target"], n["kind"]) != n["checker_ancestors_required"]:
            findings.append("package ancestry differs from checker rule " + n["label"])
    for q, h in GATES.items():
        if nodes[q - 1]["_sha"] != h: findings.append("gate %d source changed" % q)

    # Tree completeness.
    children = set()
    for n in allnodes:
        if n["kind"] == "reduction":
            if len(n.get("children", [])) != n.get("n_premises"): findings.append("child count " + n["label"])
            for c in n.get("children", []):
                children.add(c)
                if c not in by_t: findings.append("missing child " + c)
                elif by_t[c]["parent_reduction"] != n["target"]: findings.append("parent link " + c)
    if len(by_t) != pkg["subtree_node_count_total"] or children != set(by_t) - {pkg["scope_root_target"]}:
        findings.append("subtree is not a single complete tree")

    # Kai evidence.
    kai = Kai(repo, a.kai_git)
    kai_rows, kai_files = {}, []

    def kread(c, p):
        b = kai.read(c, p)
        kai_files.append({"ref": "%s:%s" % (c, p), "sha256": sha(b), "git_blob": git_blob(b), "bytes": len(b)})
        return b

    def ledger(c, p, seal):
        lb = kread(c, p); L = json.loads(lb)
        zb = kread(c, L["rawZipPath"])
        zok = sha(zb) == L["zipSHA"]
        if not zok: findings.append("zip sha mismatch " + L["rawZipPath"])
        if L.get("checker", PIN) != PIN: findings.append("ledger checker " + p); zok = False
        if L.get("status") != "ACTUAL_ACCEPTED_ONLY" or len(L["rows"]) != L["actual"] or L["actual"] != L["expected"]:
            findings.append("ledger status/count " + p); zok = False
        z = zipfile.ZipFile(io.BytesIO(zb))
        pre = {x.split("/")[-2]: x[:-len("verdict.json")] for x in z.namelist() if x.endswith("/verdict.json")}
        for r in L["rows"]:
            if r["key"] in kai_rows: findings.append("duplicate Kai key " + r["key"])
            raw = {}
            errs = [] if zok else ["ledger/zip invalid"]
            d = pre.get(r["key"])
            if d is None: errs.append("raw receipt absent from zip")
            else:
                for f, h in r["raw"].items():
                    try: raw[f] = z.read(d + f)
                    except KeyError: errs.append("raw missing " + f); continue
                    if sha(raw[f]) != h: errs.append("raw sha mismatch " + f)
            kai_rows[r["key"]] = (r, raw, errs, "%s:%s#%s" % (c, p, r["key"]), git_blob(lb),
                                  "%s:%s!%s" % (c, L["rawZipPath"], d), seal)

    r44 = json.loads(kread(*ROOT44))
    for g in r44["groups"]:
        ledger(g.get("ref", ROOT44[0]), g["path"], "%s:%s" % ROOT44)
        if g.get("zipSHA") and kai_files[-1]["sha256"] != g["zipSHA"]: findings.append("root44 zip " + g["group"])
    a93 = json.loads(kread(*ALL93))
    for g in a93["groups"]:
        ledger(g.get("ref", ALL93[0]), g["path"], "%s:%s" % ALL93)
    w26 = json.loads(kread(*WHOLE26))
    w26_rows = {r["key"]: r for r in w26.get("rows", []) if isinstance(r, dict) and "key" in r}
    for k, r in w26_rows.items():
        if k not in kai_rows or kai_rows[k][0]["sourceSHA"] != r.get("sourceSHA", kai_rows[k][0]["sourceSHA"]):
            findings.append("WHOLE26 row mismatch " + k)
    fo = json.loads(kread(*FOREST137))
    if fo.get("root44") != ROOT44[0] or fo.get("terminal93") != ALL93[0] or fo.get("nodes") != 137 or fo.get("missingWithinGroups") != 0:
        findings.append("ALL137 forest header mismatch")
    for g in fo.get("roots", []):
        rt = g["target"] + ".R1"
        pt = g["parent"]["file"].split("/")[-1][:-5]
        members = [n for n in nodes if n["tag"] in reserved and (n["target"] == rt or n["target"].startswith(rt + "."))]
        if src.get(rt) != g["sourceSHA"] or src.get(pt) != g["parent"]["sha256"] or len(members) != g["count"]:
            findings.append("ALL137 forest group mismatch " + g["group"])
    if set(kai_rows) != reserved:
        findings.append("Kai keys != reservation: extra %d missing %d" % (len(set(kai_rows) - reserved), len(reserved - set(kai_rows))))

    def kai_receipt(n, anc):
        k = n["tag"]
        if k not in kai_rows: return None, [], [{"tag": k, "errors": ["no Kai receipt"]}]
        r, raw, errs, ref, blob, rawref, seal = kai_rows[k]
        if r["sourceSHA"] != n["_sha"]:
            return None, [{"tag": k, "receipt_source_sha256": r["sourceSHA"], "receipt_ref": ref,
                           "note": "receipt source sha differs from current source; not credited"}], []
        e = list(errs)
        t, kind = n["target"], n["kind"]
        if r["file"] != n["source_path"]: e.append("file mismatch")
        if r["target"] != (t[:-3] if kind == "reduction" else t): e.append("ledger target mismatch")
        if r.get("guard") is not True: e.append("ledger guard")
        if sorted(r.get("expectedChildren") or []) != sorted(n.get("children") or []): e.append("children mismatch")
        need = ["verdict.json", "check.log", "checked.sha256", "lint.log", "metrics.txt", "tests/ancestors.json",
                "tests/candidate", "tests/lineage.json", "tests/identifier", "tests/lint.json"]
        if any(f not in raw for f in need):
            return None, [], [{"tag": k, "receipt_ref": ref, "errors": e + ["incomplete raw receipt"]}]
        if sha(raw["verdict.json"]) != r["verdictSHA"]: e.append("verdictSHA")
        for line in raw["checked.sha256"].decode().splitlines():
            h, f = line.split(None, 1)
            if f.strip() not in raw or sha(raw[f.strip()]) != h: e.append("checked.sha256 " + f)
        v = json.loads(raw["verdict.json"]); lint = json.loads(raw["tests/lint.json"])
        ve, ax = check_verdict(v, lint, t, kind, anc[-1], r.get("axes"))
        e += ve
        lin = json.loads(raw["tests/lineage.json"])
        if lin.get("rev") != PIN: e.append("lineage checker pin")
        if lin.get("sha256") != n["_sha"]: e.append("lineage source sha")
        if (lin.get("queried") or [None])[0] != n["source_path"]: e.append("lineage file")
        if raw["tests/identifier"].decode().strip() != t: e.append("identifier")
        if raw["tests/candidate"].decode().strip() != n["source_path"]: e.append("candidate")
        cl = raw["check.log"].decode()
        if "ACCEPTED:" not in cl or "Client exit 0" not in cl: e.append("check.log")
        if "Exit status: 0" not in raw["metrics.txt"].decode(): e.append("metrics exit")
        ll = raw["lint.log"].decode()
        if ("Official repository base " + PIN) not in ll: e.append("lint.log checker pin")
        if ("Official lint and staged ancestry passed " + n["source_path"]) not in ll: e.append("lint.log pass")
        expect = [(x + ".lean", src.get(x)) for x in [b for b, _ in bases] + anc]
        got = [(o["file"].split("/")[-1], o["sha256"]) for o in r["orderedAncestors"]]
        if got != expect: e.append("ordered ancestry mismatch")
        staged = re.findall(r"Proposed ancestor (\S+) ([0-9a-f]{64})", ll)
        if not staged or staged != expect[len(expect) - len(staged):] or len(staged) < len(anc):
            e.append("staged ancestry mismatch")
        aj = json.loads(raw["tests/ancestors.json"])
        want = ["OMAReductions/R_" + x.replace(".", "_") + ".lean" for x in reversed([b for b, _ in bases] + anc)]
        if aj.get("ok") is not True or aj.get("errors") or aj.get("checked", [])[:len(want)] != want:
            e.append("ancestors.json mismatch")
        for q, h in GATES.items():
            g = nodes[q - 1]["target"]
            if t.startswith(g + ".") and (g + ".lean", h) not in got: e.append("gate %d absent" % q)
        if e: return None, [], [{"tag": k, "receipt_ref": ref, "errors": e}]
        return {"by": "kai", "receipt_tag": k, "receipt_ref": ref, "receipt_blob": blob, "raw_receipt_ref": rawref,
                "verdict_sha256": r["verdictSHA"], "raw_receipt_sha256": r["raw"], "receipt_source_sha256": n["_sha"],
                "axioms": ax, "seal_ref": seal, "ordered_ancestry_verified": len(got)}, [], []

    def evaluate(n, q=None):
        t, kind = n["target"], n["kind"]
        anc = ancestors(t, kind)
        rec = {"label": n["label"], "target": t, "kind": kind, "tag": n["tag"]}
        if q: rec["queue"] = q
        rec.update(current_source_sha256=n["_sha"], current_source_path=n["_path"])
        r, st, bd = our_receipt(t, kind, n["_sha"], anc[-1])
        if n["tag"] in reserved:
            kr, ks, kb = kai_receipt(n, anc)
            if r: findings.append("reserved node also has our receipt " + n["label"])
            r = r or kr; st += ks; bd += kb
        missing_anc = [x for x in anc if x not in credited]
        if r and not missing_anc:
            credited.add(t)
            rec.update(status="accepted_exact_source", **r)
            rec["ordered_ancestry"] = [src[x][:16] for x in anc]
        else:
            rec.update(status="NOT_ACCEPTED_FOR_CURRENT_SOURCE", by=None)
            if r and missing_anc: rec["uncredited_ancestors"] = missing_anc
            if not r and not st and not bd: rec["reason"] = "no published receipt"
        if st: rec["stale_receipts"] = st
        if bd: rec["rejected_receipts"] = bd
        if bd: findings.append("rejected receipt for " + n["label"])
        return rec

    ex_out = [evaluate(n) for n in excl]
    out = [evaluate(n, i) for i, n in enumerate(nodes, 1)]
    counts = collections.Counter("%s|%s" % (r["status"], r["by"]) for r in out)
    miss = [r for r in out if r["status"] != "accepted_exact_source"]
    ex_ok = all(r["status"] == "accepted_exact_source" for r in ex_out + deps_out)
    complete = not miss and ex_ok and not findings
    closed = complete and not a.preliminary
    nj, nk = counts.get("accepted_exact_source|juanito", 0), counts.get("accepted_exact_source|kai", 0)
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=-3))).strftime("%Y-%m-%d %H:%M:%S CLT (UTC-3)")
    stmt = "%d/939 package nodes credited (%d ours + %d Kai); %d/2 pre-accepted subtree nodes credited." % (
        939 - len(miss), nj, nk, sum(r["status"] == "accepted_exact_source" for r in ex_out))
    stmt = ("PRELIMINARY, not a seal: " if a.preliminary else ("ZH5.R1.H2 closed by reference: " if closed else "NOT closed: ")) + stmt
    doc = {
        "schema": "c5_h2_h1.aggregate.v1",
        "group": "ZH5.R1.H2",
        "status": "PRELIMINARY" if a.preliminary else ("FINAL" if closed else "INCOMPLETE"),
        "generated_at_clt": now,
        "root_reduction": pkg["scope_root_target"],
        "snapshot_branch_head": head,
        "checker_pin": PIN,
        "lean_toolchain": pkg["lean_toolchain"],
        "package": {"path": PKG + "/package.json", "sha256": sha_file(repo / PKG / "package.json")},
        "node_count": len(out),
        "expected_node_count": 939,
        "credited_count": 939 - len(miss),
        "counts": dict(counts),
        "closed_by_reference": closed,
        "not_accepted_for_current_source": [r["label"] for r in miss],
        "missing_queue_positions": [r["queue"] for r in miss],
        "findings": findings,
        "method": ("No Lean and no checker run. Each node is credited only if an accepted receipt (ours or Kai) records exactly "
                   "the SHA-256 of the current source, checker pin 26b4f6bc, verdict accepted, guard and lint OK, axioms within "
                   "{propext, Classical.choice, Quot.sound}, no sorryAx, and every ancestor is credited or a pinned base. "
                   "Kai receipts are re-hashed from the provider zips (zip sha, each raw file, checked.sha256); source sha and "
                   "checker pin come from raw tests/lineage.json; ordered ancestry is compared hash by hash with the ledger, "
                   "the raw lint.log staged ancestors and raw tests/ancestors.json. Our receipts record only the direct parent "
                   "(needsReduction); their ancestry is the checker-rule chain of credited package sources, whose sha256 is "
                   "recomputed here. ordered_ancestry lists the first 16 hex of each C5 ancestor's sha256, root first."),
        "base_ancestors": [{"target": t, "sha256": h} for t, h in bases],
        "dependencies_outside_package": deps_out,
        "pre_accepted_subtree_nodes": ex_out,
        "subtree_node_count_total": pkg["subtree_node_count_total"],
        "kai_evidence_files": kai_files,
        "nodes": out,
        "closure_statement": stmt,
    }
    with open(a.out, "w") as f:
        json.dump(doc, f, indent=1, ensure_ascii=False); f.write("\n")
    print(stmt)
    print("missing queue positions:", doc["missing_queue_positions"])
    print("findings:", findings)
    if not a.preliminary and not closed: sys.exit(1)


if __name__ == "__main__":
    main()
