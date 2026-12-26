import os, json, hashlib
from collections import defaultdict

WORK = "/workspace/snake-in-the-box-q7/c5_h2_h1_work"
DELIV = os.path.join(WORK, "delivery/c5_h2_h1")
MDIR = os.path.join(WORK, "manifests")

def build_tree_batches(tree_name, root_prefix, manifest_file, target_batch_size=300):
    entries = []
    with open(os.path.join(MDIR, manifest_file)) as fp:
        for line in fp:
            line = line.strip()
            if not line: continue
            sha, rel = line.split(None, 1)
            entries.append((sha, rel))

    nodes = {}
    children = defaultdict(list)
    for sha, rel in entries:
        bn = os.path.basename(rel)
        assert bn.startswith(root_prefix), f"Unexpected {bn}"
        rest = bn[len(root_prefix):]
        is_red = rel.startswith("reductions/") or "/reductions/" in rel
        if is_red:
            assert rest.endswith(".R1.lean"), f"Unexpected red {bn}"
            nid = rest[:-len(".R1.lean")]
        else:
            assert rest.endswith(".lean"), f"Unexpected leaf {bn}"
            nid = rest[:-len(".lean")]
        nid = nid.lstrip(".")
        tokens = [t for t in nid.split(".") if t in ("H1", "H2")]
        key = ".".join(tokens)
        full_p = os.path.join(DELIV, rel)
        nodes[key] = {
            "key": key,
            "rel": rel,
            "sha256": sha,
            "kind": "reduction" if is_red else "leaf",
            "bytes": os.path.getsize(full_p),
        }
        if tokens:
            parent = ".".join(tokens[:-1])
            children[parent].append(key)

    sub_size = {}
    def dfs_size(u):
        s = 1
        for c in sorted(children.get(u, [])):
            s += dfs_size(c)
        sub_size[u] = s
        return s
    tot = dfs_size("")
    assert tot == len(entries), f"Tree mismatch {tot} != {len(entries)}"

    batches = []
    spine_nodes = []

    def postorder(u, out):
        for c in sorted(children.get(u, [])):
            postorder(c, out)
        out.append(u)

    def collect(u):
        if sub_size[u] <= target_batch_size:
            out = []
            postorder(u, out)
            batches.append((u if u else "ROOT", out))
        else:
            for c in sorted(children.get(u, [])):
                collect(c)
            spine_nodes.append(u)

    collect("")
    packed = []
    cur_roots = []
    cur_nodes = []
    for r, ns in batches:
        if cur_nodes and len(cur_nodes) + len(ns) > target_batch_size:
            packed.append((cur_roots, cur_nodes))
            cur_roots = [r]
            cur_nodes = list(ns)
        else:
            cur_roots.append(r)
            cur_nodes.extend(ns)
    if cur_nodes:
        packed.append((cur_roots, cur_nodes))
    if spine_nodes:
        packed.append((["SPINE_TO_ROOT"], spine_nodes))

    seen = set()
    summary = []
    batch_dir = os.path.join(MDIR, f"batches_{tree_name}")
    os.makedirs(batch_dir, exist_ok=True)
    # Clean old batch files
    for old in os.listdir(batch_dir):
        os.remove(os.path.join(batch_dir, old))

    for idx, (roots, ns) in enumerate(packed, 1):
        bname = f"{tree_name}_batch_{idx:02d}"
        bfile = os.path.join(batch_dir, f"{bname}.sha256")
        tot_b = 0
        n_leaves = 0
        n_red = 0
        with open(bfile, "w") as out:
            for k in ns:
                for c in children.get(k, []):
                    assert c in seen, f"Dependency violation: {k} before child {c}"
                seen.add(k)
                nd = nodes[k]
                tot_b += nd["bytes"]
                if nd["kind"] == "leaf": n_leaves += 1
                else: n_red += 1
                out.write(f"{nd['sha256']}  {nd['rel']}\n")
        bsha = hashlib.sha256(open(bfile, "rb").read()).hexdigest()
        summary.append({
            "batch": bname,
            "file": f"batches_{tree_name}/{bname}.sha256",
            "sha256": bsha,
            "files": len(ns),
            "leaves": n_leaves,
            "reductions": n_red,
            "bytes": tot_b,
            "subtree_roots": roots[:5] + (["..."] if len(roots) > 5 else []),
            "num_subtrees": len(roots),
        })
    assert len(seen) == len(entries), f"Partition mismatch {len(seen)} != {len(entries)}"
    idx_path = os.path.join(MDIR, f"{tree_name}_batches.json")
    with open(idx_path, "w") as out:
        json.dump({"tree": tree_name, "total_files": len(entries), "num_batches": len(summary), "batches": summary}, out, indent=2)
    print(f"=== {tree_name}: {len(entries)} files -> {len(summary)} batches (leaf->parent, 0 dep violations) ===")
    for s in summary:
        print(f"  {s['batch']}: {s['files']:3d} files ({s['leaves']:3d} leaves, {s['reductions']:3d} red) | {s['bytes']/(1024*1024):6.2f} MiB | subtrees={s['num_subtrees']}")

build_tree_batches(
    "h1",
    "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1",
    "h1_tree.sha256",
    target_batch_size=300,
)
build_tree_batches(
    "h2",
    "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2",
    "h2_tree.sha256",
    target_batch_size=350,
)
