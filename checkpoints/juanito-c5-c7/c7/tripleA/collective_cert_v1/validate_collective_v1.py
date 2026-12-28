#!/usr/bin/env python3
"""
Independent pure-Python validator for TripleA collective_cert_v1 sources.
NO Lean execution, NO tools/check.sh, NO SAT search.

Verifies directly from emitted .lean source text on disk:
  1. Static hygiene: no sorry/admit/axiom/native_decide/double-quote, bytes <= 524288 (target <= 500000).
  2. Official pinned linter: python3 -I tools/lint.py --code <file> (pure static Python, no Lean).
  3. Exact Store2 -> Store4 slot decoding from st* and s0 definitions (readBits 16).
  4. Exact ReplayFast.packedGroup 60-bit word & 15-bit token roundtrip + slot < 8192 guard.
  5. Independent full resolution replay (EVEN_MASK_13) verifying exact final masks
     in outputs_ok (for collective H1) and ok (for H2, H3), plus peak replay memory.
"""
import hashlib, json, re, resource, subprocess, sys, time, tracemalloc
from pathlib import Path

LINT_PY = Path("/workspace/snake-in-the-box-q7/reflective_replay_work/lean_env/oma_local_26b4f6bc/tools/lint.py")
EVEN_MASK_13 = ((1 << (128 * 13)) - 1) // 3


def rf_res(x: int, y: int) -> int:
    m = (x & (y >> 1)) & EVEN_MASK_13
    if m == 0:
        m = (y & (x >> 1)) & EVEN_MASK_13
        if m == 0:
            return x
        p = m ^ (m & (m - 1))
        return (y ^ p) | (x ^ (p << 1))
    p = m ^ (m & (m - 1))
    return (x ^ p) | (y ^ (p << 1))


def read_bits_16(v: int) -> int:
    """Exact mirror of Replay.readBits 16 v."""
    out = 0
    for _ in range(16):
        b = v & 0x7FF
        if b != 0:
            out |= (1 << b)
        v >>= 11
    assert v == 0, f"readBits 16 overflow: leftover {v}"
    return out


def parse_store_expr(expr: str, defs: dict):
    """Parse (.fork L R) / (leaf 0x...) / stXXXX into binary tree of masks."""
    expr = expr.strip()
    if expr in defs:
        return defs[expr]
    if expr.startswith("(leaf 0x") and expr.endswith(")"):
        return read_bits_16(int(expr[8:-1], 16))
    assert expr.startswith("(.fork ") and expr.endswith(")"), f"bad store expr: {expr[:40]}"
    inner = expr[7:-1].strip()
    # Split inner into two balanced top-level subexpressions
    parts = []
    i = 0
    n = len(inner)
    while i < n:
        while i < n and inner[i].isspace():
            i += 1
        if i >= n:
            break
        if inner[i] == "(":
            d = 0
            j = i
            while j < n:
                if inner[j] == "(": d += 1
                elif inner[j] == ")":
                    d -= 1
                    if d == 0:
                        j += 1
                        break
                j += 1
            parts.append(inner[i:j])
            i = j
        else:
            j = i
            while j < n and not inner[j].isspace():
                j += 1
            parts.append(inner[i:j])
            i = j
    assert len(parts) == 2, f"expected 2 fork children, got {len(parts)}"
    return ("fork", parse_store_expr(parts[0], defs), parse_store_expr(parts[1], defs))


def flatten_store2_to_slots(node, idx=0, bit=1, out=None):
    """Exact mirror of Replay.Store.get / ReplayFast.fromStore2 indexing:
    left child takes even indices (bit 0), right child takes odd indices (bit 1)."""
    if out is None:
        out = {}
    if isinstance(node, int):
        out[idx] = node
        return out
    _, l, r = node
    flatten_store2_to_slots(l, idx, bit << 1, out)
    flatten_store2_to_slots(r, idx | bit, bit << 1, out)
    return out


def decode_and_replay_proof(path: Path) -> dict:
    txt = path.read_text()
    raw = txt.encode("utf-8")
    fbytes = len(raw)
    sha = hashlib.sha256(raw).hexdigest()

    # 1. Static hygiene
    for bad in [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bnative_decide\b"]:
        assert not re.search(bad, txt), f"forbidden token {bad} in {path.name}"
    assert '"' not in txt, f"double quote in {path.name}"
    assert fbytes <= 524288, f"exceeds 512 KiB: {fbytes}"

    # 2. Pinned lint.py --code
    lp = subprocess.run(["python3", "-I", str(LINT_PY), "--code", str(path)], capture_output=True, text=True)
    lint_json = json.loads(lp.stdout)
    assert lp.returncode == 0 and lint_json.get("ok") is True, f"lint --code failed on {path.name}: {lint_json}"

    # 3. Parse st* and s0 -> initial slot map
    st_defs = {}
    for m in re.finditer(r"^private def (st[LR]*) : Replay\.Store := (.+)$", txt, re.M):
        st_defs[m.group(1)] = parse_store_expr(m.group(2), st_defs)
    ms0 = re.search(r"^def s0 : Store := (.+)$", txt, re.M)
    assert ms0, f"no s0 in {path.name}"
    s0_tree = parse_store_expr(ms0.group(1), st_defs)
    store = flatten_store2_to_slots(s0_tree)
    num_roots = len(store)

    # 4. Decode packedGroup literals in order & verify 15-bit roundtrip
    matches = re.findall(r"ReplayFast\.packedGroup\s+(\d+)\s+0x([0-9a-fA-F]+)", txt)
    assert matches, f"no packedGroup in {path.name}"
    MASK60 = (1 << 60) - 1
    toks = []
    max_slot = 0
    total_words = 0
    for d_s, hex_s in matches:
        d = int(d_s)
        n = int(hex_s, 16)
        count = 4 * (1 << d)
        z = n
        rebuilt = 0
        for j in range(count):
            w = z & MASK60
            rebuilt |= (w << (60 * j))
            for k in range(4):
                t = (w >> (15 * k)) & 0x7FFF
                assert 0 <= t < 32768, f"15-bit overflow: {t}"
                sl = t >> 2
                assert sl < 8192, f"slot >= 8192: {sl}"
                if sl > max_slot:
                    max_slot = sl
                toks.append(t)
            z >>= 60
            total_words += 1
        assert z == 0 and rebuilt == n, "packedGroup roundtrip mismatch"

    # 5. Independent full resolution replay
    tracemalloc.start()
    t0 = time.monotonic()
    acc = store[0]
    n_load = n_res = n_put = n_nop = 0
    for t in toks:
        tag = t & 3
        sl = t >> 2
        if tag == 0:
            n_nop += 1
        elif tag == 1:
            acc = store[sl]
            n_load += 1
        elif tag == 2:
            acc = rf_res(acc, store[sl])
            n_res += 1
        elif tag == 3:
            store[sl] = acc
            n_put += 1
    dt = time.monotonic() - t0
    _, peak_py_bytes = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    # 6. Verify exact final masks declared in outputs_ok or ok
    m_out = re.search(
        r"private theorem outputs_ok : \[([^\]]+)\] = \[([^\]]+)\] := by rfl", txt
    )
    m_ok = re.search(
        r"private theorem ok : .*\.2 = 0x([0-9a-fA-F]+) := by rfl", txt
    )
    verified_outputs = []
    if m_out:
        lhs_slots = [int(x) for x in re.findall(r"ReplayFast\.get4 done\.1 (\d+)", m_out.group(1))]
        rhs_masks = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", m_out.group(2))]
        assert len(lhs_slots) == len(rhs_masks) and len(lhs_slots) >= 2
        for sl, expected in zip(lhs_slots, rhs_masks):
            got = store.get(sl, -1)
            assert got == expected, f"outputs_ok mismatch at slot {sl}: got {hex(got)}, expected {hex(expected)}"
            verified_outputs.append({"slot": sl, "mask": f"0x{expected:x}", "exact_match": True})
    elif m_ok:
        expected = int(m_ok.group(1), 16)
        assert acc == expected, f"ok mismatch: got {hex(acc)}, expected {hex(expected)}"
        verified_outputs.append({"slot": "acc", "mask": f"0x{expected:x}", "exact_match": True})
    else:
        raise AssertionError(f"neither outputs_ok nor ok found in {path.name}")

    return {
        "file": path.name,
        "bytes": fbytes,
        "within_500k": fbytes <= 500000,
        "within_512kib": fbytes <= 524288,
        "sha256": sha,
        "lint_code_ok": True,
        "roots_decoded": num_roots,
        "packed_groups": len(matches),
        "packed_words": total_words,
        "tokens_total": len(toks),
        "token_15bit_roundtrip_ok": True,
        "max_slot_index": max_slot,
        "max_slot_lt_8192": max_slot < 8192,
        "replay_ops": {"load": n_load, "res": n_res, "put": n_put, "nop": n_nop},
        "replay_res_le_30000": n_res <= 30000,
        "verified_outputs": verified_outputs,
        "replay_elapsed_s": round(dt, 4),
        "replay_peak_py_kib": round(peak_py_bytes / 1024, 1),
    }


def main():
    base = Path(sys.argv[1])
    report = {
        "status": "PURE_PYTHON_VALIDATION_ONLY_NO_LEAN_NO_CHECKER",
        "lint_tool": str(LINT_PY),
        "reductions": [],
        "proofs": [],
    }
    for rp in sorted((base / "reductions").glob("*.lean")):
        txt = rp.read_text()
        raw = txt.encode("utf-8")
        assert '"' not in txt and "sorry" not in txt and "native_decide" not in txt
        lp = subprocess.run(["python3", "-I", str(LINT_PY), "--code", str(rp)], capture_output=True, text=True)
        lj = json.loads(lp.stdout)
        assert lp.returncode == 0 and lj.get("ok") is True, f"lint failed on {rp.name}: {lj}"
        # Check zero extra defs/structures/inductives beyond H1..H3
        others = re.findall(r"^\s*(?:noncomputable\s+)?(def|abbrev|structure|inductive|class|instance)\s+(\S+)", txt, re.M)
        extra = [name for kind, name in others if not (kind == "def" and re.fullmatch(r"H[1-9]", name))]
        assert not extra, f"extra defs in reduction: {extra}"
        report["reductions"].append({
            "file": rp.name,
            "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "lint_code_ok": True,
            "h_defs": [name for kind, name in others],
            "extra_defs": extra,
        })

    for pp in sorted((base / "proofs").glob("*.lean")):
        report["proofs"].append(decode_and_replay_proof(pp))

    ru = resource.getrusage(resource.RUSAGE_SELF)
    report["validator_process_max_rss_kib"] = ru.ru_maxrss
    out_p = base / "validation_log.json"
    out_p.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
