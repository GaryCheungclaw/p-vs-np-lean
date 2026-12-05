#!/usr/bin/env python3
"""
n7_certificate.py: machine-checkable certificate for cap3(7) = 24.

WHAT THIS DOES
--------------
Builds, in one run, every number that the certificate paper/n7_certificate.md
and paper/n7_certificate.json contain:

  * the complete size-vector space for |A| = 25 in Q_6 = Q_4 x Q_2
    (120 vectors, 16 kept, 104 eliminated), with the exact inequality that
    eliminates each one;
  * the full 16-case table: (n_0,n_1,n_2,n_3), why the case survives the
    algebraic filters, candidate pair count, exact pair checks, hits;
  * a positive control (the same engine at |A| = 24 must find a 24-set);
  * the lower-bound witness (12 width-3 clauses, 24 odd-weight models,
    definability against all 64 subcube shapes);
  * sha256 digests of the key intermediate objects, so an independent rerun
    can be compared field by field.

The upper-bound enumeration is not re-implemented here: it calls
tools/n7_audit.py (Q6 table constructor and run_case) directly, so the
certificate exercises exactly the shipped engine and cannot silently drift
from it.

HARDWARE NOTE
-------------
No Lean, no lake. Pure numpy, single process, peak RSS well below 1.5 GB.

  /Users/qwer3/.openclaw/workspace-main/projects/quant/.venv/bin/python \
      tools/n7_certificate.py

Writes paper/n7_certificate.json and paper/n7_certificate.md next to the repo.
Exit code 0 only if every expected number matches the live computation.

Author: AZ1 subline, 2026-12-05.
"""
import hashlib
import itertools
import json
import os
import platform
import resource
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
sys.path.insert(0, HERE)

# Default: write next to the paper (tracked files).  Set PNP_REPRO_DIR to redirect
# every generated artifact elsewhere (e.g. /tmp) so a verification rerun never
# touches tracked files.  See paper/REPRODUCE.md.
OUT_DIR = os.environ.get("PNP_REPRO_DIR") or os.path.join(REPO, "paper")

import n7_audit as A  # noqa: E402  (shipped engine: Q6 and run_case)

T0 = time.time()

TOTAL = 25
CAP = 48                      # 3 * 2^mb with mb = 4
EXPECTED = {"pairs": 175744896, "exact": 644160, "hits": 0}

IN_EQ = [
    ("I0", "5*n_0 + n_1 + n_2 <= 48", lambda v: 5 * v[0] + v[1] + v[2]),
    ("I3", "5*n_3 + n_1 + n_2 <= 48", lambda v: 5 * v[3] + v[1] + v[2]),
    ("I1", "5*n_1 + n_0 + n_3 <= 48", lambda v: 5 * v[1] + v[0] + v[3]),
    ("I2", "5*n_2 + n_0 + n_3 <= 48", lambda v: 5 * v[2] + v[0] + v[3]),
]

WITNESS_CLAUSES7 = [
    [(0, True), (1, True), (5, False)], [(0, False), (1, False), (5, True)],
    [(2, True), (3, True), (4, False)], [(2, True), (3, False), (4, True)],
    [(2, False), (3, True), (4, True)], [(2, False), (3, False), (4, False)],
    [(0, True), (1, True), (6, True)], [(0, False), (1, False), (6, False)],
    [(0, True), (5, False), (6, True)], [(0, False), (5, True), (6, False)],
    [(1, True), (5, False), (6, True)], [(1, False), (5, True), (6, False)],
]


def canon(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def sha(obj):
    return hashlib.sha256(canon(obj)).hexdigest()


def pc(m):
    return bin(int(m)).count("1")


def max_cn(points, m):
    """max_y |A ∩ CN(y)| over y in Q_m (closed neighbourhood)."""
    S = set(points)
    return max(len(S & ({y} | {y ^ (1 << i) for i in range(m)})) for y in range(1 << m))


def lower_bound_witness():
    """Recompute the 24-point witness and its definability, from scratch."""
    models = [x for x in range(128)
              if all(any(((x >> i) & 1) == int(b) for (i, b) in C)
                     for C in WITNESS_CLAUSES7)]
    S = set(models)
    even = [u for u in range(128) if pc(u) % 2 == 0]
    deg = [sum(1 for i in range(7) if (u ^ (1 << i)) in S) for u in even]
    shapes = [T for k in range(4) for T in itertools.combinations(range(7), k)]
    uncovered = 0
    for x in range(128):
        if x in S:
            continue
        if not any(all(any((a ^ x) >> t & 1 for t in T) for a in S) for T in shapes):
            uncovered += 1
    return {
        "clauses": len(WITNESS_CLAUSES7),
        "models": len(models),
        "model_points": models,
        "odd_weight": all(pc(x) % 2 == 1 for x in models),
        "max_closed_cn": max_cn(models, 7),
        "sum_even_degree": sum(deg),
        "uncovered_points": uncovered,
        "definable": uncovered == 0,
        "sha256_models": sha(models),
    }


def main():
    q = A.Q6()

    # ---- size-vector space -------------------------------------------------
    vecs = [v for v in itertools.product(range(9), repeat=4) if sum(v) == TOTAL]
    assert len(vecs) == 120, f"expected 120 size vectors, got {len(vecs)}"

    elim = {}
    kept = []
    for v in vecs:
        bad = tuple(name for name, _, f in IN_EQ if f(v) > CAP)
        if bad:
            elim.setdefault(bad, []).append(list(v))
        else:
            kept.append(list(v))
    kept.sort()
    assert len(kept) == 16, f"expected 16 kept vectors, got {len(kept)}"
    assert sum(len(x) for x in elim.values()) == 104

    print(f"[cert] size vectors {len(vecs)}, kept {len(kept)}, killed {len(vecs)-len(kept)}")
    for sig in elim:
        print(f"[cert]   killed by {sig}: {len(elim[sig])}")

    # ---- the 16 cases: full enumeration ------------------------------------
    cases = []
    totals = {"pairs": 0, "surv": 0, "exact": 0, "hits": 0}
    for idx, v in enumerate(kept, 1):
        t0 = time.time()
        r = A.run_case(q, v[0], v[1], v[2], v[3], TOTAL, stop_first=False)
        lhs = {name: int(IN_EQ[k][2](v)) for k, (name, _, _) in enumerate(IN_EQ)}
        cases.append({
            "case": idx,
            "sizes": v,
            "lhs": lhs,
            "slack": {k: CAP - x for k, x in lhs.items()},
            "pairs": int(r["pairs"]),
            "filter_passing": int(r["surv"]),
            "exact": int(r["exact"]),
            "hits": int(bool(r["found"])),
            "sec": round(time.time() - t0, 2),
        })
        totals["pairs"] += int(r["pairs"])
        totals["surv"] += int(r["surv"])
        totals["exact"] += int(r["exact"])
        totals["hits"] += int(bool(r["found"]))
        print(f"[cert] case {idx:2d}/16 sizes={v} pairs={r['pairs']:>10,} "
              f"filter={r['surv']:>8,} exact={r['exact']:>7,} hits={int(r['found'])}",
              flush=True)

    # ---- positive control: same engine at |A| = 24 -------------------------
    t0 = time.time()
    pc_rec = A.run_case(q, 6, 6, 6, 6, 24, stop_first=True)
    control = {
        "sizes": [6, 6, 6, 6],
        "total": 24,
        "found": bool(pc_rec["found"]),
        "pairs": int(pc_rec["pairs"]),
        "filter_passing": int(pc_rec["surv"]),
        "exact": int(pc_rec["exact"]),
        "sec": round(time.time() - t0, 2),
    }
    assert control["found"], "positive control failed: engine cannot find a 24-set"

    # ---- lower bound witness ------------------------------------------------
    witness = lower_bound_witness()
    assert witness["models"] == 24 and witness["max_closed_cn"] <= 3 \
        and witness["definable"] and witness["odd_weight"]

    # ---- hashes -------------------------------------------------------------
    case_digest = [[c["sizes"][0], c["sizes"][1], c["sizes"][2], c["sizes"][3],
                    c["pairs"], c["filter_passing"], c["exact"], c["hits"]]
                   for c in cases]
    elim_digest = [[list(sig), elim[sig]] for sig in sorted(elim)]
    hashes = {
        "size_vectors_all_120": sha(vecs),
        "kept_16_vectors": sha(kept),
        "elimination_groups": sha(elim_digest),
        "case_table": sha(case_digest),
        "totals": sha(totals),
        "witness_models": sha(witness["model_points"]),
    }

    sec = round(time.time() - T0, 1)
    rss = round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1048576.0, 1)

    out = {
        "script": "tools/n7_certificate.py",
        "engine": "tools/n7_audit.py (Q6, run_case)",
        "date": "2026-12-05",
        "claim": {
            "upper": "L_3(Q_6) <= 24 by complete enumeration, 0 hits at |A| = 25",
            "lower": "explicit definable 24-set in Q_7 from 12 width-3 clauses",
            "conclusion": "cap3(7) = 24",
            "reduction": "cap3(n) <= L_3(Q_{n-1}) via nb_le_of_definable; "
                         "equality checked at n = 4,5,6 in tools/n7_regression.py",
        },
        "environment": {
            "python": sys.version,
            "numpy": np.__version__,
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cwd": REPO,
        },
        "size_vector_space": {
            "total_candidates": len(vecs),
            "kept": len(kept),
            "eliminated": sum(len(x) for x in elim.values()),
            "constraints": [expr for _, expr, _ in IN_EQ],
        },
        "elimination": [
            {
                "violated": list(sig),
                "expressions": [e for n, e, _ in IN_EQ if n in sig],
                "count": len(elim[sig]),
                "vectors": elim[sig],
            }
            for sig in sorted(elim)
        ],
        "cases": cases,
        "totals": totals,
        "positive_control": control,
        "lower_bound": witness,
        "hashes": hashes,
        "reproduce": {
            "command": "/Users/qwer3/.openclaw/workspace-main/projects/quant/.venv/bin/python "
                       "tools/n7_certificate.py",
            "expected": EXPECTED,
            "measured_sec": sec,
            "peak_rss_mb": rss,
            "expected_runtime_sec_range": [max(1, int(sec * 0.5)), int(sec * 3)],
        },
    }

    ok = (totals["pairs"] == EXPECTED["pairs"]
          and totals["exact"] == EXPECTED["exact"]
          and totals["hits"] == EXPECTED["hits"])

    os.makedirs(OUT_DIR, exist_ok=True)
    json_path = os.path.join(OUT_DIR, "n7_certificate.json")
    with open(json_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1, ensure_ascii=False)

    md_path = os.path.join(OUT_DIR, "n7_certificate.md")
    with open(md_path, "w", encoding="utf-8") as fh:
        fh.write(render_md(out))

    print(f"[cert] totals pairs={totals['pairs']:,} exact={totals['exact']:,} "
          f"hits={totals['hits']} expected_match={ok}")
    print(f"[cert] case_table sha256={hashes['case_table']}")
    print(f"[cert] wrote {json_path}")
    print(f"[cert] wrote {md_path}")
    print(f"[cert] runtime {sec}s peak_rss {rss} MB")
    if not ok:
        print("[cert] FATAL: computed totals differ from the expected values", file=sys.stderr)
        sys.exit(1)


def render_md(o):
    L = []
    w = L.append
    w("# cap3(7) = 24：可复核证书\n")
    w("本文件由 `tools/n7_certificate.py` 现场生成，脚本里的每个数字都来自本次运行，"
      "没有手抄。JSON 版本见 `paper/n7_certificate.json`。\n")
    w("## 0 结论\n")
    w("- 上界：`|A| = 25` 的完全枚举，16 个保留 case 全部 0 命中，故 `L_3(Q_6) <= 24`。")
    w("- 下界：12 条 width-3 子句给出 24 个奇权重点，闭邻域最大 3，且对所有 64 种子立方体形状可定义，"
      "故 `cap3(7) >= 24`。")
    w("- 归约：`cap3(n) <= L_3(Q_{n-1})`（Lean 定理 `nb_le_of_definable`）；"
      "等号在 n = 4, 5, 6 已由 `tools/n7_regression.py` 对拍验证。")
    w("- 因此 `cap3(7) = 24`。\n")

    w("## 1 复现声明\n")
    w("| 项目 | 值 |")
    w("|---|---|")
    w(f"| 脚本 | `{o['script']}`（复用 `{o['engine']}`） |")
    w(f"| 运行命令 | `{o['reproduce']['command']}` |")
    w(f"| Python | `{o['environment']['python'].splitlines()[0]}` |")
    w(f"| numpy | `{o['environment']['numpy']}` |")
    w(f"| 平台 | `{o['environment']['platform']}` |")
    w(f"| 预期关键输出 | pairs = {o['reproduce']['expected']['pairs']:,}，"
      f"exact = {o['reproduce']['expected']['exact']:,}，hits = {o['reproduce']['expected']['hits']} |")
    w(f"| 本次实测 | pairs = {o['totals']['pairs']:,}，"
      f"exact = {o['totals']['exact']:,}，hits = {o['totals']['hits']} |")
    lo, hi = o['reproduce']['expected_runtime_sec_range']
    w(f"| 耗时 | 本次 {o['reproduce']['measured_sec']} s，同类机器预期 {lo} s 到 {hi} s |")
    w(f"| 峰值内存 | {o['reproduce']['peak_rss_mb']} MB |")
    w("")

    w("## 2 规模向量空间\n")
    ss = o["size_vector_space"]
    w(f"`|A| = 25` 拆成 `Q_6 = Q_4 x Q_2` 的四片 `A_0..A_3`，每片大小不超过 8，"
      f"共 `{ss['total_candidates']}` 个规模向量。其中 `{ss['kept']}` 个通过全部代数不等式，"
      f"`{ss['eliminated']}` 个被淘汰。四条必要不等式是：\n")
    for e in ss["constraints"]:
        w(f"- `{e}`")
    w("")

    w("## 3 16 个保留 case 的全表\n")
    w("每行一个规模向量 `(n_0,n_1,n_2,n_3)`。`lhs` 是四条不等式的左端，`slack = 48 - lhs`。"
      "`pairs` 是该 case 枚举的 `(A_0,A_3)` 对数，`filter` 是通过求和必要条件的对数，"
      "`exact` 是真正做逐点检查的候选组合数，`hits` 是找到的可行 25 集数。\n")
    w("| # | (n0,n1,n2,n3) | lhs I0,I3,I1,I2 | slack | pairs | filter | exact | hits |")
    w("|---|---|---|---|---|---|---|---|")
    for c in o["cases"]:
        s = c["sizes"]
        lhs = c["lhs"]
        sl = c["slack"]
        w(f"| {c['case']} | ({s[0]},{s[1]},{s[2]},{s[3]}) | "
          f"{lhs['I0']},{lhs['I3']},{lhs['I1']},{lhs['I2']} | "
          f"{sl['I0']},{sl['I3']},{sl['I1']},{sl['I2']} | "
          f"{c['pairs']:,} | {c['filter_passing']:,} | {c['exact']:,} | {c['hits']} |")
    w(f"| 合计 | | | | {o['totals']['pairs']:,} | {o['totals']['surv']:,} | "
      f"{o['totals']['exact']:,} | {o['totals']['hits']} |")
    w("")
    w("保留的理由统一是：四条必要不等式全部成立（slack 全部非负），因此这个规模向量"
      "不能靠求和条件排除，必须进入完全枚举。\n")

    w("## 4 104 个淘汰向量（按违反的不等式分组）\n")
    w("不逐行罗列，按违反的不等式集合分组。每类给出数量与全部向量。\n")
    for g in o["elimination"]:
        w(f"- 违反 `{', '.join(g['violated'])}`（{'; '.join('`'+e+'`' for e in g['expressions'])}），"
          f"共 {g['count']} 个：")
        w("  " + "；".join("(" + ",".join(map(str, v)) + ")" for v in g["vectors"]))
    w("")
    w("每类内部的向量互不重叠，各组数量之和等于 104。\n")

    w("## 5 正控制与下界见证\n")
    pc_ = o["positive_control"]
    w(f"- 同一引擎在 `(6,6,6,6)`、`|A| = 24` 时必须找到解：`found = {pc_['found']}`，"
      f"候选对 {pc_['pairs']:,}，逐点检查 {pc_['exact']:,}。这证明 25 处的 0 命中不是引擎写死。")
    lb = o["lower_bound"]
    w(f"- 下界见证：{lb['clauses']} 条子句，模型数 {lb['models']}，全部奇权 = {lb['odd_weight']}，"
      f"闭邻域最大值 {lb['max_closed_cn']}，偶中心度数和 {lb['sum_even_degree']}（等于 7·24），"
      f"未被覆盖点 {lb['uncovered_points']}，可定义 = {lb['definable']}。\n")

    w("## 6 哈希\n")
    w("对关键中间量做 sha256。别人复跑后若这些值一致，说明枚举路径与计数完全一致。\n")
    w("| 对象 | sha256 |")
    w("|---|---|")
    names = {
        "size_vectors_all_120": "120 个规模向量（有序）",
        "kept_16_vectors": "16 个保留向量",
        "elimination_groups": "淘汰分组（签名 + 向量表）",
        "case_table": "16 case 表（sizes,pairs,filter,exact,hits）",
        "totals": "总计对",
        "witness_models": "下界见证模型点",
    }
    for k, v in o["hashes"].items():
        w(f"| {names.get(k, k)} | `{v}` |")
    w("")
    w("复核方法：在仓库根目录运行第 1 节的命令，比较 `paper/n7_certificate.json` 中 "
      "`hashes` 与本表是否逐字相同。\n")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    main()
