#!/usr/bin/env python3
"""
depth4_recon.py — 深度 4、宽度 2 电路的规范形枚举侦察（S3）

规范形 R1'（"处处宽 2" 的最保守读法，见 paper/DEPTH4_RECON.md / PvsNP/NormalForm4.lean 头部）:
  DNF4  : 公式 = OR of terms
  term  :  = AND of clauses          (clause 个数 k 有界)
  clause:  = OR of at most 2 atoms   (clause 宽度 <= 2)
  atom  :  = AND of at most 2 literals

语义（位掩码；点在 0..2^n-1，bit i = x_i）:
  atom/clause/term/formula 的接受集分别是 交/并/交/并。

正确性 = union(terms) 恰好等于 ODD（奇重量点集）。因为每个 term 必须 ⊆ ODD，
所以这是"用 ODD 的子集精确铺满 ODD"的集合覆盖问题。

关键结构引理（本脚本用来剪枝）：
  ⋂_{j<k}(A_{j1} ∪ A_{j2}) = ⋃_{σ∈{1,2}^k} ⋂_j A_{jσ(j)}
  每个 ⋂_j A_{jσ(j)} 是维数 >= n-2k 的子立方。若 term ⊆ ODD，则每个子立方
  必须单点（维数 >=1 的子立方两种奇偶都有）。故 |term| <= 2^k，且每个非空子立方
  都钉死全部 n 个变量。

用法: python3 tools/depth4_recon.py [n ...]        环境变量 K=最多 clause 数, MAXATOM=atom 最大长度
"""
import os, sys, time, itertools
from itertools import combinations
import numpy as np

def parity_mask(n):
    N = 1 << n
    odd = 0
    for p in range(N):
        if bin(p).count("1") & 1:
            odd |= (1 << p)
    return N, odd

def atom_table(n, maxlen):
    out = {}
    lits = []
    for i in range(n):
        for b in (0, 1):
            m = 0
            for p in range(1 << n):
                if ((p >> i) & 1) == b:
                    m |= (1 << p)
            lits.append(((i, b), m))
    for key, m in lits:
        out[m] = min(out.get(m, 99), 1)
    for L in range(2, maxlen + 1):
        for combo in combinations(lits, L):
            if len({k[0] for k, _ in combo}) != L:
                continue
            m = combo[0][1]
            for _, mm in combo[1:]:
                m &= mm
            if m:
                out[m] = min(out.get(m, 99), L)
    return out

def clause_table(n, atoms):
    keys = list(atoms)
    out = dict(atoms)
    for a, b in combinations(keys, 2):
        m = a | b
        L = min(atoms[a] + atoms[b], 99)
        out[m] = min(out.get(m, 99), L)
    # clause = single atom already included
    return out

def uniq(arr):
    return np.unique(arr)

def main():
    ns = [int(x) for x in sys.argv[1:]] or [4, 5, 6]
    K = int(os.environ.get("K", "4"))
    MAXATOM = int(os.environ.get("MAXATOM", "2"))
    CAP = int(os.environ.get("CAP", "20000000"))
    report = []
    for n in ns:
        t0 = time.time()
        N, odd = parity_mask(n)
        atoms = atom_table(n, MAXATOM)
        clauses = clause_table(n, atoms)
        C = np.array(sorted(clauses), dtype=np.uint64)
        print(f"[n={n}] points={N} |ODD|={bin(odd).count('1')} atoms={len(atoms)} clauses={len(C)}", flush=True)
        thresh_for_gain = None  # 需要 term 至少多大才可能减少 term 数
        best = 2 ** (((n + 1) // 2) - 1)  # depth-3 的项数
        # 若 min_terms <= best-1，则需要某 term 大小 >= ceil(|ODD|/(best-1))
        # 更准确：k 个 term 覆盖 |ODD|，则最大 term >= ceil(|ODD|/k)。
        need = -(-bin(odd).count('1') // (best - 1)) if best > 1 else None
        print(f"[n={n}] depth3 terms={best}; 若要用 {best-1} 个 term 击败它，需某个 term 大小 >= {need}", flush=True)

        # ---- 逐层枚举：L1 = clauses; L_{k} = L_{k-1} ∩ clause（全部掩码，不去 ODD） ----
        cur = C.copy()
        inside = np.zeros(0, dtype=np.uint64)   # term 掩码 ⊆ ODD
        layers = {1: int(cur.size)}
        for k in range(1, K + 1):
            if k > 1:
                parts = []
                for c in C:
                    parts.append(np.unique(cur & c))
                cur = np.unique(np.concatenate(parts))
                del parts
                layers[k] = int(cur.size)
                print(f"[n={n}] L{k}: 前缀掩码 {cur.size} (distinct)", flush=True)
                if cur.size > CAP:
                    print(f"[n={n}] ! 超过 CAP={CAP}，停在 k={k}", flush=True)
                    break
            inl = cur[(cur & np.uint64(~odd & ((1 << N) - 1))) == 0]
            inl = inl[inl != 0]
            inside = np.unique(np.concatenate([inside, inl])) if inside.size else np.unique(inl)
            if inl.size:
                sz = np.array([bin(int(m)).count("1") for m in inl])
                print(f"[n={n}]   k={k}: ⊆ODD 的 term 数={inl.size}, 最大 size={int(sz.max())}", flush=True)
        # ---- 报告 ----
        sizes = np.array([bin(int(m)).count("1") for m in inside]) if inside.size else np.array([0])
        maxsz = int(sizes.max()) if inside.size else 0
        print(f"[n={n}] K<={K}: 所有 ⊆ODD term 的 size 分布: {sorted(set(sizes.tolist()))}, max={maxsz}", flush=True)

        # ---- 最小覆盖（用极大 term；若 max < need 则直接判定无增益） ----
        def maximal(masks):
            ms = sorted(masks, key=lambda m: -bin(m).count("1"))
            keep = []
            for m in ms:
                if not any((m & ~k2) == 0 for k2 in keep):
                    keep.append(m)
            return keep
        mx = maximal([int(m) for m in inside])
        pts = [p for p in range(N) if (odd >> p) & 1]
        full = odd
        # 若 maxsz < need，不可能用更少 term
        if need is not None and maxsz < need:
            mc = None
            verdict = f"无增益（最大 term={maxsz} < 需要的 {need}；至少 {best} 个 term）"
        else:
            byp = {p: [m for m in mx if (m >> p) & 1] for p in pts}
            bestv = [len(pts) + 1]
            def rec(unc, cnt):
                if unc == 0:
                    bestv[0] = min(bestv[0], cnt); return
                if cnt + 1 >= bestv[0]:
                    return
                p = min((q for q in pts if (unc >> q) & 1), key=lambda q: len(byp[q]))
                for m in byp[p]:
                    rec(unc & ~m, cnt + 1)
            rec(full, 0)
            mc = bestv[0]
            verdict = f"最小 term 数 = {mc}（depth3 = {best}）"
        dt = time.time() - t0
        print(f"[n={n}] {verdict}  耗时 {dt:.1f}s", flush=True)
        report.append((n, maxsz, mc, best, dt, layers))
    print()
    print("n | max |T| ⊆ODD | min terms | depth3 | time")
    for n, maxsz, mc, best, dt, layers in report:
        print(f"{n} | {maxsz} | {mc} | {best} | {dt:.1f}s | layers={layers}")

if __name__ == "__main__":
    main()
