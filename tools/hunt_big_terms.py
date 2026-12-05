#!/usr/bin/env python3
"""
hunt_big_terms.py — 找"大 term"：term ⊆ ODD 且 |term| > 2^(floor(n/2))。

为什么只找大 term：若 k 个 term 覆盖 |ODD|，则最大 term ≥ ceil(|ODD|/k)。
- n=5: |ODD|=16, depth3 用 4 个 term；要用 3 个 term 需某 term ≥ 6。
- n=6: |ODD|=32, depth3 用 4 个 term；要用 3 个 term 需某 term ≥ 11；
       但 |term| <= 2^k (子立分解)，故 k <= 3 时 |term| <= 8，直接从 k=4 开始找。

方法（穷举 k<=4，前缀大小剪枝）:
  任何 term T = C1∩…∩Ck ⊆ ODD 满足 T ⊆ 前缀 m = C1∩…∩Ci（任意顺序），
  故可剪掉 |m| < need 的前缀。对最后一层用等价条件：
      m∩c ⊆ ODD  ⟺  c ∩ (m\\ODD) = ∅.
  于是最后一层的每个结果自动 ⊆ ODD，不需要再筛。

k>=5 只做随机+结构化采样（诚实标注未穷举）。
"""
import sys, time, os, random
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from depth4_recon import atom_table, clause_table, parity_mask

def popcnt(arr):
    return np.bitwise_count(arr)

def find_terms(n, need, K=4, verbose=True, cap=int(os.environ.get("CAP", "6000000"))):
    N, odd = parity_mask(n)
    ALL = (1 << N) - 1
    atoms = atom_table(n, 2)
    clauses = clause_table(n, atoms)
    C = np.array(sorted(clauses), dtype=np.uint64)
    EVEN = np.uint64(ALL & ~odd)  # 偶点
    t0 = time.time()
    found = []   # (mask, k)
    # --- 单 clause ⊆ ODD ---
    pc = popcnt(C)
    ok = C[((C & EVEN) == 0) & (pc >= need)]
    for m in ok:
        found.append((int(m), 1))
    # --- 前缀 = 2 个 clause 的交，且 size >= need ---
    pairs = []
    for i in range(len(C)):
        m = C[i] & C[i:]
        sel = m[popcnt(m) >= need]
        if sel.size:
            pairs.append(sel)
            # 本身 ⊆ ODD 的 term
            o = sel[(sel & EVEN) == 0]
            for x in o:
                found.append((int(x), 2))
    P = np.unique(np.concatenate(pairs)) if pairs else np.zeros(0, dtype=np.uint64)
    if verbose:
        print(f"  [k<=2] 前缀(>= {need})={P.size}, 找到 {len(found)} 个 term, {time.time()-t0:.1f}s", flush=True)
    layer = P
    for k in range(3, K + 1):
        acc = np.zeros(0, dtype=np.uint64)
        nf = 0
        for c in C:
            # c 与 prefix 的 excess 不交 ⟹ prefix ∩ c ⊆ ODD
            sel = layer[(layer & EVEN & c) == 0]
            if sel.size == 0:
                continue
            v = sel & c
            v = v[popcnt(v) >= need]
            if v.size:
                acc = np.unique(np.concatenate([acc, v])) if acc.size else np.unique(v)
                nf += v.size
        if verbose:
            print(f"  [k={k}] 候选 {nf}, 去重后 ⊆ODD 的 term {acc.size}, {time.time()-t0:.1f}s", flush=True)
        for x in acc:
            found.append((int(x), k))
        # 下一层的前缀：所有 (layer ∩ c) 中 size >= need 的（不要求 ⊆ ODD！）
        nxt = []
        for c in C:
            v = layer & c
            v = v[popcnt(v) >= need]
            if v.size:
                nxt.append(v)
        layer = np.unique(np.concatenate(nxt)) if nxt else np.zeros(0, dtype=np.uint64)
        if verbose:
            print(f"  [k={k}] 下一层前缀 {layer.size}", flush=True)
        if layer.size > cap:
            print(f"  ! 前缀超过 cap={cap}, 停止", flush=True)
            break
    # 去重
    best = {}
    for m, k in found:
        if m not in best or best[m] > k:
            best[m] = k
    arr = sorted(best.items(), key=lambda kv: -bin(kv[0]).count("1"))
    return arr, time.time() - t0, len(C)

def random_hunt(n, need, K, trials=200000, seed=1):
    """随机 + 结构化采样：clause = 2 atoms（每个 atom = 1~2 个字面量）"""
    random.seed(seed)
    N, odd = parity_mask(n)
    atoms = atom_table(n, 2)
    am = list(atoms)
    cl = sorted(clause_table(n, atoms))
    best = 0
    for _ in range(trials):
        k = random.randint(1, K)
        m = (1 << N) - 1
        for _ in range(k):
            m &= random.choice(cl)
            if m == 0:
                break
        if m and (m & ~odd) == 0:
            best = max(best, bin(m).count("1"))
    return best

if __name__ == "__main__":
    for n in [int(x) for x in sys.argv[1:]]:
        need = 2 ** (n // 2) + 1
        print(f"n={n}: 找 |term| >= {need}（2^floor(n/2)+1 = {need}）", flush=True)
        arr, dt, ncl = find_terms(n, need, K=int(os.environ.get("K", "4")))
        if arr:
            print(f"n={n}: 找到 {len(arr)} 个 term, 最大 size = {bin(arr[0][0]).count('1')}, 最小 k = {arr[0][1]}  ({dt:.1f}s, clauses={ncl})")
            for m, k in arr[:5]:
                print(f"    size={bin(m).count('1')} k={k} mask={m}")
        else:
            print(f"n={n}: 没找到 |term| >= {need}（k<= {os.environ.get('K','4')} 穷举）  ({dt:.1f}s, clauses={ncl})")
        rb = random_hunt(n, need, K=int(os.environ.get("RK", "8")), trials=int(os.environ.get("TRIALS", "100000")))
        print(f"n={n}: 随机采样(k<= {os.environ.get('RK','8')}, 10^5 次) 找到的最大 ⊆ODD term size = {rb}")
