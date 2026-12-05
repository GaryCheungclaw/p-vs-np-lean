#!/usr/bin/env python3
"""
depth4_closure.py — **对所有 k 穷举**（不限 clause 数）判定：
    是否存在 term ⊆ ODD 且 |term| ≥ need？

原理（闭包 + 单调性，见 paper/DEPTH4_RECON.md §3）：
  term 的集合 T 恰是闭集：closure(T) := ⋂{clause C : T ⊆ C} 满足 closure(T) = T。
  闭包单调：S ⊆ T ⟹ closure(S) ⊆ closure(T)。
  于是
      ∃ 闭集 T ⊆ ODD, |T| ≥ need
    ⟺ ∃ S ⊆ ODD, |S| = need, closure(S) ⊆ ODD       （取 T 的任意 need-子集 S）
      （⟸ 取 T = closure(S)，|closure(S)| ≥ |S| = need）
  这是必要条件+充分条件都成立的等价式，所以对 S 的 DFS 是**完全**的：
  递归地加点，一旦 closure(S) ⊄ ODD 就剪枝（单调性保证所有超集都不行）。
"""
import sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from depth4_recon import atom_table, clause_table, parity_mask

def main(n, need, cap_nodes=50_000_000):
    N, odd = parity_mask(n)
    MAXATOM = int(os.environ.get('MAXATOM', '2'))
    atoms = atom_table(n, MAXATOM)
    cls = np.array(sorted(clause_table(n, atoms)), dtype=np.uint64)
    odd_pts = [p for p in range(N) if (odd >> p) & 1]
    ALL = np.uint64((1 << N) - 1)
    t0 = time.time()
    nodes = [0]
    found = []
    def closure(T):
        sel = cls[(np.uint64(T) & ~cls) == 0]
        if sel.size == 0:
            return int(ALL)
        return int(np.bitwise_and.reduce(sel))
    def dfs(start, S, cl):
        nodes[0] += 1
        if nodes[0] % 200000 == 0:
            print(f"    nodes={nodes[0]} depth={bin(S).count('1')} found={len(found)} {time.time()-t0:.0f}s", flush=True)
        if nodes[0] > cap_nodes:
            raise RuntimeError("node cap")
        if bin(S).count("1") == need:
            found.append((S, cl))
            return True
        for i in range(start, len(odd_pts)):
            p = odd_pts[i]
            S2 = S | (1 << p)
            cl2 = closure(S2)
            if (cl2 & int(~odd)) == 0:
                if dfs(i + 1, S2, cl2):
                    return True
        return False
    ok = False
    try:
        ok = dfs(0, 0, closure(0))
    except RuntimeError:
        print(f"  ! node cap {cap_nodes} hit")
    dt = time.time() - t0
    print(f"n={n} need={need}: {'POSITIVE' if ok else 'NEGATIVE'}  nodes={nodes[0]}  {dt:.1f}s", flush=True)
    if found:
        S, cl = found[0]
        print(f"   9-subset S size={bin(S).count('1')}, closure size={bin(cl).count('1')}, "
              f"closure⊆ODD={(cl & ~odd)==0}", flush=True)
        print(f"   closure mask={cl}", flush=True)
        # 给出闭包所需的 clause 数
        T = np.uint64(cl)
        sel = cls[(np.uint64(T) & ~cls) == 0]
        print(f"   包含 T 的 clause 数 = {sel.size}（= 需要的 clause 数上界）", flush=True)
    return ok

if __name__ == "__main__":
    n = int(sys.argv[1]); need = int(sys.argv[2])
    main(n, need)
