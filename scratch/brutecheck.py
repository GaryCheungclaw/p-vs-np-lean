#!/usr/bin/env python3
"""独立暴力复核（不复用 indep306 的 65536 表）：直接枚举 16 点集的
   无序 d4∈{1,2} 对数 (对 f4tab) 与 SxU 有序 d4<=1 对数 (对 U4tab)，小尺寸。"""
import sys
from itertools import combinations

def pc(x):
    return bin(x).count("1")

PTS = range(16)
# 预计算距离矩阵
D = [[pc(a ^ b) for b in PTS] for a in PTS]

maxp = int(sys.argv[1]) if len(sys.argv) > 1 else 5

# f4tab: unordered pairs in S with 1<=d<=2
print("== brute f4tab ==")
for p in range(1, maxp + 1):
    best = 0
    for S in combinations(PTS, p):
        c = 0
        for i in range(p):
            for j in range(i + 1, p):
                d = D[S[i]][S[j]]
                if 1 <= d <= 2:
                    c += 1
        best = max(best, c)
    print(f"brute f4tab {p} = {best}")

# U4tab: ordered pairs SxU with d<=1
print("== brute U4tab ==")
sets = {p: list(combinations(PTS, p)) for p in range(0, maxp + 1)}
for p in range(0, maxp + 1):
    for q in range(0, maxp + 1):
        best = 0
        for S in sets[p]:
            for U in sets[q]:
                c = sum(1 for a in S for b in U if D[a][b] <= 1)
                if c > best:
                    best = c
        print(f"brute U4tab {p} {q} = {best}")
