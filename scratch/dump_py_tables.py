#!/usr/bin/env python3
"""导出 indep306.py 的 I(p) / C(p,q) 表（复用其函数，不跑 SA）。
   注意：I 计的是「有序」对数（A 定义：SxS 中 d4∈{1,2} 的有序对），
   而 Lean f4tab 计「无序」对数 ⇒ 期望 I(p) == 2*f4tab(p)。"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep306 as M

M_, pc, Aarr = M.build_tables()
I, C, by_size = M.compute_I_C(Aarr, pc)

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "py_tables.txt"), "w") as f:
    f.write("== I (p : 0..16) ==\n")
    for p in range(17):
        f.write(f"I {p} = {I[p]}\n")
    f.write("== C (p q : 0..16) ==\n")
    for p in range(17):
        for q in range(17):
            f.write(f"C {p} {q} = {C[p][q]}\n")
print("wrote py_tables.txt")
