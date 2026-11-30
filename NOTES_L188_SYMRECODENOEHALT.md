# L188 · `symRecode_noEarlyHalt`（装配完成，零 sorry）

新文件 `PvsNP/SymRecodeNoEarlyHalt.lean`（只新增，没改任何已存在 `.lean`）。

## 交付

```lean
theorem symRecode_noEarlyHalt (w) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    ∀ i < 12 * w + 4,
      ((symRecode w).run i ⟨(5*w,0), l, phi true, <symRecode_run 同一入口带>⟩).state ≠ (0,9)
```

即：`symRecode` 在 `12w+4` 步以内**任何时刻**都不进停机态 `(0,9)`；
`(0,9)` 只在 **第 `12w+4` 步整**出现（`i < 12w+4` 不含它）。

入口带与 `UnivSymRecode.symRecode_run` **逐字一致**（`D/S₁/Pd/Z` 四段 + 邻格 `a`），
所以这条可以直接当 `symRecode_run` 的中间态补充，不用改写入口。

* 公理检查：`[propext, Classical.choice, Quot.sound]`（`#print axioms` 实测）。
* 零 `sorry` / `admit`；gate：`lake env lean PvsNP/SymRecodeNoEarlyHalt.lean` → `EXIT=0`。

## 装配结构（7 段，照 L184 NOTES §B 施工图）

先证 7 条**边界配置链**（`hC1 … hC7`，全部照抄 `symRecode_run` 的 `run_add` 拆法与
`hleft3/hright5` 洗法，只是把终点换成中间态），再对 `i` 做区间 `by_cases`，
每段 `rw` 到段首边界配置 + 套 `MulVarTapeAlign` §4 的计数引理，最后 `pair_ne_nine`。

| 段 | 边界 | 步数 | 套的引理 | 态 |
|---|---|---|---|---|
| 1 | `C0` | `5w` | `walkR_state` (tag 0) | `(5w-i, 0)` |
| 2 | `5w+1` | 1 | `stepRead` | `(4w, 2+v)` |
| 3 | `9w+1` | `4w` | `walkL_state` (tag `2+v`) | `(4w-j, 2+v)` |
| 4 | `9w+2` | 1 | `stepFieldStart` | `(w, 21+v)` |
| 5a | `9w+2+(v+1)` | `v+1` | `writeOnes_state` (tag `21+v-j`) | `(w-j, 21+v-j)` |
| 5b | `10w+2` | `w-v-1` | `writeZeros_state` (tag 20) | `(w-j, 20)` |
| 6 | `10w+3` | 1 | `stepWriteDone` | `(2w, 11)` |
| 7 | `12w+3` | `2w` | `walkL11_state` (tag 11) | `(2w-j, 11)` |

中间用 `set v/D/S₁/Pd/Z/K1/C0` 把长列表缩成简写，`hDlen/hSlen/hPdlen/hZlen/hK1len` 记长度，
写相接缝处用 `S₁.drop v = y :: F2` 切开（和 `writeField_run` 完全同款）。

## 这一轮踩到的坑（下轮别再踩）

1. **`set v : ℕ := symIdx a` 让 `v` 变成 local definition** → `2 + v` 与 `2 + symIdx a`
   **deffeq**，所以「`rw [show 2 + symIdx a = 2 + v]`」会报 **`No goals to be solved`**
   （上一步 `rw [stepRead]` 已经 rfl 收掉目标）。这类同义改写一律删掉。
2. **`walkL_state` / `walkL11_state` 的 `j ≤ k.length+1` 前提**：`k.length` 在 omega 眼里是
   **不透明原子**（没有 `simp` 先拆），必须**单独先证** `hK3len : |k3|+1 = 4w` /
   `hK7len : |k7|+1 = 2w` 摆进上下文，再让后面的 `(by omega)` 用；否则 omega 举反例
   （报 `f := ↑(List.take v S₁).length`, `g := w-(v+2)` 那些）。
   rw 里也顺手用 `show 4*w = |k3|+1 from hK3len.symm`，比 inline `simp; omega` 稳。
3. `MulVarTapeAlign.olean` 本轮**又缺**（只有 `UniversalSymRecode.olean`），已按 L184 的办法
   `lake env lean -o .lake/build/lib/lean/PvsNP/MulVarTapeAlign.olean PvsNP/MulVarTapeAlign.lean`
   从**未改动源**重刷（只动构建产物）。`SliceFamilyHof.olean` / `SliceFamilyMv.olean` 本轮在。

## 状态/账目说明

* 本文件**只交 `noEarlyHalt`**：机器本体已有 `symRecode_run`（终点整机），不重复交 run 引理；
  `symRecode_ent6b` 那层也已存在，故不再加 `ent6b` 版 noEarlyHalt（要的话一行 `simpa` 就行，
  这里故意不加，避免和已存在定理撞名/撞内容）。
* 仍然成立的旧坑（L184 NOTES 已记）：`MvSpec` 的步数上界 `κ(a+1)(b+1)²` 与 `mvTM` 实机不符，
  与本文件无关，**没有**在这里去伪造。
