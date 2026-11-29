# E28 · `mulU_cnt` 收尾 + `cntFullMulU` 显式分段式

**日期**：2026-11-29 · **仓库**：`frontier/p-vs-np-lean` · **文件**：`PvsNP/MulUCnt.lean`（只此一个 .lean）

## 本轮结论（全绿，零 sorry/admit）

1. `cnt_finalize`（收尾 9 段，0 危险步）—— 修好两条 `rw` 失败：
   - `hmap` 的映射恒等式改成一行 `rw [rev_cons_map, hL]`（`hL : (...).length + 1 = a + b`）；
     `congr 1; simp; omega` 那条会把目标提前关掉（"No goals to be solved"）。
   - 段 8 前面补 `rw [show (replicate (b*a-1) hw).length + 1 - 1 = b*a - 1 ...]`，
     再 `rw [show b*a = (replicate (b*a-1) hw).length + 1 ...]` 方向要与目标一致
     （`cnt_rwL_map` 把 index 写成 `.length + 1`，之后按 `b*a` 匹配要先 `rw [hL]` 归一化）。
2. `mulU_cnt : cnt mulU (mulSteps a b) (roundIn a b L) = a*b`
   - 三分支：`a=0 → cnt_zero_a`；`b=0 → cnt_phase0 + phase0 + cnt_zero_b`；
     一般 → `cnt_phase0`+`phase0` → `cnt_loop_aux`（= `b*a`）+ `loop_aux` → `cnt_finalize`，末 `omega`。
3. `cntFullMulU`（**新名字，避免与 `open PadCountMulU` 带来的 `cntFull` 撞名**）：
   显式三段和 `cnt (a+2) roundIn + cnt (loopChain a b 0 b) (S a b 0) + cnt (finSteps) (S a b b)`；
   `cntFullMulU_eq : cntFullMulU a b L = a*b`（`ring`），
   `mulU_cnt_eq_cntFullMulU : cnt mulU (mulSteps a b) (roundIn a b L) = cntFullMulU a b L`。

## 公理（实测，`#print axioms`）

`mulU_cnt` / `cnt_finalize` / `cntFullMulU_eq` / `mulU_cnt_eq_cntFullMulU`
→ **[propext, Classical.choice, Quot.sound]**，无 `sorryAx`。

## 剩余（需授权）

- `PadCountMulU.cntFull`（`cntFK + streamEnd` 两段式）显式化到 `a*n`：要动已存在
  `PvsNP/PadCountMulU.lean`，按铁律未动；本节 `cntFullMulU` 只覆盖 `mulU` 单机，
  与 `cntFK` 的回填见 `NOTES_E27_MULUCNT.md §5(a)`。
