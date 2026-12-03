# CARD S2-N111 · Savitch 的可机检核心（`SliceGap` 唯一的真缺口）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`8f34e3a`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 前情（N106 已机检，不要重做）

`SliceGapFor A` 的逐字定义（`TqbfRoute.lean:130`）等价于「**每个切片语言 `oracleSliceLang A j q` 都落在 PSPACE**」（`SliceGapProbe.lean: sliceGapFor_iff_forall_slice_mem_pspace`，无条件双向）。

N106 还机检了两件事：
- **不是循环**：库里只有 `SliceGapFor ⇒ 坍缩` 这一个方向；`not_sliceGapFor_of_no_collapse` 只是它的逆否，不含反向信息
- 反向（坍缩 ⇒ SliceGap）**推不出**，因为缺两块：`RelativeDecidersInP A`、`SpaceInterp A`
- 而主格「每个 `(j,q)` 配一台 `SpaceDecider`」的语义 = **`NP^{PSPACE} ⊆ PSPACE`，即 Savitch**

**结论：整条路线剩下的唯一数学缺口是 Savitch。**

## 2. 任务：新建 `PvsNP/SavitchCore.lean`（350–500 行）

### 第一步：先侦察（不许跳过）
`grep` 确认库里**有没有**非确定性机器的模型（`NTM` / `Nondet` / 分支树 / `∃` 见证机）。
- 若**有**：直接走第二步的 TM 版
- 若**没有**（N106 初查是「没有」）：走**图论核心版**，这是本卡的主路

### 第二步：图论核心版（主路，必须做完）

Savitch 的心脏与机器模型无关，就是这个可达性引理。新建以下内容：

```lean
-- 有向图用邻接函数表示
def Reachable (adj : ℕ → List ℕ) (u v : ℕ) : Prop :=
  ∃ k : ℕ, ∃ path : List ℕ, path.length ≤ 2 ^ k ∧ …（u 出发、v 结束、逐边相连）
```

要机检的核心定理（三条，缺一不可）：

1. **二分判定正确**
   ```lean
   theorem reachable_iff_doubling :
       Reachable adj u v ↔ DoublingPred adj k u v   -- 逐字写出 DoublingPred 的定义
   ```
   `DoublingPred k u v` = 存在中点 `w` 使 `u→w` 与 `w→v` 都在 `k-1` 层成立（即经典的 `R_k = ∃w, R_{k-1}(u,w) ∧ R_{k-1}(w,v)`）

2. **层数够用**
   ```lean
   theorem reachable_iff_doubling_log (h : ∀ u, (adj u).length ≤ n) … :
       Reachable adj u v ↔ DoublingPred (Nat.log2 n + 1) u v
   ```
   （有 `n` 个顶点时，简单路径长度 ≤ `n`，所以 `2^k ≥ n` 就够；`k = log2 n + 1`）

3. **空间账**（这才是 Savitch 的内容）：给出显式的**递归求值所需栈深/记忆量**，并证明它是 `O(k · log n)`：
   ```lean
   def doublingSpace (k n : ℕ) : ℕ := …      -- 你定的精确式子
   theorem doublingSpace_bound (k n : ℕ) : doublingSpace k n ≤ 4 * (k + 1) * (Nat.log2 n + 2)
   ```
   并说明：`k = log2 n + 1` 时它是 `O((log n)^2)`，这就是 Savitch 的 `log²` 空间。

### 第三步：与仓库接上（能接就接，接不上说清）
```lean
-- 若切片语言可由「图可达性」编码，则它落在 PSPACE
theorem sliceLang_mem_pspace_of_reach_encoding :
    (∀ x, x ∈ L ↔ Reachable adj …) → L ∈ PSPACE   -- 前提按实际情况写
```
⚠️ 这一步如果你判断需要「一台真机」才能接，**照实说**，把接口写成注释和待办，不要硬凑一个假定理。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SavitchCore.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件（N107/N109/N110 正在写别的文件）
- 只跑 `~/.elan/bin/lake env lean PvsNP/SavitchCore.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 收尾跑 `python3 tools/check_docs.py`，若只剩别人的问题就在汇报里说明，不要改别人的文件

## 4. 形状别信我（今天第 11 次）

我连错十次。开工前 `/tmp` 用 `example` 试：`Reachable` 的定义在空路径 / `u = v` / `k = 0` 三个边界上对不对；`log2` 的边（`n = 0`、`n = 1`）会不会炸；`DoublingPred` 在 `k = 0` 时退化成什么。这三处必须逐条验。

## 5. 汇报格式

1. commit + 行数
2. 侦察结论：库里有没有 NTM 模型（`grep` 命令与结果原文）
3. 三条核心定理的实际签名
4. `doublingSpace` 的精确式子 + 界
5. 第三步接上了没有；没接上，缺什么（一句话）
6. lean 退出码 + 三条边界自检 + 卡点
