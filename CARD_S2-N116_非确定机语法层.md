# CARD S2-N116 · 非确定性机器的语法层（Savitch 抬升的前置）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`81f52a5`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

N111 已机检确认：**库里没有任何非确定性机器模型**（`git grep -ni "nondetermin"` → 0 行）。
所以 Savitch 只能做到图论核心版（`SavitchCore.lean`，500 行，已交），抬升回 PSPACE 卡在「没有 NTM 的语法层」。

本卡做**语法层**这一块。不声称 Savitch，不声称 PSPACE。

必读（只读，不改）：
- `PvsNP/TM.lean`（或 `Machine.lean`，用 `grep -rn "structure TM" PvsNP/` 找）：`TM`、`Cfg`、`step`、`run`、`halted`
- `PvsNP/SavitchCore.lean`：`Reachable`、`Dbl`、`DblBdd`、`reachable_iff_doubling_bdd`
- `PvsNP/Complexity.lean`：`DecidesInTime`、`PolyTimeDecides`、`Language`

## 2. 任务：新建 `PvsNP/NondetTM.lean`（350–550 行）

### ① 语法
```lean
/-- 非确定性转移：每个 (状态, 符号) 给一组可能的后继（0 个 = 死路）。 -/
structure NTM (Q Γ : Type) where
  stepN : Q → Γ → List (Q × Γ × Dir)      -- 名字按实际风格，别硬套
  start : Q
  accept : Q
```
并定义：
- `NStep M c : List (Cfg Q Γ)`（一步的全部后继）
- `NRun M t c`：走 `t` 步后可达的**格局集合**（用 `Finset` 或 `List` + `Nodup`）
- `NAccepts M x t : Prop`：存在一条长度 ≤ `t` 的路径到达接受态
- 与确定性对齐：`det_as_ntm : TM Q Γ → NTM Q Γ`，并机检 `det_as_ntm` 的 `NAccepts` 与 `TM.run` 一致

### ② 图编码（接 N111）
```lean
-- 把「格局图」变成 N111 的邻接函数
def cfgAdj (M : NTM Q Γ) (enc : Cfg Q Γ → ℕ) (dec : ℕ → Option (Cfg Q Γ)) : ℕ → List ℕ

theorem naccepts_iff_reachable :
    NAccepts M x t ↔ ∃ v, Reachable (cfgAdj …) (enc c₀) v ∧ acceptsState v
```
（形状按实际能证的写；`enc`/`dec` 作为参数，不做哥德尔编码——那是另一件 500 行的活，本卡**不做**）

### ③ 有限性前提（N111 已经给了 `DblBdd`）
```lean
theorem naccepts_bounded_by_states (h : 格局数 ≤ n) … :
    NAccepts M x t ↔ DblBdd (cfgAdj …) n (Nat.log2 n + 1) …
```
证不出就照实降级成「前提 + 说明」，**不许编**。

### ④ 诚实登记（文件头必须写）
- 本文件只有**语法层**，不含 Savitch 的空间模拟
- 不含哥德尔编码（`enc`/`dec` 是参数）
- 因此**不能**用它声称 `NP ⊆ PSPACE`

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/NondetTM.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件（N112/N113/N115 正在写别的文件）
- 只跑 `~/.elan/bin/lake env lean PvsNP/NondetTM.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 收尾跑 `python3 tools/check_docs.py`，只保证自己文件 0 条

## 4. 形状别信我（今天第 14 次）

边界：`t = 0`（只能到起点）、死路（后继为空 ⇒ 集合空）、`accept = start`、确定性机当 NTM 用时路径唯一。
另外 `Finset` 与 `List` 二选一时，**优先选能让 `#print axioms` 干净的那个**（`Finset` 常带 `Quot.sound`，可接受）。

## 5. 汇报格式

1. commit + 行数
2. ① 的 `NTM` 结构与 `NAccepts` 逐字签名
3. ① 的 `det_as_ntm` 一致性定理
4. ② `naccepts_iff_reachable` 实际形状（与卡不同要标）
5. ③ 证成 / 降级成前提
6. lean 退出码 + 四个边界自检
7. 一句话：Savitch 抬升现在**还差什么**（按你的实际发现写，别抄我的）
