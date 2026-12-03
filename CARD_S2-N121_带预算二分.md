# CARD S2-N121 · 带预算的二分谓词（Savitch 抬升的第 (b) 件）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`da0ed8e`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

N116 已机检确认：Savitch 抬升现在差三件具体东西（a 格局编码、**b 带时间的二分**、c 递归枚举中点的真机）。

现有 `SavitchCore.Dbl adj k u v` 只记「可达」，**丢掉步数**：它说「长度 ≤ 2^k 的游走」，
但 `DblBdd` 版本只给存在性，不给预算。Savitch 的机器要判「**≤ 2^k 步**内到达」，所以需要一个
带预算的谓词，并证明它与 `WalkLen` 精确对上。

本卡只做 (b)。不做 (a)、(c)。

必读（只读，不改）：
- `PvsNP/SavitchCore.lean`：`Reachable`、`WalkLen`、`Dbl`、`DblBdd`、`reachable_iff_doubling`
- `PvsNP/NondetTM.lean`：`NRun`、`NAccepts`、`cfgAdj`、`AcceptVertex`、`naccepts_iff_reachable`

## 2. 任务：新建 `PvsNP/SavitchBudget.lean`（300–480 行）

### ① 带预算的二分谓词
```lean
/-- `DblT adj k u v`：存在一条长度 **≤ 2^k** 的游走从 `u` 到 `v`。 -/
def DblT (adj : ℕ → List ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v ∨ v ∈ adj u
  | k + 1, u, v => ∃ w, DblT adj k u w ∧ DblT adj k w v
```
（如果这样定义与「≤ 2^k」不等价——比如它只覆盖「恰 `2^k` 或 0」——就改成**带剩余预算**的版本
`DblT adj k budget u v`，以能证通为准。这是本卡最容易错的地方。）

### ② 与 `WalkLen` 精确对应（核心）
```lean
theorem dblT_iff_walkLen_le (adj) (k u v) :
    DblT adj k u v ↔ ∃ L ≤ 2 ^ k, WalkLen adj u v L
```
双向都要证。**如果只能证一个方向，照实说**并给反例。

### ③ 与 `NRun` 接上
```lean
theorem naccepts_within_budget (M : NTM Q Γ) (enc dec) … (t : ℕ) :
    M.NAccepts x t ↔ ∃ v, DblT (cfgAdj M enc dec) (Nat.log2 (t+1) + 1) (enc (M.init x)) v ∧ AcceptVertex M dec v
```
（形状按实际写；`2^k ≥ t + 1` 的算术你要自己补一条小引理。）

### ④ 单调性（后面算空间要用）
```lean
theorem dblT_mono (h : k ≤ k') : DblT adj k u v → DblT adj k' u v
```

### ⑤ 诚实登记
文件头写：本文件只做「带预算的谓词 + 对应」，**不含**那台真机（(c)），**不含**空间逐格局账。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SavitchBudget.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件（N117/N119/N120 在写/核别的文件）
- 只跑 `~/.elan/bin/lake env lean PvsNP/SavitchBudget.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- 引理名 `#check` 现查

## 4. 形状别信我（今天第 17 次）

边界：`k = 0`（`DblT 0` 只能走到邻居或自己）、`u = v`（长度 0 的游走算不算可达）、
`adj u = []`（孤立点）、`2^0 = 1`。
**特别小心**：我上面写的递归定义很可能是错的（`k+1` 层用两个 `k` 层拼，最长是 `2^(k+1)`，
但「≤」还是「恰」需要你自己算清楚）。先在 `/tmp` 用小图穷举验证，再写正文。

## 5. 汇报格式

1. commit + 行数
2. ① 的最终定义（如果改了我的，说明为什么）
3. ② 的双向都证了没有；只证一个方向的，反例是什么
4. ③ 实际签名
5. ④ 单调性
6. lean 退出码 + 四个边界自检
7. 一句话：(c) 那台真机还剩多少活（按你的判断）
