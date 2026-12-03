# CARD S2-N122 · 中点枚举循环（Savitch 抬升的第 (c) 件的第 1 段）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`c4bbc57`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

Savitch 抬升三件：(a) 格局编码（N117 在做）、(b) 带预算二分（**N121 已完成**，`DblT` 与 `WalkLen` 双向对上）、(c) 真机。

(c) 拆两段，本卡只做**第一段**：

> 给定「第 k-1 层的判定器」（抽象成一个 oracle/参数函数），写一个**枚举 `w < n` 的循环**，
> 实现 `∃ w, DblT(k-1,u,w) ∧ DblT(k-1,w,v)`，并证明：
> ① 循环正确（找到 ⇔ 存在）；② 循环本身的空间只要 `O(log n)`（一个 `w` 计数器）。

递归栈留给下一段，本卡**不做**。

必读（只读，不改）：
- `PvsNP/SavitchCore.lean`：`Dbl`、`doublingSpace`、`frameBits`
- `PvsNP/SavitchBudget.lean`：`DblT`、`dblT_iff_walkWithin`、`dblT_mono`、`dblT_refl`
- `PvsNP/NondetTM.lean`：`cfgAdj`、`AcceptVertex`

## 2. 任务：新建 `PvsNP/DblLoop.lean`（300–450 行）

### ① 纯函数版（先做，最稳）
```lean
/-- 用给定的「第 k-1 层判定器」扫 `0..n-1`，找中点。 -/
def findMid (n : ℕ) (test : ℕ → Bool) : Option ℕ :=
  (List.range n).find? test

theorem findMid_spec (n) (test) :
    findMid n test = some w → w < n ∧ test w = true
theorem findMid_none_iff (n) (test) :
    findMid n test = none ↔ ∀ w < n, test w = false
theorem findMid_exists_iff (n) (test) :
    (∃ w, findMid n test = some w) ↔ ∃ w < n, test w = true
```
（`test` 的具体形状：`fun w => decide (DblT adj (k-1) u w) && decide (DblT adj (k-1) w v)`
——`Bool` 化要你处理，`decide` 需要 `Decidable`，`DblT` 是可判的（有限搜索），先证 `Decidable` 实例。）

### ② 循环的空间账
```lean
/-- 循环只需要一个 `w` 计数器（`log₂ n` 位）+ 固定控制位。 -/
def loopSpace (n : ℕ) : ℕ := Nat.log2 n + 1 + 3
theorem loopSpace_le (n) : loopSpace n ≤ Nat.log2 n + 4
```
要求：这个界必须是**真的**（循环体内不存 `u`/`v`/`k`，它们从栈帧读，属下一段）。如果做不到，照实说并解释为什么。

### ③ 与 `DblT` 接上
```lean
theorem dblT_succ_iff_findMid (adj) (n) (hbound : ∀ a b, b ∈ adj a → b < n) (k u v) :
    DblT adj (k+1) u v ↔ (findMid n (fun w => …) ).isSome
```
（`hbound` 用来说明中点不用超出 `n`。）

### ④ 诚实登记
文件头写：本文件只有**循环**，没有递归栈、没有真 `TM` 转移表、没有逐格局空间账；
`loopSpace` 只是循环层的位账。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/DblLoop.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件（N117/N119/N120 在写/核别的文件）
- 只跑 `~/.elan/bin/lake env lean PvsNP/DblLoop.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- `List.find?` / `List.range` / `Decidable` 的引理名一律 `#check` 现查

## 4. 形状别信我（今天第 18 次）

边界：`n = 0`（空循环，`findMid` 必 `none`）、`n = 1`、`k = 0`（`DblT 0` 没有中点，别把 `k+1` 的定理误用到 `k=0`）、
`test` 恒 `false`（`none`）。

## 5. 汇报格式

1. commit + 行数
2. ① 的 `findMid` 与三条 spec 的实际签名
3. `Decidable (DblT …)` 怎么做的
4. ② `loopSpace` 精确式 + 界；没做到就说明为什么
5. ③ 的实际签名
6. lean 退出码 + 四个边界自检
7. 一句话：(c) 还剩多少
