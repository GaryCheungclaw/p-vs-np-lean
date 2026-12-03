# CARD S2-N128 · 递归栈（Savitch 抬升 (c) 的第 3 段）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`39cfdb8`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

N122 交了单层枚举循环，N126 在交纯函数递归 `evalDbl`，N127 在交逐格局空间账。
缺的是**栈**：「递归怎么变成迭代」——压帧、回溯、每帧存什么、深多少。

本卡只做**栈结构与不变式**，不做 `TM` 转移表。这是 (c) 的最后一段前置。

## 2. 任务：新建 `PvsNP/DblStack.lean`（250–400 行）

### ① 帧与栈
```lean
structure Frame where
  k : ℕ
  u : ℕ
  v : ℕ
  phase : ℕ    -- 0 = 找中点中, 1 = 已找到 w, 检查后半
  w : Option ℕ

def Stack := List Frame
def depth (s : Stack) : ℕ := s.length
```
（字段按实际需要调；要能表达「正在检查 `DblT k u v`，已经找到/没找到中点」。）

### ② 帧的位宽
```lean
def frameBits' (n : ℕ) : ℕ := …   -- 每帧要存 k/u/v/phase/w，全在 [0,n) ∪ [0,k]
theorem frameBits'_le (n k) : frameBits' n ≤ 4 * frameBits n + 8
```
（复用 `SavitchCore.frameBits`；常数按实际算。）

### ③ 深度不变式（核心）
```lean
theorem depth_le_succ {s : Stack} (inv : Inv s) : depth s ≤ _root_.k + 1
```
需要先把「不变式」写出来：栈里 `k` 严格递减、栈底是 `k`、每帧的 `u/v < n`。
**如果不变式写不干净，就只写「压一帧 `k` 减一」这条单步引理**：`push` 后 `depth + 1`、`k` 减 1。

### ④ 总位数
```lean
theorem stack_bits_le {s} (inv : Inv s) : depth s * frameBits' n ≤ (k+1) * frameBits' n
```

### ⑤ 诚实登记
文件头：只有栈结构与位账；**没有**转移表、**没有**与 `evalDbl` 的模拟等价证明（那是下一段）。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/DblStack.lean`；不改任何已存在文件（N126/N127 在写别的）
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/DblStack.lean`
- 不许 `lake build` / 全库 / `gate.sh`

## 4. 形状别信我（今天第 22 次）

我给的 `Frame` 字段很可能不够用（比如「后半检查要记住前半的结论」）。
**先把「一个理性的迭代实现需要哪些字段」自己想清楚**，字段错了就改，别被我的卡绑住。
边界：空栈、单帧、`k = 0`（`depth ≤ 1`）。

## 5. 汇报格式

1. commit + 行数
2. ① 最终的 `Frame` 字段（与我给的不同就说明为什么）
3. ② 每帧位宽与界
4. ③ 不变式原文；如果只做到单步引理，照实说
5. ④ 总位数定理
6. lean 退出码 + 边界自检
7. 一句话：(c) 还差什么
