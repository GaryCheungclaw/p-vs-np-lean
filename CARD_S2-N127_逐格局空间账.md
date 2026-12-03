# CARD S2-N127 · 逐格局空间账（`space` 随时间线性长）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`41a15f1`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

`NondetTM.lean` 有 `NStep`/`NRun`，`CfgCode.lean` 有 `Cfg.space`（若 N125 已落盘）与编码界。
缺的是：**跑 `t` 步之后，带子最多占多少格**。没有它，「在空间 `s` 内运行」这句话就落不了地。

## 2. 任务：新建 `PvsNP/SpaceGrowth.lean`（200–350 行）

### ① 空间定义（若别处已有，复用不改）
```lean
def Cfg.space (c : Cfg Q Γ) : ℕ := c.left.length + c.right.length + 1
```
（若 `SpaceAccounting.lean` 已定义，**import 它并复用**，不许重复定义同一名字造成歧义。）
本卡若与 N125 撞名：改为在 `SpaceGrowth.lean` 里只写定理，`import PvsNP.SpaceAccounting`。

### ② 单步增长（核心）
```lean
theorem space_succ_le (c) (p : Q × Γ × Dir) (h : p ∈ M.stepN c.state c.head) :
    (M.move p.1 c.left p.2.1 c.right p.2.2).space ≤ c.space + 1
```
**必须精确**：写头格在中间、左右都有内容、带子为空等等都要过。若某方向其实**不增长**，就写更紧的版本并说明。

### ③ 累积
```lean
theorem space_le_init_add_steps (c) (h : c ∈ M.NRun t (M.init x)) :
    c.space ≤ (M.init x).space + t
```
（`NRun` 是列表，`∈` 要逐层拆；中间可能需要「所有配置都满足 `space ≤ 初值 + 步数`」的更强不变式。）

### ④ 与时间预算接上
```lean
theorem space_le_of_budget (h : c ∈ M.NRun (2^k) (M.init x)) :
    c.space ≤ (M.init x).space + 2^k
```
即：**步数 ≤ 2^k ⇒ 空间 ≤ |x| + 1 + 2^k**。这句是 Savitch「时间换空间」的另一半账。

### ⑤ 诚实登记
文件头写：这是**带子格数**的界；不是**工作带**空间（Savitch 的输出机只用 `O(log² n)` 工作带，
那是另一台机器的事，本文件不含）。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/SpaceGrowth.lean`（若需复用 N125 的 `Cfg.space` 就 import，**不许重定义同名**）
- 不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/SpaceGrowth.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- `NRun` 是 `List`，`mem_flatMap` 之类引理名 `#check` 现查

## 4. 形状别信我（今天第 21 次）

边界：`t = 0`（`space ≤ init.space`，等号）、空输入 `x = []`（`init.space = 1`）、
`stepN` 返回空（死路，`NRun 1` 为空列表，③ 的 `h` 不可满足⇒ 定理真空成立，要说明）、
左端越界（`move` 补 `blank`）。

## 5. 汇报格式

1. commit + 行数
2. ① `Cfg.space` 定义在哪（复用还是新写）
3. ② 的精确增长（≤ +1 还是更松/更紧）
4. ③④ 的实际签名
5. lean 退出码 + 四个边界自检
6. 一句话：这条账够不够撑「空间 = |x| + O(时间)」
