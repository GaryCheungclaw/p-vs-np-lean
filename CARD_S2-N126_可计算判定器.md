# CARD S2-N126 · 可计算的 Savitch 判定器（纯函数版 + 正确性 + 栈深）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`05484ab`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 背景

Savitch 抬升 (c) 现在是：N122 做中点枚举循环（`findMid`），N125 做空间算术。
缺的是**递归判定器本身**——那个 `check(k,u,v)` 函数。本卡做纯函数版，不写 TM。

## 2. 任务：新建 `PvsNP/DblEval.lean`（300–450 行）

### ① 判定器
```lean
/-- 标准 Savitch 递归：判 `DblT adj k u v`，中点只在 `[0,n)` 里找。 -/
def evalDbl (adj : ℕ → List ℕ) (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => decide (u = v ∨ v ∈ adj u)
  | k + 1, u, v => (List.range n).any (fun w => evalDbl adj n k u w && evalDbl adj n k w v)
```
（N122 的 `findMid` 若已落盘，能复用就复用；不能就自己写 `any`。）

### ② 正确性（需 `n` 足够大）
```lean
theorem evalDbl_correct (hbound : ∀ a b, b ∈ adj a → b < n) (k u v) :
    evalDbl adj n k u v = true ↔ DblT adj k u v
```
**注意**：`hbound` 的方向——`DblT` 允许走到任意顶点，`evalDbl` 只能在中点 `< n` 里搜。
反向（`DblT ⇒ evalDbl`）应该只需要 `u, v < n` 加上 `hbound`（路径上所有顶点都 `< n`，归纳可得）。
如果证不出，**照实说清卡在哪一步**，别勉强。

### ③ 栈深（这是 Savitch 的空间来源）
```lean
/-- 递归的最大深度。 -/
def evalDepth : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + evalDepth k        -- 或按实际调用结构写
theorem evalDepth_eq (k) : evalDepth k = k + 1
```
并配一句「每次递归调用只多一帧，帧内只存 `u`/`v`/`w`/`k`」的注释；
**空间的总账用 `SavitchCore.frameBits` 表达**：
```lean
theorem eval_stack_bits (n k) : evalDepth k * frameBits n ≤ (k + 1) * frameBits n
```

### ④ 时间（照实说，别吹）
```lean
theorem evalDbl_time_exp : ...   -- 若能量化调用次数就写，不能就只留注释
```
Savitch 的时间是指数的，这不是缺陷；**文件头必须写明「空间省、时间不省」**。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/DblEval.lean`；不改任何已存在文件
- 单独一次 commit；只 `git add` 自己那个文件
- 只跑 `~/.elan/bin/lake env lean PvsNP/DblEval.lean`
- 不许 `lake build` / 全库 / `gate.sh`
- `List.any` / `decide` / `Bool` 的引理名 `#check` 现查

## 4. 形状别信我（今天第 20 次）

边界：`k = 0`、`n = 0`（空搜索，`any = false`，此时 `DblT 1 u v` 应为假——除非 `u=v`？注意 `DblT (k+1)` 要求中点存在）、
`u = v`（`DblT k u u` 恒真，但 `evalDbl (k+1)` 需要找到 `w`；`w = u` 能做中点，前提 `u < n`）。
**`u ≥ n` 时反向一定失败**，所以 ② 里要不要加 `hu : u < n`、`hv : v < n`，你先算清楚。

## 5. 汇报格式

1. commit + 行数
2. ① `evalDbl` 最终定义
3. ② 双向都证了没有；没证的那向卡在哪
4. ③ 栈深定理
5. ④ 时间怎么处理的（写了什么 / 只写了注释）
6. lean 退出码 + 四个边界自检
7. 一句话：离真 TM 还差什么
