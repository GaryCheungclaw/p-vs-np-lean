# CARD L7f · V3 原生键匹配机 `matchScanTM`（q、a 放状态，真流水线版）

## 0. 接卡
- 目录 `~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`，先 `git log --oneline -3`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`，缺 olean 用 `lake build PvsNP.xxx`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜只 `git add` 自己文件（严禁 `git commit -a`）
- 🔴 每证完立刻验证 + commit；**15 分钟硬时限，到点必停**
- 新文件 `PvsNP/MatchScanTM.lean`

## 1. 为什么重做（两条硬理由）
1. `matchKeyTM k q a` 把 `q,a` 烘进 δ（编译期常量），真实运行时 `q,a` 是**带子上的值** ⇒ 进不了流水线（`DESIGN_STEP_TM.md` §2）
2. `LiftToV3`（`8cb6566`）证明：奇偶打包与 V3 位块语义**冲突**（`markL ↦ sep`、`data 0 ↦ b 0`），提升机只能闭环自用 ⇒ 必须 **V3 原生重写**

## 2. 任务（250–350 行）

```lean
-- q, a 作为机器参数但只用于「期望值」不行；真版要把值放进状态：
def matchScanTM (k : ℕ) : TM (Fin (2^(2*k) + 2)) (Option V3Sym)
```
状态语义：`⟨n, _⟩` 的 `n < 4^k` 时编码 `(q, a)`（`q = n / 2^k`，`a = n % 2^k`）；
`4^k` = accept（命中），`4^k+1` = reject。

行为：
- 起点：读头在表项首格（`sep` 或 `cell`）
- 依次读取五项中的第 1 块（q）与第 2 块（a），**低位在前，左走 Horner**
- 与状态里的 `(q,a)` 比：全等 ⇒ `4^k` accept；不等 ⇒ 拒绝（或「跳到下一项」信号，二选一写清）
- 带子一字不改
- 头注声明位序与 `k` 上界假设（`k ≥ 1`、`2^(2k)` 有限）

### 2.1 定理
1. `matchScan_accept`：项值 = 状态值 ⇒ 步数精确、accept
2. `matchScan_reject_q` / `_reject_a`
3. `matchScan_tape_eq`
4. `matchScan_wf`
5. `decide` 小测：**k=2、q=1、a=2**（都非回文），命中；改 a 一位 ⇒ 拒

### 2.2 禁止
不引新 axiom；不用 `native_decide`；状态里不许 `List`

## 3. 判据
单文件 `lake env lean` + `lake build PvsNP.MatchScanTM` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom / native_decide；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 报告（≤ 18 行）
状态编码方式、步数、两台比对分离的写法、commit、行数、EXIT、公理表、卡点。
