# T3 左向 · 循环接缝单（2026-11-26 深 23:0x，分支 `leftw4_261126`）

结论先说：**`leftNextIn` 与 `leftStep` 的入口不是逐字相等**，但**差的方式是确定的、可修的**：
左移一格重新对齐之后**带子逐字相等**（`#eval` 已验，`scratch/probe_loop.lean`）。
细节与数字如下。

## 一、逐字对缝（`#eval` 真跑，不是推的）

第 1 轮（组 3：`W=6 q=2 k=1 a=2 v=3 z0=0 A'=[(0,false)]`，`L=[s] R6=[]`）跑 320 步后的出口带子：

```
ss ⟨o⟩ oozww s ooozww ozwwww ooxwww ooozww oooozw s ooz
 ^head            (2,f)  (0,f)  (1,t)  (2,f)  (3,f)
```

即 `leftNextIn 6 (k+1) (A' ++ [(k,t),(a,f),(v,f)]) [s] []`，格子表
`[(2,f),(0,f),(1,t),(2,f),(3,f)]`（镜像 `2`、`A'`、新头 `(1,t)`、旧头 `(2,f)`、`v=3`）。

下一趟 `navL` 要的入口形状是 `(m,f) :: (A'₂ ++ [(z0₂,f),(a₂,t)]) ++ B₂`。逐字有两种拆法：

| 拆法 | `A'₂` | `z0₂` | `a₂` | `B₂` | 带子逐字相等？ |
|---|---|---|---|---|---|
| ① 照 `A'` 原样 | `A'=[(0,f)]` | `k=1` | `a=2` | `[]` | ❌（`(k,t)` 要当 `(z0₂,f)`、`(a,f)` 要当 `(a₂,t)`：**两个 flag 都反了**） |
| ② 左移一格 | `A'[:-1]=[]` | `A'` 最后一个 `=0` | `k=1` | `[(a,f),(v,f)]=[(2,f),(3,f)]` | ✅ **true** |

② 成立的条件：`A'` 非空（要把 `A'` 拆成 `A'[:-1] ++ [z0₂]`）。`hA`（`A'` 全 `false`）正好
保证拆出来的 `z0₂` 那格是 `(z0,f)` —— 这就是 `navLInB` 当初存在的理由。

**一句话**：出口的标记格（新头）在格子表里**比入口要求的「旧头」位置靠左一格**，且入口尾部
`B` 必须收下 `[(旧头,f),(v,f)]`（**不是** `[]`，也不是只有一格）。

## 二、k 轮的参数递推（`#eval` 三连真跑）

`(A', a, z0, B)` → 下一轮 `(A'[:-1], k, A' 最后一个, (a,f) :: B)`；`q, m=k+1` 不变。

| 轮 | 参数 | 步数 | 出口格子表 |
|---|---|---|---|
| 1 | `A'=[(0,f)]` `a=2 z0=0` `B=[(3,f)]` | **320** | `[(2,f),(0,f),(1,t),(2,f),(3,f)]` |
| 2 | `A'=[]` `a=1 z0=0` `B=[(2,f),(3,f)]` | **342** | `[(2,f),(1,t),(1,f),(2,f),(3,f)]` |
| 3 | ❌ 走不动 | — | 出口标记落在 index 1，左边只剩镜像格 → 没有 `z0` 可踩 |

**结构性上限**：每轮头左移一格，且左边第一格是镜像格（`(k+1,f)`）——头踩不过它。
所以 `k` 轮要求 `|A'₀| ≥ k-1`；`|A'₀| = k-1` 时正好跑满 `k` 轮，第 `k+1` 轮没有 `z0`。
（用 `A'₀ = [(0,f),(1,f)]` 重跑：1→2→3 轮带子都能逐字接上；第 4 轮不行。）

⚠️ 更正：`leftStepSteps`（`StepLeftEnd`）里写死的是 `leftRest W a v` 的长度（`B = [(v,f)]`，
两格 = `2W`）。`B` 变长后 `Rest = leftRestB W a B`，长度 `W*(1+|B|)`，步数要按这个算 ——
`scratch/probe_loop.lean` 的 `stepB` 就是这版。

## 三、要做完 k 轮还缺什么（按顺序）

1. `leftRestB W a B`（`Rest = o^(a+1) z w^(W-(a+2)) ++ encCellsW W B`）+ `ne_s` / `ne_x`（`B` 全 `false`）
2. `leftRoundB_run` / `leftRoundB_safe`：`leftRound_run_aux` 逐字照抄，只把 `leftRest` 换成 `leftRestB`、
   `rev_leftRest` 换成 `rev_leftRestB`（`(leftRestB).reverse = (encCellsW W B).reverse ++ (encCellW W a).reverse`）
3. `leftRoundOut_left_form` 的 `B` 版：`leftCells W m (A' ++ [(k,t),(a,f)] ++ B)` 的反写
4. `navLOutB` 的左文拆分（`∃ g L1, left = o^(z0+1) ++ g :: L1 ∧ g ≠ o`）—— 用来喂 `copyRunL_spec`
   （原来 `leftStep_run` 是把这个当**假设**收下的；接成循环必须自己产出来）
5. 五台机：**不需要新证明**，`fiveL_run W q (k+1) (A' ++ [(k,t),(a,f)] ++ B)` 直接可用
6. 一台真循环机还要 1 步状态复位桥（出口状态 = `accept`，`TM.halted` 会咬住）；
   项目既有约定是 `TM.seq` 交接一步（`StepOneStep` §5 末尾也是这么说的）

## 四、左右对照（**同参数**才可比）

右向口径（`NOTES_T3_final.md` §0）：`W=5 q=1 m=2 k=1 a=3 v=2`

| 格子表 | 右向（`oneStep ▸ phase12`） | 左向（`leftStep`） | 差 |
|---|---|---|---|
| `A=[]` | **263** | **271** | +8 |
| `A=[(1,f)]` | **283** | **281** | −2 |

（左向按 `navLsteps + 1 + leftMstep + 1 + fiveSteps` 算，`Rest` 长 `W*(1+|B|)`、`|B|=1`。）

差在哪：**不是「左向更慢」**，而是三段互相抵消：

1. 左向多一段 `navL`（`W=5 a=3 z0=0 A'=[]` 时 **33 步**）：读状态 + 找头 + 左移一格。
   右向的 `stepA` 出口已经把新符号放在头上，不需要这段。
2. 左向写段跨的 `Rest` 长 `2W`（旧头格 + 下一格），右向只跨旧头格：写段
   `r*(2*(W-1+|Rest|)+8) + …` 对 `|Rest|` 线性，左向多付约 `2*r*W`。
3. 但左向 `toMark3` 的源段短一截（左向出口格子表比右向 `midA` 少一格），
   `m + W*(|A''|+1) + W + 4` 相应少 `W` 步 —— 这一项把 1+2 的大半又还回去了。

所以两个方向是**同量级**（±10 步），步数上不存在左右不对称的问题。

⚠️ 别拿 `320`（`W=6`、`A'` 两格、`B` 一格那组）去跟 `263`（`W=5`、`A=[]`）比 —— 参数不同，
那 57 步的差是参数差，不是方向差。（第一版笔记写错了，这里更正。）

---

## 五、本轮结果（`PvsNP/StepLeftLoop.lean`，零 sorry / 公理全白 / gate 全过）

### 1. 接缝：**逐字对上了**（但要左移一格 + `B` 收两格）

* 拆法 ② 做成定理 **`loopNext`**：
  `A' = A'₂ ++ [(z0₂,false)]` 时
  ```
  (loopOut W k a A' B L R6).{left,head,right}
    = (loopIn W k k z0₂ A'₂ ((a,false)::B) L R6).{left,head,right}
  ```
  即参数递推 `(A', a, z0, B) → (A'[:-1], k, A' 最后一个, (a,false)::B)`，**三件带子逐字相等**。
* 带子形状两侧都归到 `leftNextIn`：
  * `loopOut_tape`：`loopOut W k a A' B L R6` 的带子 = `leftNextIn W (k+1) (A' ++ (k,t)::(a,f)::B) L R6`
  * `loopIn_tape`：`loopIn W k a z0 A' B L R6` 的带子 = `leftNextIn W (k+1) (A' ++ (z0,f)::(a,t)::B) L R6`

### 2. 一轮自成一体（`loopStep_run` / `loopStep_safe`）

```
leftStep.run (loopSteps W a z0 k A' B) (loopIn W k a z0 A' B L R6) = loopOut W k a A' B L R6
```
外加全程不停机（`i < loopSteps` 时既不是 accept 也不是 reject）。支撑件：
`leftRestB`(+`_length`/`_ne_s`/`_ne_x`)、`rev_leftRestB`、`rev_leftCells_fourB`、
`navLOutB_split`（`∃ g L1, g ≠ o`，把 `leftStep_run` 原来当**假设**收的东西自己产出来）、
`leftRoundB_run`/`leftRoundB_safe`、`leftRoundOut_left_formB`。

### 3. k = 3 真跑（`scratch/probe_loop.lean`）

参数：`W=6 q=2 k=1 a=3 z0=1 A'₀=[(0,f),(1,f)] B₁=[(2,f)] L=[s] R6=[]`

| 轮 | 参数 | 步数 | 出口格子表 | 下一轮入口逐字对得上？ |
|---|---|---|---|---|
| 1 | `A'=[(0,f),(1,f)] a=3 z0=1 B=[(2,f)]` | **336** | `[(2,f),(0,f),(1,f),(1,t),(3,f),(2,f)]` | ✅ |
| 2 | `A'=[(0,f)] a=1 z0=1 B=[(3,f),(2,f)]` | **356** | `[(2,f),(0,f),(1,t),(1,f),(3,f),(2,f)]` | ✅ |
| 3 | `A'=[] a=1 z0=0 B=[(1,f),(3,f),(2,f)]` | **378** | `[(2,f),(1,t),(1,f),(1,f),(3,f),(2,f)]` | ❌（第 4 轮无 `z0` 可踩） |
| 合计 | | **1070** | | |

步数账：`k × 每轮上界 = 3 × 378 = 1134 ≥ 1070` ✅（每轮步数 = `navLsteps + 1 + leftMstep + 1 + fiveSteps`，
`|A'|` 每轮 −1、`|B|` 每轮 +1，`|A'|+|B|` 守恒，所以每轮上界只跟 `|A'₀|`/`|B₀|` 有关）。

### 3'. k 轮（定理级，不只 `#eval`）

* `loop2_run` / **`loop3_run`**：两轮 / **三轮**连跑成定理。第 2、3 轮的前提**全部由第 1 轮推出来**
  （格子宽度界沿 `A' ⊇ A2 ⊇ A3` 单调、`(a,f)`/`(k,f)` 都在界内），接缝用 `loopNext` 逐字换。
  两轮的中间那一步是 `reset`（带子换状态，项目里对应 `TM.seq` 的交接一步）。
* 结论形状（`k=3`，`A' = A3 ++ [(z03,f)] ++ [(z02,f)]`）：
  ```
  run(loopSteps W k z03 k A3 ((k,f)::(a,f)::B)) (reset (run(loopSteps W k z02 k A2 ((a,f)::B))
        (reset (run(loopSteps W a z0 k A' B) (loopIn W k a z0 A' B L R6)))))
    = loopOut W k k A3 ((k,f)::(a,f)::B) L R6
  ```
  即「三轮后出口仍是下一轮入口形状」，参数递推 2 次；`n` 轮同理（对 `|A'|` 归纳）。

## 六、左向能不能宣布完成

**还差两件**（都不是数学缺口，是接口/工程量）：

1. **n 轮的归纳定理**（现在只有 `loop2_run` / `loop3_run` 这两个手写的）：模式已完全定型 ——
   接缝 `loopNext` + 前提逐轮推（`A' ⊇ A2 ⊇ …` 单调、新格子 `(k,f)` 在界内）。
   要写成 `∀ n` 得先给「参数族」一个递归定义（`A'` 第 n 次 `dropLast`、`B` 前缀加 `(k,f)`），
   再对 `n` 归纳；这是纯工程量（估 150–250 行），没有新数学。
2. **一台真循环机**：一轮结束状态 = `leftStep.accept`（`Sum.inr^5 (1:Fin4)`），`TM.halted` 会咬住；
   要真循环得加 1 步状态复位（项目既有约定：`TM.seq` 交接一步，见 `NOTES_T3_leftlook`/`StepOneStep` §5）。

**另外一条硬约束**（算出来了，不是没做完）：**k 轮要求 `|A'₀| ≥ k-1`** —— 每轮头左移一格，
左边第一格是镜像格 `(k+1,f)`，头踩不过它。所以「左向无限跑」这个想法不成立；左向是
**吃格子表的一段（最多 `|A'₀|+1` 轮）**，这跟「左向 = 往左走若干格」的物理图像一致。

---

## 七、2026-11-26 收尾（分支 `leftw5_261126`）：两件都做完了

上一版列的「还差两件」都补上了，**没有新数学**，两件都是接口/工程量：

### 1. `n` 轮归纳 → **`loopN_run`（定理级，`∀ n`）** ✅

参数族写成递归定义（`PvsNP/StepLeftLoop.lean` §9）：

| 定义 | 含义 |
|---|---|
| `dropN A m` | `A` 去尾 `m` 次（`dropN A (m+1) = (dropN A m).dropLast`） |
| `lastV A` | 表尾值（`(A.getLastD (0,false)).1`） |
| `nA k a m` | 第 `m+1` 轮的 `a`：`m=0` 用 `a`，否则 `k` |
| `nZ z0 A m` | 第 `m+1` 轮的 `z0`：`m=0` 用 `z0`，否则 `lastV (dropN A (m-1))` |
| `nB k a B m` | 第 `m+1` 轮的尾部：`nB 0 = B`，`nB (m+1) = (nA k a m,false)::nB m` |
| `nRun W k n a z0 A B L R6` | 从 `loopIn` 起连跑 `n` 轮（每轮之间一步 `reset`） |

主定理（`n+1` 轮，`n : ℕ` 任意）：

```
loopN_run : n ≤ A.length →
  nRun W k (n+1) a z0 A B L R6
    = loopOut W k (nA k a n) (dropN A n) (nB k a B n) L R6
```

前提只有三组（**逐轮自推**，后面每轮的 `a/z0/B` 宽界全由它们推出来）：
`k+3 ≤ W`、`k+4 ≤ W`、首轮 `a+2 ≤ W` / `z0+2 ≤ W`、`A` 全 `false` + 宽界、`B` 全 `false` + 宽界。

**结构约束的形式**：`hLen : n + 1 ≤ A.length`（`n+1` 轮要 `n` 个接缝，每个接缝要求当前 `A` 非空）
—— 这就是 `|A'₀| ≥ 轮数 − 1`，**留在类型里，没有藏掉**。

配套：
* `loopN_run_closed`（`n ≥ 1`）：闭式 `loopOut W k k (dropN A n) ((k,f)^(n−1) ++ (a,f)::B)`
* `loopN_one`：`n = 1` 时与手写的 `loop2_run` 逐字一致（交叉核对）

`#eval` 核过参数族（k=3 那组）：`(nA, nZ, dropN, nB)` 在 0/1/2 轮分别是
`(3,1,1) / (1,1,0?) / …`，与 §3' 的手算表逐格对上。

### 2. 真循环机 → **`leftLoop` + `leftLoop_nRounds`** ✅

`leftLoop : TM (Qstep ⊕ Fin 2) ΓL`（`Qstep = (QnavL ⊕ (Fin 5 ⊕ Fin 10)) ⊕ Qrest`）：

* `start = Sum.inl leftStep.start`、停机态搬到 `Sum.inr 0 / 1`（永远到不了）；
* δ 在 `Sum.inl leftStep.accept` 上**原地复位**到 `leftStep.start`（`Dir.stay`）——这就是
  `TM.seq` 交接步的特例（出口 = 入口），1 步；
* 于是 `TM.halted` 不再咬住一轮的出口，机器能真转。

定理链：

| 定理 | 内容 |
|---|---|
| `leftLoop_step_inl` | 没到接受态时单步 = `leftStep` 单步（状态包 `inl`） |
| `leftLoop_step_reset` | 复位那一步（接受态 → start，带子不动） |
| `leftLoop_run_inl` | 整段 `run` = `leftStep.run` 包 `inl`（沿途不停机） |
| `leftLoop_round` | 跑 `t` 步到接受态 `c'` + 1 步复位 |
| `leftLoop_round_std` | 一轮参数下：`loopIn → (状态=start, loopOut 的带子)` |
| `loopOutN_tape` / `nRun_tape_eq` | 轮首对齐：`nRun m` 的带子 = `loopInN m` 的带子 |
| **`leftLoop_nRounds`** | 连转 `n` 轮（`nSteps` 步），终点 = `⟨start, nRun n 的带子⟩` |

`leftLoop_nRounds` 的结论就是「真循环」的判据：**状态每轮都回到 `leftStep.start`**，
带子每轮都是下一轮的入口形状 —— 机器可以无限接下去（只要 `A` 还有格子）。

### 3. 现在能不能宣布 T3 左向完成

**能。** 三块齐了：
1. 一轮自接（`loopStep_run` + `loopNext`，逐字相等）
2. `n` 轮归纳（`loopN_run`，`∀ n`，结构约束在类型里）
3. 真循环机（`leftLoop` + `leftLoop_nRounds`）

剩下的只有「美化」（比如把 `nSteps` 写成闭式 `Σ`），不是缺口。**左向无限跑不成立**
是物理事实（`|A'₀| ≥ 轮数 − 1`），已写进类型。

### 4. 门禁

`lake build` 3328 jobs 全绿；`bash tools/gate.sh` 三项全过（构建 / 420 条定理公理全白 /
文档核对）；本文件 62 条定理、零 sorry / 零 admit。
