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

## 四、左右对照（右向 `oneStep ▸ phase12` = 263 步）

| | 段 | 步数 |
|---|---|---|
| 右向 `oneStep` | `stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0` | **263** |
| 左向 `leftStep` | `navL ▸ munchRun ▸ copyRun ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0` | **320**（组 3 参数） |

差 57 步，差在两处，不是「左向更慢」这么笼统：

1. **左向多一段 `navL`**：右向的 `stepA` 出口已经把新符号写好、头停在源段，左向要先 `navL`
   （读状态 + 找头 + 左移一格）把「新头格」定位出来。`navLsteps W a z0 A'` 在组 3 是
   `(W+1)+1+((W*(|A'|+2)+(a+1))+2)+1+(a+(W-(z0+2))+3)` = 7+1+21+1+9 = 39 步。
2. **写段跨的 `Rest` 长**：左向 `Rest = leftRest W a v` 长 `2W`（旧头格 + 下一格），右向写段的
   `Rest` 只跨旧头格 —— 写段步数 `r*(2*(W-1+|Rest|)+8) + ...` 随 `|Rest|` 线性涨。
3. 其余四台机（`toMark3/rearm/slotWriteS/slotNavX/toSlot0`）两边**同一台机器、同一步数**。
