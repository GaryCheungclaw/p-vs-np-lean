# L266 · 解码段交付 + 模拟段入口

文件：`PvsNP/CollapseInlineDecode.lean`（新，**未改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/CollapseInlineDecode.lean` → **EXIT=0，0 error**
公理：**只有 `propext` / `Quot.sound`**（11 条定理全查过 `#print axioms`；**没有 `Classical.choice`**
—— 解码器是**可计算函数**，不需要选择公理，这点比 `NOTES_L262` §1 里「Prop 层唯一性」的方案更强）

## 1. 交付清单（逐条对应任务 1/2）

| # | 定理 | 内容 | 对应任务 |
|---|---|---|---|
| 1 | `parseUnary_split` | `parseUnary u = some (n,r) → u = unary n ++ r`（解析器**无损**）| 解码基础 |
| 2 | `parseUnary_consume` | 同前提 ⇒ `u.length = r.length + n + 1`（**消费闭式**：一元段恰吃 `n+1` 个符号）| ② 步数/工作量 |
| 3 | **`decodeQuery`** | `List Bool → Option (List Bool × ℕ × List Bool)`：读 `unary |z|`、取 `|z|` 位、读 `unary S`、余下为尾。**单趟、可计算** | ① 定义解码 |
| 4 | **`decodeQuery_codeQuery`** | `decodeQuery (codeQuery s z S) = some (z, S, codeTail s)`（左逆） | ① 良定义 |
| 5 | **`decodeQuery_split`** | 成功解码 ⇒ `w = unary z.length ++ z ++ unary S ++ t`，且**长度字段必规范**（推导里 `hn : n = z.length`）| ② 结构闭式 |
| 6 | **`decodeQuery_codeQuery_iff`** | `w = codeQuery s z S ↔ decodeQuery w = some (z, S, codeTail s)`（**精确刻画像**）| ① 单射/良定义 |
| 7 | **`decodeQuery_inj`** | 两串解出同一三元组 ⇒ 串相同（**解码单射**）| ① 单射 |
| 8 | `decodeQuery_budget_le` | `S + 1 ≤ |w|` | ③ 不变式 |
| 9 | `decodeQuery_input_le` | `2 * (|z| + 1) ≤ |w|` | ③ 不变式 |
| 10 | `decodeQuery_degree_le` | `s.d + 1 ≤ |w|`（机器次数界**从串里可读**）| ③ 不变式 |
| 11 | `codeTail_ne_nil` / `decodeQuery_tail_indep` / `decodeQuery_det` | 尾非空 / 尾与 `z,S` 无关（**代码只依赖 `s`**）/ 解码唯一 | ③ 不变式 |

复用（未重造）：`CodeBits.parseUnary`、`parseUnary_unary`、`unary`、`unary_length`、
`codeQuery`、`codeQuery_length`、`codeQuery_budget_lt_length`、`codeQuery_inj`、
`List.take_left/drop_left/take_of_length_le/length_take_of_le`。

## 2. 一个真结论（任务第 3 条：原本担心是假命题，结果是真且更强）

**「`decodeQuery w = some (z,S,t)` 不需要额外长度/规范检查就能断言 `w = codeQuery s z S`（当 `t = codeTail s`）。」**

看似会出事的情形——长度字段带 padding（`w = unary (|z|+1) ++ z ++ …` 解出 `(|z|, S, t)`）——**不存在**：
解码用 `take n`；若 `n > |z|` 则 `z.length = |take n r| = min n |r| ≠ n` 与 `z = take n r` 矛盾。
所以 `n` **必等于** `z.length`（`decodeQuery_split` 内部的 `hn`）。于是解码器**无损 + 规范**，
像只用「尾 `= codeTail s`」一句话判定（`decodeQuery_codeQuery_iff`）。
⇒ 解码段**不需要** `Classical.choice`、不需要「猜编号」，也不用先枚举机器。

## 3. 模拟段的精确入口形状（第二棒直接照这个写）

第一段的输出接口是三元组 `(z, S, tail)`，其中 `tail = codeTail s` 一句钉死机器（`decodeQuery_codeQuery_iff`），
于是第二段只需证明**一台机器 `U : TM (Fin k') (Fin m')` 在两相（解码相 + 模拟相）合起来**满足：

```
-- 入口：只需要这三个（全部由本文件免费给出）
--   w = codeQuery s z S          （由 h : decodeQuery w = some (z, S, codeTail s) + decodeQuery_codeQuery_iff）
--   S + 1 ≤ |w|                  （decodeQuery_budget_le）
--   |z| + 1 ≤ |w|, s.d + 1 ≤ |w|（decodeQuery_input_le / decodeQuery_degree_le）
--   tail 只依赖 s，与 z,S 无关    （decodeQuery_tail_indep）
theorem simPhase_spec
    (k' m' : ℕ)
    (Simulate : ∀ (s : SpaceDecider) (z : List Bool) (S : ℕ),
        -- 输入：带上已摆好 z、预算已摆好 S、代码已摆好 codeTail s 的格局
        Cfg (Fin k') (Fin m') →
        -- 输出：接受/拒绝 与「不误接受」
        Prop) :
    (* 要证的形状 = `InlineSimSpec k' m' U d` 的第 1、2 条 *)
    ...
```

具体说，第二棒必须交出**一台机**（不是两个函数的拼接，因为 `InlineSimSpec` 的步界
`|w|^d + d` 是**同一台机**同一个 `t` 上的界）：

1. **解码相**：把 `decodeQuery` 抬成 `TM (Fin k') (Fin m')`，步数 `≤ c₁·|w| + c₁`。
   建议直接照 `parseUnary` 的三步走：扫 `1` 数个数的同时把 `|z|` 记在第二条带上
   （避免「回头走 `|z|` 格」这一步——那是唯一会把步数抬到 `|w|²` 的地方；
   若必须回头，用 `codeQuery_input_le` 得 `|z| ≤ |w|`，两步合计仍是 `O(|w|²)`，`d` 取够大即可）。
2. **模拟相**：从 `NOTES_L258` §4 的骨架抄「布局一步」，把 `InterpB*` / `UniversalStep6*`
   的无限状态骨架压到 `Fin`：**状态只需 `(phase, q, 头位置相对量)`**，因为 `S + 1 ≤ |w|`
   ⇒ 模拟空间 `O(S·(k+m)) ≤ O(|w|·|w|)` ⇒ 取 `d ≥ 3` 足够。
   `configCount k m S` 步的上界用 `acceptsInSpace` 的定义直接给（`simTM` 那种「只读输入吐值」的
   机器**不行**，`NOTES_L262` 已判死）。
3. **装配**：`codeQuerySim_of_inline`（`PvsNP/CollapseCodeQuerySim.lean`）**逐字**接上，不用 `≤ₚ` 归约。

**多项式次数核算（给第二棒直接用）**：
`|w| ≥ S+1`、`≥ 2(|z|+1)`、`≥ s.d+1`（本文件三条不变式），模拟相每一步的格局最多
`k'·m'·(S+2)·(|z|+2)` 个，全部 `≤ |w|³` 量级 ⇒ `d := d_dec + d_sim` 取
`d_dec = 2`（回头版解码）、`d_sim = 3` 起，合起来 `d = 5` 有富余。
`sim_space_bound`（L258）已把 `a + c·S ≤ (a+c)(|w|+1)` 算好，直接引。

## 4. 还没做的（诚实标注）

- **解码相没抬成真 TM**：`decodeQuery` 目前是 `List Bool → Option …` 的**可计算函数**，
  语义侧（切分正确、规范、单射）全证完；把它变成 `TM (Fin k') (Fin m')` 并给步数 `c·|w|+c`
  是模拟段第 1 步的活（第一段的**机器侧**）。这也正是 `InlineSimSpec` 步界要求「同一台机」的硬约束。
- `codeTail` 的**逆**（尾 → `SpaceDecider`）没做：`CodeCodec` 里没有整表单射
  （`tableList` 只做了 `getElem`），要重建 `TM.ofData` 得先补 `tableList` 的单射/往返。
  本段用 `codeQuery_inj` 绕开了它（判等尾 `= codeTail s` 用 Prop 层唯一性，不需要构造逆）。
- 没动 `UniversalSim.UniversalSpaceSimFin`（仍是 `Prop`，未证明），也没碰 `simTM`。

## 5. 下一棒建议

第二棒优先做「解码相 TM 化 + 步数 `c₁·|w|+c₁`」——它不依赖任何未完成的模拟零件，
单独可 gate；做完后模拟相只剩「布局一步压到 `Fin`」这一件老活。
