# T28 · 把 T26 的前缀缺口反例升到 `hsem` 层（`sliceLang jWalk q` + 设备）

**一句话结论：`hsem` 该换掉的义务是 `hflip`（及其去翻转版 `FlipAccept` / `ResidualObligation`）——
它不是「目标难」，而是「把 `OtmAccept` 的前缀封闭性当成了目标的性质」；应改成
「按长度分级的内层机」或「只对前缀封闭目标声明」，否则 `hsem_of_device` 在 `jWalk` 这类目标上永不可用。**

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（`#print axioms` 全绿）；
本文件不改任何已存在 `.lean`。新文件：`PvsNP/HsemCounter.lean`（470 行）。

## 1. 算清 `sliceLang jWalk q`（q = X*X）

`PvsNP.HsemCounter.sliceLang_jWalk_two`：

```
sliceLang jWalk (X*X) = {x : List Bool | 2 ≤ x.length}
```

逐字：

- 长度 `0`、`1` 的 `x` **不属于**；
- 长度 `≥ 2` 的 `x` **属于**（取长度 `|x|²` 的全 `true` 证书即可）。

桥（都证死）：

| 件 | 内容 |
|---|---|
| `walk_run_lt` | `k < m` 时第 `k` 步：状态 `0`、头在非 blank 格、右侧还剩 `m-k-1` 格（`replicate` 全 `1`） |
| `walk_run_at` | 走满 `m` 步：头落在第一个 blank，状态仍 `0` |
| `walk_run_succ` | 第 `m+1` 步：读 blank → `accept = 1` |
| `walk_accept_of_two_le` | `2 ≤ m` ⇒ 时间 `m*m` 内已接受并驻点 |
| `walk_state_zero_of_le_one` | `|y| ≤ 1` ⇒ `|y|² = 0 或 1` 步后状态还是 `0` |
| `walk_orun_eq` / `walk_orun_all` | `orun` 与 `run` 状态同步（`walkTM` 从不查询、从不拒绝、缓冲恒空） |
| `otmAccept_walk_iff` | **`OtmAccept jWalk y ↔ 2 ≤ |y|`**（完整判据，不是只给一侧） |

机制复核：时间界 `p.eval |y| = |y|²` 依赖证书长度 ⇒ `[true]`（界 `1`，需 `2` 步）假、`[true,true]`（界 `4`，需 `3` 步）真。

## 2. 设备机（对该语言正确）

`PvsNP.HsemCounter.twoTM : TM (Fin 4) (Fin 3)`：状态 `0/1` 数格子、`2` 接受、`3` 拒绝；
`inp true = 1`、`inp false = 2`、blank `0`；读两格就接受，读到 blank 就拒绝。

- `two_accept_iff`：`(twoTM.run (|x|+1) (twoTM.init x)).state = accept ↔ 2 ≤ |x|`；
- `hsem_jWalk_two`：**`HSem jWalk (X*X) twoTM (fun x => |x| + 1)`** —— 也就是说
  **`hsem` 的结论在 `jWalk` 上为真**，而且是一台 4 状态、多项式（线性）时间的机器判的。

## 3. `hsem_counter`：装配义务空转，**属「义务不可满足」而非「设备不存在」**

`PvsNP.HsemCounter.hsem_counter` 同时给了三件事：

1. **【义务不可满足】** `∀ k K (M) (T) (Qb) [DecidableEq Qb] (B) (bb)`,
   `¬ (DeviceLayer M T B (X*X) bb ∧ HFlip B jWalk)`。
   证法：`DeviceLayer` 第一件就是 `∀ m, InnerOK B m (bb m)`，于是
   `flipAccept_of_hflip hD.1 hH : FlipAccept B jWalk`，与 T26 的
   `flipAccept_needs_prefix_gap` 直接矛盾。
2. **【整包更空】** `¬ ResidualObligation jWalk` —— 连「去掉符号翻转、只留全的补判定器」
   的那条也没有（同一句话，不需要 `InnerOK`）。
3. **【结论仍真】** `HSem jWalk (X*X) twoTM (fun x => |x|+1)`（见 §2）。

所以：**不是设备造不出**（§2 就造了一台判定同一语言的机器），
**也不是目标太难**（`HSem` 本身真），而是 **`hflip` 这套义务在 `jWalk` 上无解** ——
它要求一台内层机 `B` 在 `homeAt` 形状上与 `OtmAccept j` 逐点互补，
这隐含 `OtmAccept j`（非空前缀上）前缀封闭（T25 的 `flipAccept_otmAccept_prefix_closed`），
而 `jWalk` 的 `OtmAccept` 恰好不前缀封闭（T26）。⇒ `hsem_of_device` 对 `jWalk` 永不可用。

## 4. 结论：`hsem` 该换哪条义务

替换 `hflip`（含 `FlipAccept` / `ResidualObligation` 这几种等价写法），三选一：

- **(a) 加前提**：`hflip` 只对**前缀封闭**的 `j` 声明（`PrefixClosed j` 作为额外假设）；
  这样义务可满足，但覆盖面缩水，且 `jWalk` 类目标仍被排除。
- **(b) 按长度分级**（推荐）：把「一台 `B` 管所有长度」改成
  `∀ m, ∃ B_m (bb_m), InnerOK B_m m (bb_m) ∧ ∀ s, |s| = m → (B_m 跑到 accept ↔ ¬ OtmAccept j s)`；
  去掉了「同一台 `B` 跨长度 + `homeAt` 形状」带来的前缀压力（缺口正来自跨长度的前缀关系）。
- **(c) 干脆绕开内层机**：设备层直接要求模拟 `EnumSem`（`∃ y, |y| = q.eval|x| ∧ OtmAccept j y`），
  不引入补判定器 `B`；这在 `jWalk` 上可满足（§2 的 `twoTM` 就是这种设备），
  代价是 `hsem_of_device` 里「链 + 环」的装配要被替换成「直接判定器」。

判断：**(b) 最贴近原意**（保留「内层机 = 证书判定器」的语义，只放开跨长度的强制性）；
`DeviceLayer` 那一半不需要动（它的缺口是机器工程，与本反例无关）。

## 5. 剩余（本棒没碰）

T26 自报的 ②「前缀封闭 ⇒ 有机器」仍未证。它对 (a) 路线有用，对 (b)/(c) 不是必需。
