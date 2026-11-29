# T40 · 把「首格族」推广到「固定有限前缀类」`s.take k = p`

**文件**：`PvsNP/PrefixClassK.lean`（608 行，新增；不改任何已存在 `.lean`）
**判据**：零 sorry/admit；`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`
（`zc_home` 甚至零公理）。验证只跑 `lake env lean PvsNP/PrefixClassK.lean`（EXIT=0）。

## 0. 一句话

T36（`PrefixSuff.lean`）的充分性有两类：首格族（`headClassTM`，读 1 格）与长度阈值族
（`twoStepTM`，靠宽度撞死拒绝）。T40 把第一类推广成**固定有限前缀类**：

```
¬ OtmAccept j = {s | p 是 s 的前缀}         （p 是固定列表，k = p.length）
```

机器 `kPrefixTM p`：右走核对前 `k` 个符号（逐格比较 `if a = b`），
- 全中 ⇒ **原路左走回来**，带子逐字还原，`homeAt accept s` 出口 ⇒ 接受；
- 任一格不符（或输入先用完、撞到空白格 `none`）⇒ 进 `inl 1`（reject）**驻点** ⇒ 拒绝。

这台机器**不需要**宽度撞死来拒绝（比 T36 的第二类更省），
也不违反 T36 的宽度障碍：它只读**固定有限前缀**，从不尝试跑通用模拟。

## 1. 状态设计（为什么能写成纯结构递归）

```
KState := Sum (Fin 2) (ℕ × List (Option Bool))
  inl 0            = accept
  inl 1            = reject（驻点）
  inr (i, rest)    = 位置 i，剩余待核对 rest
                     rest = [] 时退化成「还要左走 i 步回家」，i = 0 时下一步接受
```

`δ` 对 `rest` 做**结构递归**（`[] / b :: rest'`），再对 `rest'` 分 `[] / _ :: _`
——这一步区分「匹配到最后一个符号（原地转回程）」和「还能右走」。
所以整条轨迹能按 ``rest`` 的归纳证明，不需要下标算术以外的任何技巧。

**拉链形**：`zc q l T = ⟨q, l, T.headD none, T.tail⟩`，把「头 + 右边」并成 `T`。
好处：右走一步在带子末尾（`T = []`）也保持同一形状（头变 `blank = none`），
所以 `step_right` 一条引理通吃边界；而 `homeAt q s = zc q [none] (s.map some)` 逐字成立。

## 2. 轨迹三段的定理

| 段 | 定理 | 内容 |
|---|---|---|
| 扫描 | `scan_run` | `rest ≠ []`、带子以 `rest` 开头 ⇒ `rest.length` 步后停在 `rest` 末元素，左边攒下 `rest.dropLast.reverse` |
| 回程 | `walk_run` | 位置 `j`、左侧 `mid ++ l` ⇒ `mid.length` 步左走后位置 `j - mid.length`，带子 `mid.reverse ++ 原带子` |
| 接受 | `accept_step_run` | 位置 0 上一步就是 `homeAt accept` |

拼起来 `reach_of_take_eq`：`s.take k = p` ⇒ **`2k` 步**逐字回到 `homeAt accept s`。

反方向 `not_reach_of_mismatch`：扫描期每一刻状态都是 `inr`（`scan_traj`），
`pre.length + 1` 步后进 `inl 1`（`scan_reject`）并驻点（`run_of_halted`），
两者都不是 `inl 0`，而出口状态是 `inl 0` ⇒ 永不相等。

**主定理**

```
kPrefixTM_reach_iff (p s) :
  (∃ t, run t (homeAt start s) = homeAt accept s)  ↔  s.take p.length = p
```

未命中的结构由 `mismatch_structure` 给出（纯 `List Bool` 归纳）：
要么某一位不同（`p = pre ++ b :: rest`、`s = pre ++ c :: X`、`b ≠ c`），
要么 `s` 在 `p` 之前用完（`s = pre`、`p = pre ++ b :: rest`）——第二种撞到空白格
`none ≠ some b`，正好是同一个「头格符号 ≠ 期望」条件（`mismatch_structure_some` 把它翻成
`Option Bool` 版，直接喂 `not_reach_of_mismatch`）。

## 3. 剩余义务这一格（T30 那一格）在前缀类上闭合

```
PrefixOf p s        := ∃ y, s = p ++ y        （显式存在形，不用 Mathlib 的 <+:）
prefixOf_iff_take   : PrefixOf p s ↔ s.take p.length = p
flipAccept_kPrefixTM : (∀ s, ¬OtmAccept j s ↔ PrefixOf p s) → FlipAccept (kPrefixTM p) j
residualMachine_of_kPrefix        : 同上 → ResidualMachine j
prefixClosed_of_prefixOf          : 同类目标上 PrefixClosed j（真命题，非空假设）
residual_iff_prefixClosed_of_kPrefix : ResidualMachine j ↔ PrefixClosed j
```

所以 T30 的开放格在**整个固定前缀类**上不再开放（T36 只在首格族/长度阈值族上闭合）。

## 4. `k = 1` 与 T36 一致（说明是真推广，不是换题）

```
headClass_is_kPrefix_one (b s) :
  kPrefixTM [b] 能回家  ↔  headClassTM (fun a => decide (a = some b)) 能回家
flipAccept_kPrefix_one (b) :
  FlipAccept (kPrefixTM [b]) j ↔ FlipAccept (headClassTM (fun a => decide (a = some b))) j
```

## 5. 还剩什么（诚实的边界）

1. **仍不是全称**：`PrefixClosed j → ResidualMachine j` 依旧只在「固定有限前缀类」上成立。
   T36 的机制说明（宽度守恒 ⇒ 读不到输入末尾）照样适用：本文件只是把
   「能读的那一类」从 1 格扩到 `k` 格，**没有**越过「读不到末尾」这道墙。
2. **可数化**：任意可数并/交的有限前缀类没做；每个 `p` 一台机器，没做「一族机器」。
3. **长度阈值族的推广**（`{|s| ≥ m}`、`{|s| mod m = r}` 等）与本文件正交，没做。
4. `prefixClosed_of_prefixOf` 需要 `OtmAccept` 与 `¬PrefixOf` 逐点相等（这是该类目标的
   定义性假设，不是新公理）。
