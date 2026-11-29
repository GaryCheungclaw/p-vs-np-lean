# NOTES_L32 — 复带方案判定：单带 `CleanHaltsB_O` 覆盖不了 `P^A`；最小放宽 = 行为式缓冲 + 空间参数

文件：`PvsNP/CleanVerifierTwoTape.lean`（565 行，`lake env lean` **EXIT=0**，零 sorry）。

## 0. 交付清单（逐条对表）

| 任务条目 | 交付 | 定理（机检） |
|---|---|---|
| 1. 先判定「可满足 / 不可满足」 | **不可满足**（三条独立障碍，全部机检） | `space_all` / `no_far_visit`（空间）、`buf_nil_step` / `clean_exit_pinned` / `clean_exit_buf_before_nil`（缓冲）、`sloppyM_not_clean`、`cleanWrap_wipeM_not_clean`（两台反例机） |
| 2. 若可满足 → `twoTapeCtor` | 不适用（判定是不可满足） | — |
| 3. 若不可满足 → 放宽接口的最小形式 | 选**第 3 条**，但方向修正：「弱形式 = 出口带子随 `B`」**不够 `loopOTM`**（§4 机检），真正最小的是 `TapeRestoresBuf`（行为式：带子复原 + **停机时缓冲 `[]`**）+ 空间参数 `s` | `TapeRestoresBuf`、`cleanCtor_clean'`、`cleanCtor_clean_of_hwr`、`CleanHaltsB_sp`、`cleanHaltsB_sp_iff` |
| 非空 / 严格性 | 新接口覆盖 L30 类之外的机器 | `stashAskM_tapeRestoresBuf` + `stashAskM_wr_ne_none` + `stashAskM_clean` |
| 4. 对 `loopOTM` 接口的影响 | `CleanHaltsB_O` **不用改**；要覆盖更大的类必须换模型（第二条带 + 空间计费），四个空间结论要重推 | `loopTM_handoff_accept` / `loopTM_counter_blank_overflow` |

公理：`#print axioms` 全部只有 `propext` / `Quot.sound`（`space_all` / `cleanHaltsB_sp_iff`
额外带 `Classical.choice`，来自 `Nat.le_total` 这一处分情形；**没有 `sorryAx`，没有新公理**）。

## 1. 判定 1（最硬）：接口自己把空间封死在 `m+2` ⇒ 受保护区/第二条带在接口内不可能

`CleanHaltsB_O B A m b` 只谈「出口 = `ohomeAt · bs []`」，但出口是 `homeAt` 形，
`homeAt_space_le` 给出 `space ≤ m+2`；`ospc` 沿时间**单调不降**（`orun_ospc_le`），
出口之后冻结（`orun_of_halted`）。于是：

```lean
theorem space_all (hc : CleanHaltsB_O B A m b) (hlen : bs.length = m) (i : ℕ) :
    ospc (B.orun A i (ohomeAt B.start bs [])) ≤ m + 2
```

**对任何 `i`（不只 `i ≤ b`）**。含义：

* 「把原件搬到 `M` 够不到的地方」= 至少要在 `m+3` 格写字 ⇒ `no_far_visit` 直接矛盾。
  这不是「位移算得不够巧」，是接口的算术：能走出 `m+3` 格就**不可能**有 `CleanHaltsB_O`。
* 「第二条带换轨（两轨挤一条带）」= 带子翻倍 ⇒ 空间 `2m+O(1) > m+2` ⇒ 同样矛盾。
* 也就是说：**受保护区 / 第二条带这两种方案，在单带 `CleanHaltsB_O` 的接口里是
  「结构性不可能」，不是「还没造出来」。** 这正是 L30b 判词的机检版。

推论 `CleanHaltsB_sp B A m b s`（= `CleanHaltsB_O` + 全程空间 ≤ `s`）与 `cleanHaltsB_sp_iff`：

```lean
CleanHaltsB_sp B A m b (m + 2) ↔ CleanHaltsB_O B A m b
```

⇒ 现接口的空间**一格余量都没有**。想多要空间，必须把 `s` 显式写进接口（§4 讲代价）。

## 2. 判定 2：缓冲钉死 —— 清空 = `ask` = 决策态被冲掉

`ostep` 里缓冲只有三种命运（`ostep_buf_eq`）：停机冻结、`ask` 清零、`plain` 追加。
于是「非空 → 空」这一步**只能是 `ask`**，而 `ask` 的落点被钉在 `yes`/`no` 上、
且由 `A 缓冲` 决定（`ostep_ask`）：

```lean
theorem buf_nil_step (h : M.ostep A c = c') (hnh) (hbuf : c.buf ≠ []) (hbuf' : c'.buf = []) :
    c.cfg.state = M.ask ∧ (c'.cfg.state = M.yes ∨ c'.cfg.state = M.no)
```

搬进 `CleanHaltsB_O`（`clean_exit_pinned`）：干净出口若「最后一步清了非空缓冲」，
则出口格局**逐字**是 `ohomeAt yes bs []` 或 `ohomeAt no bs []`。再加
`clean_exit_buf_before_nil`：若 `accept`/`reject` 都不是询问落点（四个不等式），
**干净运行不可能在最后一步清缓冲 ⇒ 停机前一格缓冲必须是 `[]`**。

结论：L29/L30 说的那堵墙不是「`cleanWrap` 不够聪明」，而是**唯一的清空口会把决策态冲掉**。
`loopOTM` 正好满足四个不等式（`accept = Sum.inr 4`、`yes = Sum.inl B.yes`），
所以对 `loopOTM` 形状的机器，「残余缓冲用 ask 清、靠状态记决策」一律不成立。
L29 只在 `cleanWrap sloppyM` 上验过这一点；这里是**一般形式**，且是
`TapeRestoresBuf` 那条接口条件（§3）的真正理由。

## 3. L30 的 `hwr` 不可省；最小接口是行为式的 `TapeRestoresBuf`

`sloppyM`（L29 就有）的 `δ` 恒 `stay`、读什么写什么 ⇒ **`TapeRestores sloppyM A m 1` 成立**，
但它对任何 `b` 都不满足 `CleanHaltsB_O`（`sloppyM_not_clean`，走一般引擎
`no_clean_of_buf_ne`）。所以 `hwr ≡ none` 不是技术赘余，而是「停机时缓冲空」的
**语法代理**（过强）。真正的条件写进行为式结构体：

```lean
structure TapeRestoresBuf (M) (A) (m b) : Prop where
  restore : ∀ bs, bs.length = m → ∃ t, t ≤ b ∧ 带子复原 ∧ **buf = []** ∧ 停在 acc/rej ∧ 首次停机
```

`cleanCtor_clean'`：`TapeRestoresBuf` ⟹ `CleanHaltsB_O (cleanCtor M) A m (b+1)`（**无 `hwr`**）。
`cleanCtor_clean_of_hwr` 把 L30 的原定理作为特例重推出来（交叉验证，不重复实现）。
层次：`hwr + TapeRestores` ⊂ **`TapeRestoresBuf`** ⊂ `TapeRestores`。

**严格性见证**（避免「只是改名」的质疑）：`stashAskM` 先 `wr` 一个 `true` 再 `ask`
（所以停机时缓冲空）—— `stashAskM_wr_ne_none` 说它**不在** L30 的 `hwr` 类，
`stashAskM_clean : CleanHaltsB_O (cleanCtor stashAskM) A m 3` 说新接口照样干净化。
⇒ 新定理覆盖面**严格更宽**。

## 4. 代价 + 对 `loopOTM` 接口的影响（要不要改接口：**不要**，但要加空间参数）

`loopOTM` 消费 `CleanHaltsB_O` 的地方全在 `EnumLoopOracle.lean`（`oreInv_zero/step/all`、
`loopOTM_accepts_iff`、`loopOTM_found_halt_space`、`loopOTM_exhausted_halt_space`），
且全部**同时**用到三件事：

1. 出口 `buf = []`（交接给计数器时不带残留）；
2. 出口带子**逐字** `homeAt · bs` —— `loopTM_handoff_accept`：`δ (inl B.accept) g = (inr 1, g, stay)`，
   **带子机头原样**进计数器，计数器第一相 `inr 1` 直接读**头格**
   （`loopTM_counter_blank_overflow`：头格空白 ⇒ 立刻 `inr 2` = 本机拒绝）。
   所以「出口带子 = `B` 自己留下的带子」这个弱形式**不够**：头格一变，枚举语义就崩。
3. 全程 `ospc ≤ m+2`（`orun_ospc_le_of_final` 的三处调用点）。

由 §1，这三条**同时**成立时空间没有余量；要覆盖真正的全类 `P^A`（含抹带子/塞缓冲的），
只能：

* **换模型**：真第二条带；`ospc` 若把第二条带计入，`m+2` → `2m + O(1)`，
  `orun_ospc_le_of_final` 的三处结论与 `OracleP`/`OracleNP` 的空间预算都要按常数因子重推
  （**线性类不受损，但常数变了**，所以是「重推」而不是「换定义」）；
* 或者**保持接口**、只接受 `TapeRestoresBuf` 这一类（L30 的类 + `stashAskM` 这类
  「塞了又问」的机器）。`loopOTM` 现有证明一条都不用改。

一句话判词：**接口不用改（`CleanHaltsB_O` 原样），但「覆盖全部 `P^A`」必须换模型；
单带里能拿到的最大类是 `TapeRestoresBuf`。**

## 5. 遗留（下一步最值钱的一步）

真正要「覆盖全部 `P^A`」的下一步不是写更多单带构造器，而是**建 `OTM2`
（两条带、`ospc2` 计两条带之和）并把 `loopOTM` 抬到 `OTM2`**：

* 第二条带放候选原件 ⇒ 复带从「不可逆」变成「`O(m)` 步重写」（§2 的缓冲问题也随之消失：
  决策位写在第二条带上，跨过一次 `ask` 不丢）；
* 代价已由本文件量化：空间 `2m + O(1)`，枚举的三个空间结论按常数 2 重推。
* 这一步的工作量主要在 `OTM2` 的 `copy/rewind` 小机器（每个 `O(m)` 步），
  按本项目现有风格（`SpaceBoundTM` 的步数账）是可做的，但**不适合在 L32 里塞**。
