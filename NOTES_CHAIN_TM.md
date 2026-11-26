# NOTES · 缺口 #1 交付：外层枚举整链 + 终点空间账（`enum_261126`）

> 交付物：`PvsNP/EnumChainTM.lean`（新建，未改任何已有模块；`PvsNP.lean` 只加了一行 import）。
> 判据：`lake build` 全绿、`bash tools/gate.sh --fast` 全绿、零 sorry / 零 admit、
> 公理只有 `propext / Classical.choice / Quot.sound`（文件末尾 `#print axioms` 自证）。

## 0. 开工前的事实（先说清楚，省得重复劳动）

`EnumStrip` §9 已经把**一台机**串好了：`stripCloseTM B T = (stripTM T).seq (closeTM B)`，
`closeTM B = padBlankTM ▸ loopTM B`，而且 `stripClose_run` 那条**逐字格局 + 步数**的
定理是全条件的（不需要「之前不停机」）。所以「串成一台」不是本批的工作量。
本批真做的是：**入口（从 `TM.init` 算）** + **终点空间账**。

## 1. 交付清单（按定理名）

| 名字 | 内容 |
|---|---|
| `chainTM` | 整链短名（= `stripCloseTM`），两个停机态写成可直接认的形状 |
| `chainTM_init_eq` | **输入解析**：`(chainTM B T).init (encInput …)` = 剥段入口的逐字形状（`TM.seq_init` + `strip_init_eq` 拼出来，**不假设入口形状**） |
| `move_space_le` | `move` 在「远端各多 `p`、`q` 格空白」下走一步的格数差 ≤ `p + q`（六种方向/边界情形） |
| `padded_step_space` | 单步：`Padded` 两块带子的格数差不超过起步差 |
| `padded_space_run` | 跑 `k` 步：同上（归纳，用上一条） |
| `homeBlanks_space_cons` | 「在家 + `k` 格尾随空白」的格数 = `|候选| + k + 1` |
| `strip_exit_space` | 剥段出口那条带子的格数 = `|x|` |
| `close_init_space` | `closeTM` 理想入口的格数 = `|候选|` |
| `seqWrap_space` | 抬进右半边不改格数 |
| **`chainTM_space_le`** | **验收标准**：整链全程 `≤ 2·(|x|+1)^1`（`x = encInput …`），吃枚举段自己的终点账 `≤ m + 3` |
| `closeTM_reject_space_le` | 拒绝侧终点账：`closeTM Bacc` 全程 `≤ m + 2`（终点形状 `loopRejectCfg_space` 钉死） |
| **`chainTM_space_le_Bacc`** | **零空间假设**的整链界（「试完 ⇒ 拒绝」侧，真机 `Bacc`） |
| `homeAt_padded_homeBlanks` / `homeBlanks_rep_slack` | `homeAt` ↔ `homeBlanks … 1` 只差一格远端空白（松弛 = 1） |
| `loop_homeBlanks_found_space` | 把 `SpaceBoundTM.loopTM_found_halt_space`（`homeAt` 入口）搬到 `homeBlanks` 入口：`≤ m + 3` |
| `closeTM_loop_phase_space_le` | `closeTM` 接受侧：补空白段 `≤ m+2` + 交接 + 枚举段 `≤ m+3` |
| **`chainTM_space_le_accept`** | 接受侧整链界（吃 `hloop` / `hnoHalt` 两条枚举段汇合前提） |

## 2. 空间账怎么加的（形状，不写数字）

```
终点空间 = space(剥段出口那格带子) + 接头(不动) + 枚举段的终点账
        ≤ |x|                          + 0     + (候选长 + 3)
        ≤ 2·(|x|+1)^1                  -- 只用到 |x| ≥ 候选长，因为候选区在输入里
```

* 「候选长 ≤ `|x|`」来自 `encInput` 的形状本身（`encInput_length` + `encNats_length`），
  不是新假设；
* 第三段那半格（`homeBlanks` 比 `homeAt` 多的那格空白）由 §2 的松弛引理给出，
  不需要重证枚举循环的空间界。

## 3. 接缝：几个是真证出来的

**真证出来的（7 条）**：
1. `TM.init` → 剥段入口（`chainTM_init_eq`，两侧都是算出来的形状）；
2. 剥段 → `TM.seq` 交接（`stripClose_run` 的逐字格局，本文件直接引用）；
3. 剥段出口带子 → `closeTM` 理想入口（`Padded`，`strip_handoff_padded`）；
4. `Padded` 松弛（`padded_space_run`，六种步情形全证）；
5. `homeAt` → `homeBlanks … 1`（`homeAt_padded_homeBlanks`，松弛 = 1）；
6. 补空白段 / 枚举段 → `closeTM`（`closeTM_step_handoff` + `seq_space_run_inl/inr`）；
7. 拒绝侧终点账 → 整链（`chainTM_space_le_Bacc`，无空间假设）。

**还是假设的两条（都在接受侧，都是「枚举段自己的 run 级前提」，不是入口形状）**：
1. `hloop`：`loopTM` 从 `homeBlanks` 入口跑时全程 `≤ m + 3`。
   ⚠️ 这条**已有现成证明**（`loop_homeBlanks_found_space`，本文件），
   只差把它跟 `EnumLoopBlanks` 的「找得到 ⇒ 接受」落地定理（输出候选是 **存在**量化的
   `s'`，没带 `|s'| = 长` 这条长度账）接起来 —— 接不上的是「接受终点的候选长」，
   不是空间。
2. `hnoHalt`：枚举段在接受之前不停机。`EnumLoop` 层的 `loop_found` 带这条，
   `EnumLoopBlanks` 那版没带出来，所以本文件把它写成一条明前提。

**没有「物理上接不上」的段**。唯一没打通的是一条例行长（`|s'| = m`），
它挡的是「`hloop` 自动从 `loop_accepts_of_Bpar_reject` 推出来」，不挡空间账本身。

## 4. 步数账

* 剥段：`K₁ = (候选长 + 1) + (表段一元值之和 + 段数)` 步 —— 同时就是 `|x|`
  （`encInput_length` + `encNatsLength`）；
* 交接：`TM.seq` 常数步；
* 补空白：`2m + 2` 步（`pad_run_rep`），交接 1 步；
* 枚举：`≤ 2^m · (C·m^D)`（`loopTM_*_halt_space` 一族）。
  整条链的**逐字格局**由 `stripClose_run` 一次给全（本文件 `hT0` 用它把「终点空间」
  归结成「枚举段那趟的空间」）。

## 5. 还没做（明确留白，别说成做完）

1. 接受侧那两条前提的自动推导（见 §3 的 1、2；本质是 `|s'| = m` 这条长度账）；
2. `spaceDecider_d_of_*` 那一步的对接（那是缺口 #2/#4 的地盘：整机还没到 `Fin k / Fin 3`）；
3. 「输入是实例 `x` 而不是 `encInput m tab (0^m)`」那一层 —— 需要一个**铺带机**
   （把 `m = q.eval |x|` 算出来并铺 `1^m ++ 表 ++ 0^m`）。本文件的空间账对这个
   铺带机是**形状无关**的：只要铺带段自己的格数 ≤ `|x| + 多项式`，`padded`-松弛那套
   一字不改就能接上（`chainTM_space_le` 的 `hspace` 就是那个接口）。

---

# §6 补记（2026-11-26 晚，分支 `c3_261126`，`PvsNP/EnumCandLen.lean`）

§3 那两条**假设已经消掉**：现在 `chainTM_space_le_accept` 的 `hloop` / `hnoHalt`
都是**证出来的**，不是前提。新文件 `PvsNP/EnumCandLen.lean`（12 条定理，全登记进
`Audit.lean`；`lake build` 3314 jobs、gate 288 条公理全白、零 sorry）。

## 消法（三条，按依赖顺序）

| 名字 | 内容 |
|---|---|
| `loop_accept_cand_len` | **行长账**：`loopTM B` 停在接受态 `Sum.inr 4` 留下 `s'` ⇒ `|s'| = m`。走 `revInv_allPT` 的第 3 分支（那里现成写着 `bs.length = m`），其余三分支用机器态排除，`homeBlanks_inj` 把 `s'` 与 `bs` 认成同一个串 |
| `loop_found_blanks_nonhalt` | **抵达前不停机**：`EnumLoop.loop_found`（`homeAt` 入口）搬到 `homeBlanks … 1` 入口。靠 `homeAt_padded_homeBlanks_rep` + `padded_halted_iff`（远端多一格空白不改「何时停机」），停机时刻 `K` 逐位相同，无需重证循环 |
| `loop_accept_budget` | 合成：`∃ K ≤ 2^m·(C·m^D)`，`K` 上停机、`K` **之前**不停机、且**全程**（含越过后冻结的那段，用 `TM.run_of_halted`）`≤ m + 3` |

`chainTM_space_le_accept_found` = 拿 `loop_accept_budget` 直接喂老的
`chainTM_space_le_accept`，前提里**不再有** `hloop` / `hnoHalt`（只剩内层机那侧的
`hacc` + 见证）。

## 关键发现：§3 的 `hacc` 对真验证器是假的

老的接受侧接口要求「**每个**候选都被内层机接受」（`hacc`），但真验证器（`Bpar`：
偶候接受、奇候拒绝）不满足它 —— 所以那条定理对真机是**空的**。

真正需要的是**逐轮**口径：走过的第 `k < k₀` 轮接受、第 `k₀` 轮拒绝。新增：

| 名字 | 内容 |
|---|---|
| `AcceptRound` / `RejectRound` | 单轮数据（`homeBlanks` 形、`tail` 格空白、干净停机 ≤ `b` 步） |
| `loop_walk_accepts` | 走 `k` 轮全接受：`∃ K ≤ k(b+2m+7)`，终点 = 第 `k` 个候选起点，全程不停机（**逐轮**给数据即可） |
| `loop_found_blanks_rounds` | 前 `k₀` 轮接受 + 第 `k₀` 轮拒绝 ⇒ `∃ K ≤ k₀(b+2m+7)+b+1`，`K` 上接受停下、之前不停机 |
| `loop_accept_space_of_rounds` | 加空间账：`∀ i ≤ K`，`≤ m + tail + 1`（**用行长账**：终点 `space = \|s₀\| + tail + 1 = m+2`，再由 `run_space_le_of_final` 单调压回前面所有步） |
| **`chainTM_space_le_accept_rounds`** | 整链接受侧，**零 run 级前提**（只剩逐轮数据） |
| `Bpar_rejectRound` / `Bpar_acceptRound` | `Bpar` 的单轮数据（`Bpar_safe_blanksOne` 供 `hsafe`） |
| **`chainTM_space_le_accept_Bpar`** | 整链接受侧，真机 `Bpar` 落地：剩的前提只有**奇偶账**（第 `j` 个候选是偶候 / 见证是奇候），与空间无关 |

`homeBlanks_space_any`：`homeBlanks` 的格数 = `|候选| + k + 1`（**候选非空**；
空串时头那格不是真位、要 `+2` —— 分情况在这里踩过一次）。

## 还没做的（明确留白）

1. 奇偶账本体：`incN j (0^m) = some sj → parFrom false sj = ?` 需要「索引 ↔ 位串」
   桥（`b2n` / `testBit`），也就是 HANDOFF 里记的 T5 缺口；本文件只把它当**数据**前提。
2. `chainTM_space_le_accept_*` 的结论是 `∃ K ≤ 预算, ∀ i ≤ …+K, …`；要换成**输入长度**
   的多项式步数上限（`∀ i ≤ n^d + d`），还得再做一次「`2^m·C·m^D ≤ n^d`」的算术
   （`m ≤ n = |x|` 已有，`enumSteps` 一族里有现成的形状）。
3. 铺带机（§5 第 3 条）不变。

---

# §7 上两条留白已消（2026-11-26 晚，分支 `t5_261126`，`PvsNP/T5Arith.lean`）

新文件 `PvsNP/T5Arith.lean`（10 条定理，全登记进 `Audit.lean`，`PvsNP.lean` 加一行 import；
未改任何已有模块）。`lake build` 3318 jobs、`bash tools/gate.sh` 三项全过、零 sorry / 零 admit。

## 7.1 位串 ↔ 索引桥（`b2n` / `testBit` / `Nat.bit`）

| 名字 | 内容 |
|---|---|
| `b2n_cons` | `b2n (b::bs) = Nat.bit b (b2n bs)`（`b2n` 就是 `Nat.bit` 的 fold） |
| `b2n_testBit` | `(b2n bs).testBit i = bs.getD i false`（**逐位互逆**） |
| `b2n_testBit_get` | 有效位段内 `testBit = get` |
| `b2n_incN_zero` | `incN k (0^m) = some s ⇒ b2n s = k`（第 k 个候选的数值就是 k） |
| `cand_testBit` | 第 k 个候选的位串 = `k` 的二进制（逐位） |

## 7.2 ⚠ 一个真错：奇偶**不是** `b2n mod 2`

`Bpar` 读的是**位和**（`true` 的个数的奇偶；`parFrom` 每读一位就 xor 一次），
不是最低位。反例：`[true,true]` 的 `b2n = 3`、`3 % 2 = 1`，但位和是 2（偶）。
所以桥必须是 `popPar`（数字和的奇偶，按 `div2` 递归），不是 `b2n % 2`。

| 名字 | 内容 |
|---|---|
| `popPar` | 位和奇偶（`if n = 0 then false else xor (popPar (div2 n)) (bodd n)`） |
| `popPar_bit` | `popPar (Nat.bit b r) = xor b (popPar r)` |
| `parFrom_eq_xor_popPar` | `parFrom p s = xor p (popPar (b2n s))` |
| `parFrom_false_eq_popPar` | `parFrom false s = popPar (b2n s)` |
| **`parFrom_cand`** | **`incN k (0^m) = some s ⇒ parFrom false s = popPar k`**（奇偶账本体） |

## 7.3 奇偶前提消掉：`k₀ = 1`

`parity_forces`：`k₀` 是「前面全是偶候、自己是奇候」⇒ **`k₀ = 1`**（`popPar 0 = false`、
`popPar 1 = true`，其它下标都够不到）。这不是 bug，是 `Bpar` 这个玩具验证器的语义本来就这么窄
（§6 也写了「偶候接受 / 奇候拒绝」）；但它意味着 `Bpar` 那侧的奇偶数据**不是自由的**。

| 名字 | 内容 |
|---|---|
| **`chainTM_space_le_accept_Bpar_auto`** | `Bpar` 整链接受侧，**零奇偶前提**（`hp₀`/`hprev` 全部推出） |

## 7.4 步数预算：`n^d` 还是 `configCount`？

**任务书原文 `2^m·C·m^D ≤ n^d` 对一般 `k₀` 是假的**：`m ≤ n` 时 `2^m` 可以是 `2^n`，
比任何固定 `n^d` 都大 —— 这正是 `routeA_unavailable_for_enum_loop` 说的。两种正确形状都给了：

1. **`k₀ = 1`（奇偶消掉之后）** ⇒ 预算退化成多项式，真的能写成 `n^d`：
   `dT5 := routeBd 0 0 13 1`（数值见 `dT5_val`）、`thirteen_le_pow` /
   `six_m_add_twelve_le_pow`（`m ≤ n` 版）⇒ **`chainTM_space_le_accept_Bpar_poly`**：
   `K ≤ |x|^dT5 + dT5`。
2. **一般 `k₀`** ⇒ 塞进构型数 `configCount k K (n^dT5 + dT5)`：
   `incN_le_two_pow`（`k₀ ≤ 2^m`）、`budget_le_configCount`（`k₀(4m+9)+(2m+3) ≤ configCount`）
   ⇒ **`chainTM_space_le_accept_Bpar_configBudget`**。

## 7.5 还没做（明确留白）

1. `K` 仍是**存在量化**（结论形如 `∃ K ≤ n^d+d, ∀ i ≤ 常数 + K, …`）。要换成
   `∀ i ≤ 常数 + n^d + d` 需要「停机后空间冻结」这一步，而 `chainTM_space_le_accept`
   的接口里没把「`K` 上**确实停机**」带出来（`TM.run_of_halted` 用得上，缺的是前提）。
2. `configCount` 版的 `k` / `K`（状态数 / 字母表）还没接到整机实数（那是 T9 的 `Fin k / Fin 3`）。
3. 铺带机（§5 第 3 条）不变。

---

# §8 §7.5 的 1、2 两条已消（2026-11-26 夜，分支 `halt_261126`，`PvsNP/HaltBound.lean`）

新文件 `PvsNP/HaltBound.lean`（13 条定理，全登记进 `Audit.lean`、`PvsNP.lean` 加一行 import；
**未改任何已有模块**）。`lake build` 3320 jobs、`bash tools/gate.sh` 三项全过
（336 条定理 / 公理全在白名单 / 文档核对通过）、零 sorry / 零 admit。

## 8.1 `TM.run_of_halted` 的入口（§7.5 第 1 条的**前置**）

| 名字 | 内容 |
|---|---|
| `run_eq_of_halted_run` | `halted (run K c) → K ≤ N → run N c = run K c`（`run_add` + `run_of_halted`） |
| `halted_run` | 停机是吸收态：`halted (run K c) → K ≤ N → halted (run N c)` |
| `space_le_of_halted_run` | `halted (run K c)` + `space(run K c) ≤ B` ⇒ `∀ i ≤ N, space(run i c) ≤ B` |
| `space_le_of_halted_run_of_final` | 终点 `T` 装得下 + `K ≤ T` 上真停着 ⇒ `∀ i ≤ T, ≤ B` |

这四条是**纯机器层**的（与具体机器无关），而且**是承重的**：下面的 `K` 显式化靠它们吞掉 `K`。
注意前提 `halted (run K c)` 是**参数**，不是自己假设自己的结论 —— 具体机器上那条前提由
`loop_found_blanks_rounds` **证出来**（见 8.2）。

## 8.2 `K` 显式化（§7.5 第 1 条）

`closeTM_Bpar_run_accept`：`∃ K ≤ 8m+15`，`closeTM Bpar` 从全零候选跑到接受，且**停的那一刻**
`halted`、`state = accept`、`space ≤ m+2`。停机是**证出来的**：第 `j<1` 轮（只有 `j=0`）是偶候
→ `Bpar` 接受；第 `1` 个候选是奇候（`popPar 1 = true`）→ `Bpar` 拒绝 ⇒ `loop_found_blanks_rounds`
给 `halted` 与「停前不停机」。**没有任何「假设停机」的前提。**

`chainTM_space_le_accept_Bpar_of_N`：只要 `N ≥ 8m+15`，整链 `∀ i ≤ 常数 + N` 全程
`space ≤ 2(|x|+1)`。**结论里没有 `K`。**

`chainTM_space_le_accept_Bpar_poly_all`（§7.5 第 1 条的答复，逐字结论形状）：

```
∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2*m + 2) + 1 + (|x| ^ dT5 + dT5)),
    space(chainTM Bpar l.length ∘ run i ∘ init …) ≤ 2*(|x|+1)^1
```

即 `∃ K ≤ n^d+d, ∀ i ≤ 常数 + K` **整体换成了** `∀ i ≤ 常数 + n^d + d`：`K` 这个存在量化
消失了，`n^d+d` 直接出现在上界里。

## 8.3 `configCount` 接到整机实数（§7.5 第 2 条）

| 名字 | 内容 |
|---|---|
| `chainTM_state_card` | `Fintype.card (Fin (T+6) ⊕ (Fin 4 ⊕ (Fin 7 ⊕ Fin 6))) = T + 23` |
| `option_bool_card` | `Fintype.card (Option Bool) = 3`（`none`/`some true`/`some false`） |
| `le_configCount_self` | `k, m ≥ 1 ⇒ S ≤ configCount k m S` |
| `chainTM_space_le_accept_Bpar_configCount` | 步数允许到 `configCount (l.length+23) 3 (n^dT5+dT5)`，空间 `≤ 2(|x|+1)` |
| `chainTM_space_le_accept_Bpar_configCount_S` | 同上，空间界换成 **`n^dT5 + dT5`**（T9 的 `S`，可直接喂 `acceptsInSpace`） |
| `chainTM_run_accept_Bpar_configCount` | **跑到 `configCount (l.length+23) 3 (n^dT5+dT5)` 步就是 `accept` 态** |

`k = l.length + 23`、`m = 3` 是整机的真值（不是 `budget_le_configCount` 里那两个自由参数）。
这条路线**不走** `T5.budget_le_configCount`，而是 `8m+15 ≤ n^d+d ≤ configCount`（`K` 已在 8.2
里被钉成 `8m+15`），比 T5 那条 `k₀·(4m+9)+(2m+3)` 的口径更紧、也更贴整机。

## 8.4 仍未做（明确留白）

1. `chainTM_run_accept_Bpar_configCount` 只证了「`configCount` 步后是接受态」；接
   `acceptsInSpace` 还差一步：把整链包成 `SpaceDecider` 的 `s.d`（`S = |x|^s.d + s.d`）那层
   接口还没造，`s.M` 的字母表还得并成 `Fin 3`。
2. `8m+15` 这个停机界没优化（沿 `2m+3+K` 的交接账来的）；不影响形状，只影响常数。
3. 铺带机（§5 第 3 条）不变。

---

# §9 §8.4 第 1 条已消（2026-11-26 夜，分支 `sdinst_261126`，`PvsNP/SpaceDeciderInst.lean`）

新文件 `PvsNP/SpaceDeciderInst.lean`（`namespace PvsNP.SDInst`，12 条定理 + 1 个 `SpaceDecider`
实例）；只改了 `PvsNP.lean`（加一行 import）和 `Audit.lean`（加 `#print axioms`），**没动任何已有模块**。
`lake build` 3323 jobs、`bash tools/gate.sh` 三项全过（383 条定理 / 公理全在白名单 / 文档核对通过），
零 sorry / 零 admit。

## 9.1 字母表并成 `Fin 3`（§8.4 第 1 条的前半）

| 名字 | 内容 |
|---|---|
| `chainStateEquiv` | `(Fin (T+6) ⊕ (Fin 4 ⊕ (Fin 7 ⊕ Fin 6))) ≃ Fin (l.length+23)`：`Fintype.equivFinOfCardEq` + `HaltBound.chainTM_state_card`（**不是**自造编号） |
| `chainFinTM` | 整链的 `TM (Fin (l.length+23)) (Fin 3)`：`reindex` 换状态标签 + `mapSym (optBoolToFin (le_refl 3))` 换符号 |
| `chainFinTM_acceptsInSpaceBound` | 判定逐字不变：`acceptsInSpaceBound x S (configCount (l.length+23) 3 S)` 原样相等（`TM.acceptsInSpaceBound_reindex` + `acceptsInSpaceBound_toFin`，与 `CollapseFinal.exists_fin_form` 同一套零件） |

## 9.2 `SpaceDecider` 实例（四个字段全是真值）

`chainDecider l : SpaceDecider` = `{ k := l.length + 23, m := 3, M := chainFinTM l, d := T5.dT5 }`。
`dT5 = 16417`（`T5.dT5_val`），`m = 3`（`Option Bool`），`k` 是链机真实状态数。**没有占位**。

## 9.3 语义那一条

| 名字 | 内容 |
|---|---|
| `chainDecider_acceptsInSpace_eq` | 对**任意** `x`、`S`：`acceptsInSpace (chainDecider l).M x S = (chainTM Bpar l.length).acceptsInSpaceBound x S (configCount (l.length+23) 3 S)` |
| `chainTM_acceptsInSpaceBound_accept` | 真输入族 `encInput m tab 0^m`：`acceptsInSpaceBound … (|x|^dT5+dT5) (configCount …) = true` |
| `chainDecider_acceptsInSpace` | 同上，包装机版本：`acceptsInSpace (chainDecider l).M x (|x|^dT5+dT5) = true` |
| `Demo.demo_acceptsInSpace` | 具体实例：`m=2`、`l=[0]`、`x=[t,t,f,f,f,f]`（内核检查） |

## 9.4 一个必须说清的口径（这轮踩到的真坑）

`acceptsInSpace M x S` 的时间上限是 `configCount k m S`，而 §8.3 的
`chainTM_run_accept_Bpar_configCount` 给的是「**第 `shift + configCount` 步**是接受态」
（`shift = (m+1)+(l.sum+l.length)`，剥段 + 交接的段长）—— 两者**不是同一个时刻**，
`configCount ≥ shift + Kc` 也不是白给的。补法：

| 名字 | 内容 |
|---|---|
| `le_budget` | `n ≤ n^dT5 + dT5`（`n ≥ 1`） |
| `two_mul_le_configCount` | `2S ≤ configCount k 3 S`（`k ≥ 1`；靠 `4^S ≥ 2^S > S`） |
| `halt_within_configCount` | `shift + 1 + Kc ≤ configCount k 3 S`（`Kc ≤ 8m+15`、`S = n^dT5+dT5`） |
| `chainTM_run_accept_at_halt` | 整链在**第 `shift+Kc` 步**就停在接受态（`closeTM_Bpar_run_accept` 的 `N := Kc` 版） |
| `chainTM_run_state_configCount` | 靠停机吸收态（`HaltBound.run_eq_of_halted_run`）外推：**第 `configCount` 步**也是接受态 |

## 9.5 仍未做（明确留白，别当成做完）

1. **`sliceLang` 那一层的语义没做**：现在的语义是「包装机 = 整链」+「接受侧真输入族接受」。
   要做到 `∀ x, acceptsInSpace s.M x (|x|^s.d+s.d) = true ↔ x ∈ sliceLang j q`，缺的是
   `CollapseFinal.VerifierSimulation` 那束里的**内层机内容**（ask 用子 `SpaceDecider` 答、
   候选枚举与 `enumDecider j` 对齐）——本轮的 `M` 内层是 `Bpar`（奇偶），不是 `j,q` 对应的验证器。
   即：**109 行 `s.M` 那一格现在有一台真机器、四个字段都是真的，但那台机器还不是 `sliceLang` 的判定器。**
2. 拒绝侧的语义定理没写（`Bpar` 在 `m ≥ 1` 时第 0 个候选必被接受，整链在该输入族上不会拒）。
3. `8m+15` 这个停机界没优化（§8.4 第 2 条不变）。
4. 铺带机（§5 第 3 条）不变。
