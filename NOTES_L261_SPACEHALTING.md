# L261 · 「弱 PSPACE = 强 PSPACE」这道缝 —— 判定与（可证的）收口

> 2026-11-30 · 新文件 `PvsNP/CollapseSpaceHalting.lean`（EXIT=0，零 sorry/admit，
> 公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。**未改任何既有 `.lean`**。
> 只读 `NOTES_L257_PRINTERDECIDES.md` §4 + `grep acceptsInSpace/HaltsInSpace`。

## 0 一句话（给 A 路线拍板）

**两条「巧路」都不成立，但这个缺口不是死路 —— 它是一道「造机器」的活（路 ③），不是数学障碍。**
老实可证的收口：把 L257 的**整机停机**假设换成**只问接受侧**的 `SpaceBudgetRobust`（更弱），
`PSPACE ⊆ P^{codeOracle2}` 照样下来。**无假设收口需要「恰好问口径预算」的新打印机（路 ③）。**

## 1 三条路的裁决

### 路 ①「证弱 PSPACE = 强 PSPACE（每台 decider 在自身界内停机）」
**不行（技术上循环）。** 要把任意 `s` 规范成「在 `|x|^d+d` 内停机」的 `s'` 且 `deciderLang s' = deciderLang s`，
规范化机要模拟 `s.M` 跑满 `configCount` 步——但「模拟到接受」与「原机在预算内接受」一致，**正是**缺的那条桥。
⇒ 路 ① 只是把缺口换个说法，**没有进展**。（且造那台模拟机是数周工程。）

### 路 ②「只需单侧：不在 deciderLang ⇒ 更大预算也不接受（靠轨迹单调性）」
**作为无条件命题是假的。** 仓库里已有的 `CodeEmit.acceptsInSpace_mono_space`
（本文件别名 `accepts_up`）只给**向上**单调：「小预算接受 ⇒ 大预算接受」。
**向下单调不成立** —— 本文件给出显式反例：
* `pad1TM`（3 状态 2 符号，「一步写格并接受」）；
* `pad1_accepts_one : acceptsInSpace pad1TM [] 1 = false`；
* `pad1_accepts_two : acceptsInSpace pad1TM [] 2 = true`；
* `pad1_downward_false : ¬ AcceptsDownward 3 2 pad1TM`。

原因：`acceptsInSpace` 在「超空间」和「未跑完」两种情况都返回 `false`，不区分。
一台机器在小预算下越界（`false`）、在大预算下停机接受（`true`）是允许的。
⇒ L257 §4 说的「单侧 + 轨迹单调性绕开 `HaltsInSpace`」**不能无条件完成**。

### 路 ③（推荐，真正的无假设收口）「让打印机问的预算**恰好**是 `|x|^d+d`」
**这才是答案。** L257 的打印机沿链吐出 `S_x ≥ |x|^d+d`（`padLen` 那一支），
于是问的是 `codeQuery s x S_x`，与 `deciderLang` 的 `codeQuery s x (|x|^d+d)` **不是同一个串**。
但 `codeQuery` 的预算槽是**自由**的：存在「算 `|x|^d+d`（多项式长度的 unary 数）→ 直接问
`codeQuery s x (|x|^d+d)`」的多项式时间 OTM，它**无条件**判定 `deciderLang s`，不需要任何桥。
⇒ 缺口是**构造缺口**（造那台链/算术机），**不是**不可能性。下一步应做这台「精确预算打印机」。

## 2 本轮交付（全部真定理）

| 定理 / 定义 | 内容 | 条件 |
|---|---|---|
| `accepts_up` | 向上接受单调（别名 `CodeEmit.acceptsInSpace_mono_space`，仓库已有） | 无 |
| `AcceptsDownward` / `pad1TM` | 向下单调的陈述 + 反例机 | — |
| `pad1_accepts_one` / `pad1_accepts_two` | 空间 1 拒绝 / 空间 2 接受（`decide`，纯计算） | 无 |
| `pad1_downward_false` | **向下单调为假** | 无 |
| `SpaceBudgetRobust s` | 接受侧最小条件：`budget≤S` 且 `S` 接受 ⇒ `budget` 接受 | 定义 |
| `acceptsInSpace_eq_of_robust` | robust ⇒ 两预算结果相等（另一半由 `accepts_up` 免费） | robust |
| `robust_of_halting` | `HaltsInSpace`（L257 假设） ⇒ robust | 停机 |
| `printer_decides_cons_of_robust` | 非空输入 decides（robust 版） | robust |
| `printerObligation_of_robust` | `PrinterObligation`（比 L257 停机假设更弱） | robust |
| `deciderLang_mem_OracleP_of_robust` | `deciderLang s ∈ P^{codeOracle2}` | robust |
| `pspace_subset_OracleP_of_all_robust` | **`PSPACE ⊆ P^{codeOracle2}`** | 每台 decider robust |

`robust_of_halting` 说明：L257 的 `pspace_subset_OracleP_of_all_halting` 是
`pspace_subset_OracleP_of_all_robust ∘ robust_of_halting` 的特例 —— **假设确实变弱了**
（`HaltsInSpace` 要求整机停机，robust 只在「大预算接受」时才约束）。

## 3 `SpaceBudgetRobust` 算不算「标准假设」？

**不算独立的复杂性假设，但它恰好是「教科书 PSPACE」与「仓库 PSPACE」的差。**
标准教科书 PSPACE 默认空间有界机必停（配置数 `configCount` 卡死 ⇒ 不停即死循环 ⇒ 永假），
那条默认**就是** robust（甚至更强，是整机停机）。所以：
* 采用教科书定义（强 PSPACE）⇒ robust 成立，`pspace_subset_OracleP_of_all_robust` 直接收口；
* 采用仓库弱定义 ⇒ robust 是**真额外条件**（反例 `pad1TM` 就是反例），不是免费的。
**无假设收口只能走 §1 路 ③（精确预算打印机）。**

## 4 下一步（路 ③ 的最小施工量）

* 复用 `CodeEmit` 的算术/链骨架，把「预算字段」从 `padLen (d+1) |x|` 改成「恰好 `|x|^d+d`」。
* 只需改**吐预算的那一段**（把 `padLen` 展开收窄到 `|x|^d+d`），查询其余不动。
* 拿到它后 `PrinterObligation` 里 `S_x = budget` **逐字相等**，`acceptsInSpace_eq_of_le_of_halts`
  都不需要 —— `codeOracle2_codeQuery` 一步展开即得，**整条 A 路线零假设收口**。
