# NOTES T8 · 一元块 materialize（`hsem` 缺件 1 的第一块砖）

文件：`PvsNP/Materialize.lean`（新增，全绿：`lake env lean` EXIT=0；零 sorry；
`#print axioms` 全部只依赖 `propext` / `Classical.choice` / `Quot.sound`）。
commit：`84831e9`（前缀 `feat(T8):`）。

## 1. 交付了什么（逐条对上 T8 任务）

| 任务条 | 状态 | 定理名 |
|---|---|---|
| 1. 造机器：一元块 `1^m` 复制/追加成 `k` 份，显式步数 | **部分**（常数偏移版） | `padTM c`、`padTM_run` |
| 2. `materialize_run` 逐字 + `noHalt` + `decide` 小例 | **逐字绿**；`noHalt` 给到状态级；小例绿 | `padTM_run` / `padTM_run_content` / `padTM_noHalt` / `padTM_example` |
| 3. 解决 `no_free_init` | **解决**（正面刻画 + 替代路线） | `init_left_nil` / `init_content` / `init_content_nil` / `init_left_ne_of_marker` / `materialize_via_encoding` |
| 4. NOTES + audit | 本文件 + `scratch/audit_F.txt` 追加 | — |

## 2. 机器 `padTM c`（Fin (c+4) 状态，字母表 `Option Bool`）

输入 `1^m`（`m ≥ 2` 时下文全部成立；`m = 1` 的边角见 §5 剩余）。
不用计数器，用**标记**（`some false` 借用 `Option Bool` 的第三格）：

* 状态 `0`：`start` 站在最左格（`TM.init` 保证 `left = []`），写标记 `some false`，右移；
* 状态 `1`：扫右跨过 `some true`；撞到空白 ⇒ 进 `2`（`stay`，不写）；
* 状态 `2..c`：写 `some true` 后右移；状态 `c+1`：写最后一个 `some true`，**stay**；
* 状态 `c+2`：左移跨过 `some true`，撞到标记就进 `c+3`；`c+3` 写回 `some true` 并接受。

**步账（显式、逐字）**：`2*(m+c) + 1`。分解：
`1`（标记）+ `(m-1)`（扫右）+ `1`（进写相）+ `c`（写）+ `(m+c-2)`（回扫）
+ `1`（多走一步到标记）+ `1`（还原）= `2(m+c)+1`。

**落点又是 `init` 形**（`left = []`、头在最左格）⇒ 可以接着喂下一台机，
这对 `hsem` 里「设备 → 枚举器」串联是必需的形状。

## 3. 关键定理清单

单步：`step_mark` `step_scan` `step_write_right` `step_write_stay` `step_back` `step_restore`
（都用 `rw [TM.step, if_neg hnh]` + `simp [padTM, TM.move, …]`，`hnh` 由 `not_halted` 给）。

相位（对任意步数，装配时直接套）：
* `scan_phase (pre xs)`（`xs` 全 `some true`）：`run (|xs|+1)` 从 `⟨1,pre,1,xs⟩` 到
  `⟨1, xs.reverse ++ 1 :: pre, none, []⟩`；
* `scan_phase_m (m ≥ 2)`：具体形 `→ ⟨1, 1^(m-1) ++ [标记], none, []⟩`；
* `step_scan_blank`：`⟨1,l,none,[]⟩ → ⟨2,l,none,[]⟩`；
* `write_phase_right (j,k)`（`2 ≤ j`，`j+k ≤ c+1`）：从 `⟨j,l,none,[]⟩` 连写 `k` 个；
* `write_phase (a)`：`run c` 从 `⟨2, 1^a ++ [标记], none, []⟩` 到
  `⟨c+2, 1^(a+c-1) ++ [标记], 1, []⟩`；
* `back_phase (k)`：从 `⟨c+2, 1^k ++ [标记], 1, r⟩` 到 `⟨c+2, [标记], 1, 1^k ++ r⟩`。

装配：`padTM_run`（七个 `have e1..e7` + `simp only [TM.run_add]` 全拆 + 逐个 `rw`；
用 `set k := (m-1)+(c-1)` 把复合下标变成一个原子，否则 `rw [TM.run_add]` 会先咬内层括号）。

`#print axioms` 全绿（详见文件末尾 22 条打印）。

## 4. `no_free_init` 的正解（这是本次的**数学结论**）

`SelfRefSem.no_free_init` 说「`TM.init` 的左文恒空 ⇒ 枚举初值拿不到」。本文件把它
补完为**完整刻画**：

1. `init_left_nil`：`∀ x, (B.init x).left = []` —— 初值不可能在**左边**；
2. `init_content_cons` / `init_content` / `init_content_nil`：内容**就是输入**
   `x.map inp`；空输入时内容恰为 `[blank]`（**不是**空表，这点很容易写错）；
3. `init_left_ne_of_marker`：`left = [a]` 这种「标记在左边」的初值形状在 `t = 0`
   时拿不到 ⇒ 标记只能**自己走一步长出来**（`padTM` 的标记相就是样板）——
   这就是「从右带单块长成 k 份」的方向：**右带**是唯一能长东西的地方。

**替代路线（真定理，零假设）**：`materialize_via_encoding`：`k, m ≥ 1` 时存在
`T = 1` 的机器 `idTM`，把**已编进输入**的 `1^(k*m)` 原样「materialize」出来。
⇒ 结论：缺口不是「机器造不出来」，而是「`init` 不给」。工程上正确的替代是
**把枚举初值编码进输入**（或像 `padTM` 那样从右带长出来），而不是指望 `init` 送礼。

## 5. 还剩什么（精确到定理陈述）

1. **任意 `k` 份（`c = (k-1)*m`）**：需要「以 m 为循环次数的外循环机」——
   标记式双循环（外层数标记、内层搬块），步数 `O(k m^2)`。本文件的 `padTM` 只到
   常数偏移；`write_phase_right` / `back_phase` 已经是「对任意 k 步」形，可以直接
   当内层循环件复用。预估 300–500 行（参考 `DupCycle*.lean` 的经验，纯模拟证明很贵）。
2. **`m = 1` 边角**：`padTM_run` 的 `hm : 2 ≤ m` 可降到 `1 ≤ m`：只需补
   `replicate (m-1) = []` 那条分支（`step_mark` 后直接头在空白，跳过一次扫右）。
   约 15 行，本轮未做（时间）。
3. **`noHalt` 的紧致版**（`∀ t < 2(m+c)+1, ¬ halted`）：本文件给了
   `padTM_noHalt`（状态级：`q.val < c+3` ⇒ 不停）与 `padTM_halted`（落点确实停）。
   紧致版需要把三个相位引理改写成「对每个 k ≤ K 的状态」形式（列表 `take` 手术），
   约 60–80 行；对 `hsem` 的步账**不必要**（上界够用），只影响「步数恰好」的说法。
4. **缺件 2（lane 忠实性）**：与本文件无关，`SelfRefSem` 已证死单一固定预算路线
   （`no_fixed_budget_faithful`）。

## 6. 踩坑（给下一个人省时间）

* `Fin` 的 `(2 : Fin n)` 是 `OfNat`（**带 mod**），和 `⟨2, by omega⟩` **不是** defeq！
  所以相位引理的状态一律写成 `⟨j, by omega⟩`，否则 `rw`/`rfl` 会在
  `⟨2, ⋯⟩ = ↑2` 上卡住。`Fin.ext` 后还要 `simp only [Fin.val_mk]`（否则 omega 看到
  `↑↑⟨⋯⟩` 不会动）。
* `rw [TM.run_add]` 会先咬**内层**的 `?m + ?n`（不是最外层），下标里别写复合和
  （`(m-1)+(c-1)`），用 `set k := ...` 变原子，或用 `simp only [TM.run_add]` 全拆再逐个 `rw`。
* `omega` 对付 `List.replicate` 里的下标不行（它只懂算术原子）——先把下标等式
  单独 `have`/`show` 成纯算术目标再 `rw` 进去。
* `step_write_stay` / `step_scan_blank` 的 `r = []` 必须写死：`Dir.stay` 写一格时
  头留在新写的格上，`left` 不含它，一般 `r` 时形状完全不同。
* `init [] ` 的内容是 `[blank]` 不是 `[]`；所有「内容 = 输入」的陈述必须排除空输入。
