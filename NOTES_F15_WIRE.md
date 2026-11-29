# NOTES_F15_WIRE — `Fin 3` 子机接进 `askRoundB`：空间界 + 规格 + 真运行定理

文件：`PvsNP/AskSubFin3Wire.lean`（新，363 行，EXIT=0，零 sorry / 零 admit，未改任何已存在的 `.lean`）

## 1. §1 先说一个**读法更正**（重要，别再照抄错的）

F14 说「照 `qSubF` 平移」给 `qSub3F` 配答案函数 —— 直接平移是**错的**：
`qSubF` 第一步 `Dir.stay`（判 `init` 头格 = 首符号），`qSub3F` 第一步 `Dir.right`（跨一格）。
所以在 `SubAnswerSpec` 的 `init` 语义下，`qSub3F` 判的是**第二个**符号：

- `z = []` ⇒ `init = ⟨0,[],0,[]⟩` → 右移补空白 → 判空白 → 拒绝
- `z = [b]` ⇒ 右移跨过块尾 → 判空白 → 恒拒绝
- `z = b :: c :: rest` ⇒ 头落在 `c`，接受 iff `inp c = 1` iff `c = true`

`qAns3 z := (z.drop 1).head?` —— 这不是缺陷，正是 `hangHalt` 交接形态的读法：
F14 的 `hblk` 出口是 `⟨pending, [], blank, z⟩`（**头在空白、查询块在右带**），
子机必须先右移一格才摸到块首。`qSub3F` 的 2 步闭式本来就依赖这一点。

## 2. 结论表

| 定理 | 内容 | 公理 |
|---|---|---|
| `qAns3` | `z.drop 1` 的首位（`[]`/单符号 ⇒ `false`） | — |
| `qSub3F_run2_nil / _one / _two` | 三档 2 步闭式（空 / 单符号 / 两符号起） | — |
| `qSub3F_halts` | `haltsWithin z 2`（三档都落 `2`/`3`） | — |
| `qSub3F_step0_space` | 右移一步 `space ≤ |右带|+2` | — |
| `qSub3F_init_space` | `init` 空间 `≤ |z|+2` | — |
| `qSub3F_space_run` | 任意步 `space ≤ |z|+2`（2 步后冻结） | propext, Quot.sound |
| `two_le_configCount_gen` | `2 ≤ configCount k m S`（要求 `2 ≤ k(S+1)`）— F13 的只覆盖 `m=2` | — |
| **`qSub3F_acceptsInSpace`** | `acceptsInSpace qSub3F z (|z|^2+2) = qAns3 z` | +Classical.choice |
| **`qSub3_spec`** | **`SubAnswerSpec qAns3 2`** ✅ | +Classical.choice |
| **`askRoundB_run_at_accept`** | 具体块 `z` 版接进 `askRoundB`（出口写 `tru`，真格局） | propext, Quot.sound |
| **`askRoundB_run_at_reject`** | 对偶（出口写 `fal`；多一条 `S.accept ≠ S.reject`） | propext, Quot.sound |
| `qSub3F_block_yes / _no` | 块 `1::rest` / `2::rest` 上的子机结论（喂上面两条） | — |
| **`askRoundB_qSub3_depends`** | 同一台 `askRoundB M ask qSub3F 1 2`：两条查询 ⇒ 出口头格 `1` vs `2`，且两出口格局 `≠` | propext, Quot.sound |
| `askRoundB_qSub3_literal_depends` | `decide` 内核直算：`litOuter`（F14）9 步 `[true] ⇒ head 1`、`[false] ⇒ head 2` | （无） |

`Classical.choice` 只从 `acceptsInSpace`（`configCount` 的 `configCount`/`decide` 链）进来，
和 F13 `qSub_spec` 的账一样；两条 `askRoundB` 定理**不需要**它。

## 3. 接进 `askRoundB` 的实质（F13/F14 说「只到 `decide` 级」的那半）

`askRoundB_run_accept/_reject`（AskBranch §5）的前提是 `∀ r', (S.run b …r').state = accept`
—— `qSub3F` **不满足**（它对 `r'` 分叉：空 / 单 / 两符号起三种结果不同）。
F15 换前提：给**具体块** `z`（检测段闭式 `hangHalt_pre_run_exact` 产出的那个块）。
做法是把 `askRoundB_run_accept` 的证明逐行搬过来，只把
`hangHalt_run` 换成 `hangHalt_run_at`（F13）/ `hangHalt_run_at_rej`（F14）——两者结论已经是
**具体带子**的真停机格局，所以 `seqBranch_run_bridgeA/R` 之后的 `rw` 一字不改。
收益：出口格局不再带 `∃ r'`，`askRoundB_qSub3_depends` 的第三条（两出口 `≠`）因此是
`run` 结果本身的性质，不是前提。

## 4. `Fin k`（`k ≥ 4`）没做，差什么（老实清单）

1. **字母表泛化是免费的（真正剩的只是机械重写）**：`qSub3F` 只用到 `0`(blank)/`1` 两个符号，
   状态 `0/1/2/3 : Fin 4` 与 `m` 无关 ⇒ `TM (Fin 4) (Fin m)` 对任意 `m ≥ 2` 逐字成立；
   空间账里 `two_le_configCount_gen` 已按 `m` 自由写好，`qSub3F_acceptsInSpace` 只需把
   `configCount 4 3` 换成 `configCount 4 m`（`qSub3F` 定义 + 6 条 `run2`/`halts`/space 引理
   随 `Fin m` 重写，约 90 行机械活，没做是因为本棒时间预算先给前两件）。
   注意这只加**字母表符号数**，不加**答案数**：机器照样只判「第二格 = `1` 吗」。
2. **真正的 `k` 个答案（`k ≥ 4`）缺三件**：
   - `AskBranch.writeAnsB` 只写**一个** `tru`/`fal`，k 答案要 `writeAnsK (v : Fin k → Γ)`；
   - `seqBranch` 是**两路**分流，k 路要 `seqBranchK : TM (Q1 ⊕ Fin k × Q2)` 或先 `hangHalt` 出
     `Fin k` 标签再派发；
   - `hangHalt`（`AskSingle`）的交接态只有 `Ctl.acc`/`Ctl.rej` 两出口，k 答案需要
     `Ctl.out : Fin k → Ctl` 或「出口态编码答案」。
   三条都是**新机器**，不是平移；建议下一棒先做 `seqBranchK`（纯组合，和答案语义无关），
   再把 `qSub3F` 推广成 `TM (Fin k) (Fin (k+1))` 读首格符号 → 出口 `Fin k`。
3. `qAns3` 的「第二格」读法是 `init` 语义的产物；若要 `SubAnswerSpec` 用「首格」读法，
   配 `Dir.stay` 版子机（= `qSubF` 的 `Fin 3` 版）即可，约 40 行，本棒未做（任务指定 `qSub3F`）。

## 5. 踩坑

- `qSub3F.run 1 X` 在 `omega` 眼里和 `qSub3F.step X` 是**两个原子**（`run 1` 不展开）——
  空间界里必须先 `show …qSub3F.step… ≤ _` 再喂 `omega`，否则 `omega` 造出假反例。
- `rw [hA]` 把 `head = 1` 化成 `1 = 1` 时**自动关目标**，后面再写 `rfl` 会报
  「No goals to be solved」（本棒踩两次）。
- `rw [show qSub3F.blank = (0:Fin 3) from rfl]` 在目标里已经写成字面 `0` 时会失败——
  照 F14 教训：先看目标里到底有没有那个投影，别照抄 `rw` 链。
- `case w : [b]` 这种「单符号」档必须单列：右移跨过块尾补空白，`head` 变 `0` 而不是 `inp b`，
  不能和「两符号起」共用一个闭式（F14 §3 的 `qSub3F_run2_yes` 只覆盖 `right` 非空的情形）。

## 6. 剩什么

1. `qSub3F` 的 `m`-泛化（机械，~90 行，见 §4.1）。
2. `seqBranchK` + `writeAnsK` + `Ctl.out`：k 答案的真推广（见 §4.2）。
3. 可选：`Dir.stay` 版 `Fin 3` 子机 + 首格读法的 `SubAnswerSpec`（~40 行）。
4. `boundedOracle`/`askRoundB` 层的「答案依赖」还没接到**空间**账（`AskSpace`）上——
   本棒只给了真运行格局 + 出口符号不同。
