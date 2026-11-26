# T7 · 收尾闭环交接（`PvsNP/EnumClose.lean`）

分支 `t7_261126`，HEAD 见 `git log`。新模块 `PvsNP/EnumClose.lean`（`PvsNP.lean` 已加 import，
`Audit.lean` 追加 12 条 `#print axioms`）。**`EnumLoop.lean` / `EnumLoopBlanks.lean` / `EnumInner.lean` 一字未动。**

## 一、三件货

| 件 | 定理 | 内容 |
|---|---|---|
| 1 | `init_no_none_in_right` | **为什么不能走编码层**：`TM.init x` 的右文逐格是 `inp` 的像，`inp = some` 时一个 `none` 都没有；`homeBlanks q (b::bs) 1` 的右文末格必须是 `none` ⇒ 编码层无解，只能造机 |
| 1 | `padBlankTM`（机） | 状态 `0` 往右走 / `1` 往左走 / `2` 接受；读 `none` 翻向，第二次读 `none` 往右踩回 |
| 1 | `padBlankTM_run` / `padBlankTM_run_homeBlanks` | `2\|x\|+2` 步：`TM.init x → homeBlanks 2 x 1` |
| 1 | `pad_nonhalt` | `2m+2` 步之前从不停机 |
| 2 | `closeTM B = padBlankTM ▸ loopTM B` | `TM.seq` 装配（状态空间 `Fin 4 ⊕ (Qb ⊕ Fin 6)`） |
| 2 | `closeTM_step_handoff` | `2m+3` 步的逐字形状（补空白 + 交接一步） |
| 2 | `closeTM_run_from_handoff` | **整链 run**：`2m+3+K` 步 → `seqWrap c`（前提只要枚举段「不落拒绝」） |
| 2 | `closeTM_safe` | **安全半句 ①**：枚举段不停机 ⇒ 整链不停机 |
| 2 | `closeTM_noReject` | **安全半句 ②**：全程不落拒绝态（早接受无妨，接受是吸收态） |
| 2 | `closeTM_run_accept_Bpar` | 接受方向：有候选被 `Bpar` 拒 ⇒ 整链 `2m+3+K` 步落 `seqWrap (homeBlanks (Sum.inr 4) s' 1)` + 两条安全半句 |
| 2 | `closeTM_run_reject_Bacc` | 拒绝方向：`Bacc`（全接受）⇒ 跑满 `2^m`、溢出拒绝，终点逐字 `⟨Sum.inr 2, replicate m (some false) ++ [none], none, []⟩`，全程不停机 |

新工具（可复用）：`seq_run_inr_noReject`（`TM.seq` 右半段推进**只要不拒绝**就够，
`loop_accepts_onlyPT` 那类反向定理只给得出这个）、`seq_halted_seqWrap` / `seq_halted_inr`、
`loop_entry_home` / `closeTM_handoff_is_entry` / `loop_noReject_of_run`。

## 二、双向 `#eval`（真跑，已写进模块 §6 注释）

| 组 | 机 | 步数 | 终点状态 | 带子（left \| head \| right） |
|---|---|---|---|---|
| 接受 | `Bpar` m=1 | **19** | `Sum.inr (Sum.inr 4)` | `[none] \| some true \| [none]` = `homeBlanks (Sum.inr 4) [true] 1` |
| 接受 | `Bpar` m=2 | **25** | `Sum.inr (Sum.inr 4)` | `[none] \| some true \| [some false, none]` = `homeBlanks (Sum.inr 4) [true,false] 1` |
| 拒绝 | `Bacc` m=1 | **15** | `Sum.inr (Sum.inr 2)` | `[some false, none] \| none \| []` |
| 拒绝 | `Bacc` m=2 | **32** | `Sum.inr (Sum.inr 2)` | `[some false, some false, none] \| none \| []` |

步数账：`2m+2`（补空白）+ `1`（交接）+ `K`（枚举）。接受组 K=14/18（与 `EnumLoopBlanks` §10 记的
枚举段步数一致）；拒绝组 K=10/25，`loop_nonePT` 的上界 14/41 都兜得住。

## 三、T7 是否闭环

**基本闭环，有一个口径要说清**：
1. ✅ 入口那格空白补上了（`padBlankTM`，编码层不可能这条也证死了）
2. ✅ 真 `Bpar` 从 `TM.init (replicate m false)` 一路跑到接受（run + 步数 + 安全）
3. ✅ 拒绝方向有真跑通的实例（`Bacc`，全接受 ⇒ 溢出拒绝）
4. ⚠️ **接受方向的「全程不停机」证不出来，而且不该有**：枚举循环可能在 `K` 步**之前就接受**
   （拒绝是吸收态 ⇒ 早接受之后停在接受态，终点仍一致）。所以接受方向给的是
   「补空白+交接段不停机」+「全程不落拒绝」两条，这是诚实的最强形式。
   拒绝方向因为 `loop_nonePT` 自带全程不停机，给的是完整「全程不停机」。
5. ⚠️ **输入编码只是候选区**：`closeTM` 的起点是 `TM.init (replicate m false)`——即
   「候选区」本身。整份 `encInput m tab y`（一元 m 段 + 表段 + 候选段）前面还有一段
   「吃掉表、只留候选」的前置机没造（`EnumTable.lean` 只做了**编码层**的字段分解
   `encInput_realTable_segments`，没造机）。这是 T9 装配的活，不属于 T7 的循环闭环。
6. ⚠️ `tail ≥ 2` 仍未证（沿用 `Bpar` 的 `tail = 1`）；`m = 0` 的接受侧仍只有
   `EnumLoopBlanks` 的 `Bacc`/`loop_nonePT_zero` 那一支。

## 四、下一步（给 T9）

1. 造「吃表」前置机：`TM.init (encInput m tab y)` → `homeBlanks (inl B.start) y 1`
   （表段只读不写、候选段原样搬到左边——`pullSeg`/`copyRun` 那套工具够用）
2. 把 `closeTM_run_from_handoff` 外套「吃表」段，得到整份输入编码的 run 定理
3. 多项式包装：`2m+2 + 1 + K`，`K ≤ 2^m·(b+2m+7)`，`b ≤ C·m^D` ⇒ 给 `SpaceDecider` 字段
