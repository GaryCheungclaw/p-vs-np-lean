# T7 收口第三批（`PvsNP/EnumInit.lean`）：整链**反向**定理 + 端到端判定

分支 `t7fin_261126`，起点 `afea946`。新文件 `PvsNP/EnumInit.lean`（已登记 `PvsNP.lean`、
`Audit.lean`）。**`EnumLoop.lean` / `EnumLoopBlanks.lean` / `EnumClose.lean` / `EnumStrip.lean`
一行未动。**

## 〇、先说清交接卡上那三件（仓库里的实际情况）

| 卡上的活 | 实际状态（起点 `afea946` 就已如此） |
|---|---|
| 1. `initWork` 前置机 | ✅ **早就造好并证完**：`EnumLoop.initWorkTM`（`TM.init x → homeAt (inl B.start) x`，2 步）+ `initWorkTM_run` + 安全两句 + 接 `loopTM` 的步数账 `initWork_seq_loop`（`2+1+K`）。后来又有一整条更完整的：`EnumClose.padBlankTM`（补那格物理空白，`2|m|+2` 步）、`EnumStrip.stripTM`（吃表，`(m+1)+Σ+l.length` 步）、`EnumChainTM.chainTM` |
| 2. 表字段对齐 | ✅ **已做**：`EnumTable`（`encInput` 的 `tab` = 真 `codeBits` 去 A 段，四段逐字、长度线性）+ `tabBits_readTable` + 符号层偏差钉死（`toΓL_unary_ne_encU`）。机器侧由 `EnumStrip` 接上 |
| 3. 证 `CleanHaltsB` | ❌ **不成立，已证伪**：`EnumInner.Bpar_not_cleanHaltsB`（字面「逐字回原位」对任何要读候选末端的验证器都是假命题）。替代接口 `CleanHaltsPTB`（允许 `tail` 格尾随空白）+ 真机落地 `Bpar_cleanHaltsPTB`；`EnumLoopBlanks` 把 loop 全体主定理重述到 `homeBlanks` 接口，`EnumCandLen` 再用逐轮数据 `AcceptRound`/`RejectRound` 把接受侧前提全部推出来 |

所以「原清单三件」不是本文件的内容。本文件补的是**真正还缺的那一半**：

## 一、缺的是什么：整链没有反向定理

正向全通（`stripClose_accepts` / `closeTM_run_accept_Bpar` / `chainTM_space_le_*`），但
**没有任何定理说「整链接受 ⇒ 某个候选被内层机拒绝」**。缺了它，「判定」只是「会接受」，
一台乱接受的机器也满足全部正向定理。

`EnumLoopBlanks.loop_accepts_onlyPT` 是**枚举层**的反向，但它吃的是**整格局等式**
（`run K … = homeBlanks (inr 4) s tail`）；上一层（`stripClose_run_state`）只交得出**状态**相等
（带子形状被 `Padded` 吸收）。本文件按「只知状态」重走一遍。

## 二、三块证明（自下而上）

| § | 定理 | 内容 |
|---|---|---|
| 1 | `revInv_zeroPT_gen` / `revInv_allPT_gen` | 不变量 `revInvPT` 的初值与归纳，**起点候选是任意的**（原版只给 `replicate m false`）|
| 1 | `loop_state4_witness` | `loopTM B` 状态落在 `inr 4`（本机接受）⇒ ∃ 长度 `m` 的被拒候选 |
| 2 | `pad_run_gen` / `pad_pre_gen` / `pad_nonhalt_gen` | 补空白机对**任意非空输入**的三件事（原版只对 `replicate m false`）|
| 2 | `close_handoff_gen` / `close_phase_state` / `close_state_after` | 交接（`2|y|+3` 步）与「枚举段第 `K` 步的状态」 |
| 2 | `close_accept_split` | `closeTM` 接受 ⇒ `N ≥ 2m+3` 且枚举段某步状态是 `inr 4` |
| 3 | `stripClose_accept_split` | 整链接受 ⇒ `closeTM` 从理想入口 `init (c :: cs)` 接受 |
| 4 | `stripClose_accept_witness` | **整链接受（任意候选段）⇒ ∃ 长度 `m` 的被拒候选** |
| 5 | `stripClose_accepts_of_reject` | 被拒候选 ⇒ 整链接受（**候选段必须是第 0 个**，见下）|
| 6 | `stripClose_decides` | 端到端判定（双向，规范输入），前提只有 `CleanHaltsPTB B m b 1` |
| 8 | `cleanHaltsPTB_of_rounds` | **接口对齐**：逐轮数据（`EnumChain.AcceptRound` / `EnumChain.RejectRound`，T3 那侧真交得出来的形状）⇒ `CleanHaltsPTB` |
| 8 | `stripClose_decides_rounds` | 同上判定的逐轮数据版（不吃「逐字回原位」那条假接口）|

## 三、一条**新发现的口径**（必须记住，别再说错）

`loopTM` 的枚举**从带上的值开始往上加**，不是从 0 开始。所以候选段是 `y` 时，枚举窗口是
`[b2n y, 2^m)`：`y ≠ 0` 时它**不会**试比 `y` 小的候选。

* 反向（安全半句，`stripClose_accept_witness`）：**任意** `y` 都成立，不需要窗口；
* 正向（完备半句）：只有 `y = 0`（`replicate m false`）才成立 —— 这是 `stripClose_decides`
  把输入钉在规范输入的原因。要一般 `y` 的完备性，得给 `revInvPT` 加上
  「累计自增次数」这一维（现在没有，`.2` 方向只对窗口内候选成立）。

这条不是接口瑕疵，是**机器语义**：`stripClose` 的出口候选段就是输入候选段，没人把它清零。
T9 用的时候（`SpaceDecider` 从 `x` 起判定）需要的是 `y = 0`，所以 `stripClose_decides` 就是
T9 要的那条。

## 四、`#eval` 实测（真机真跑，写进模块 §7）

`Bpar`（偶候接受 / 奇候拒绝）、`m = 2`、表 `l = [1]`（`T = 1` 段一元）、候选段 `[false, false]`：

```
chain Bpar m=2 T=1: 31 步 | st=Sum.inr (Sum.inr (Sum.inr 4)) | head=some true, right=[some false, none]
```

31 步与 §5 的公式 `(m+1)+(l.sum+l.length)+1+((2m+2)+1+K) = 3+2+1+25` 逐字相符；
停在接受态时计数器那几格就是 `[true, false]`（= 第 1 个候选，奇偶为奇 ⇒ `Bpar` 拒绝）——
**正是反向定理要求的见证**。

## 五、判据

零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`
（`Audit.lean` 已加 14 条 `#print axioms`）。
