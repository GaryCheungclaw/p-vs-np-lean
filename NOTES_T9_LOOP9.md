# T9 第十批 · 整轮 `oneStep ▸ segSwap ▸ roundTM` 的闭环核账（G2）

日期：2026-11-26
分支：`g4b_261126`，起点 `7182340`
文件：`PvsNP/T9Loop9.lean`（namespace `PvsNP.T9H`）

## 两个问题与两个答案（全部机器检查）

**Q1：一整轮接得回下一轮 `oneStep` 入口吗？**
`loop_run`：`loopTM = oneStep.seq (segSwap.seq roundTM)`，从 `oneStepIn` 跑到 `roundOutC`，
`oneStepSteps + 1 + seamSteps + 1 + roundSteps` 步（实测 **623** 步 W=5 组 / **1157** 步 W=6 组），全程不停机。

* **答：不是 `oneStepIn`**，`loopOut_right_ne_oneStepIn`（**全参数全称**）：
  出口在「镜像格之后」紧跟 `s`（源段分隔符），`oneStepIn` 那里必须是格块头一格 `o`。
  `#eval` 三个候选参数都 `false`。
* **但它逐字等于 `roundGenIn W m k k` 的入口带子**（`loopOut_tape_eq_roundGenIn`，三件都相等）：
  状态槽 = 新状态 `m`、镜像格 = 源值 `k`、源槽 = `s :: encU k`、格块 `B` 落进 `R` 区。
  这正是 `roundGen_feeds_next` 的接口 ⇒ **round 这一层是真闭环**（`roundTM` 可以再跑、`advTM` 可以改写源值）。

**Q2：出口 `R` 区旧源段的改写长度账。**
* 旧源段 `s :: encU k` 在出口里**逐字原样**（`loopOut_srcSeg`）、长 `k + 3`。
* 整轮**带长逐字不变**：`loop_tapeLen`（入口 24 = 出口 24；W=6 组 35 = 35）。
* 一般改写账 `loop_exit_rewrite_len`：改成 `k'` 并在源段后插 `R'`，
  带长不变 ⟺ `|R'| + k' = k`。
* 后缀原样时 `loop_exit_len_forces_k`：等长 ⟺ `k' = k`。
* 缩小的那条路 `loop_exit_rewrite_shrink`：`R' = w^(k-k')`（`k' ≤ k`）时带长不变 ——
  正是 `advTM` / `srcShrink` 的出口形状。

## 结论：T9 循环还差什么

1. **还差一次搬段**：出口要把格块从源段右边搬回镜像格与源段之间（`segSwap` 的逆，旋转 `k+3` 次）。
2. **还差一格空格**（**这一条是形状判断，还没机器检查**）：`oneStepIn` 的格块末尾必须是
   「头格 + 备用格」两格（`cells = (m',false) :: (A' ++ [(a',true),(v',false)])`），
   而出口的格块最后一格就是头格（`B` 末尾是 `(k,true)`，没有 `(v',false)` 那一格）。
   如果这条成立，含义是：头每趟右移一格 ⇒ 每趟必须多打一格，带长不守恒。
   要证它，最省的路子是对两边的格子串 `decCellsAuxW` 解码后比最后一件的 Bool（`(k,true)` vs `(v',false)`）。

## 纪律

零 sorry / 零 admit / 零新公理（`Audit.lean` 已登记 7 条）。
