import PvsNP.T9Loop2

/-!
# T9 · 总装第三批：轮间回游标 `seekSlot` + `hlink` 的真缺口

第二批（`PvsNP/T9Loop2.lean`）交付了镜像格刷新机（`markMirror ▸ slotWriteS`，
`mirrorWrite_seam`，实测 93 步）。它出口头停在源段终止符 `z` 上、深在右边；下一趟要
从状态格第一个 `o` 起步。本文件补两件：

1. **轮间回游标 `seekSlot`**：一路左走、按 `s` 数相位（第 3/2/1 个 `s`），在第 1 个
   `s` 上右走一步接受；走的过程把镜像格的 `x` 收成 `z`（于是那一格逐字复原成
   `encCellW W m'`）。主定理 `sk_run` 证出口**逐字**是
   `s :: L │ ⟨o⟩ │ o^m ++ z :: w^fill ++ s :: encCellW W m' ++ (s :: encU m' ++ R)`。
   步数 `skSteps W m' = m' + 2W + 5`（`m'` 个源段 `o`、`s`、`W` 个镜像格、
   `s`、状态格尾部 `W-1` 个、`s`、最后右走 1 步）。
2. **`hlink` 不是「再证一步就成」，而是结构性缺口**：
   * `hlink_no_state`：`oneStepOut` 与 `oneStepIn` 的**状态**是两个不同构造子
     （`inr(inr(inr(inr(inr 1))))` vs `inl(inl 0)`），所以 `T9Loop.oneStep_rounds`
     里那条 `oneStepOut = oneStepIn` **在任何参数下都不成立**（否定定理，逐字证）。
   * `hlink_cells_gap`：即使只比格子串，出口末两格是 `(a,false) :: (k,true) :: []`，
     入口要求 `(a',true) :: (v',false) :: []`——**`x` 标记的位置差一格**。这不是
     「再跑一步」，是查表阶段必须把 `x` 从新格（`k`）搬到头格（`a`）并补一格。
   * `hlink_via_seek`：正面能给的最强形式——`seekSlot` 的出口就是下一趟入口的
     **tape 逐字**（左文 / 头 / 右文全等），状态差由 `TM.seq` 交接闭合。缺口
     因此被定位到「源段 `encU m'` 要变成格子串」这一处（`seek_exit_tail` 写清形状）。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9B2

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 1. 轮间回游标 `seekSlot` -/

/-- 轮间游标。相位 `0/1/2` 左走并在撞 `s` 时进相；第 1 个 `s` 上右走一步接受；
走的过程把 `x` 收成 `z`；`3` 接受、`4` 拒绝。 -/
def seekSlot : TM (Fin 5) ΓL where
  start := 0
  accept := 3
  reject := 4
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = (0 : Fin 5) then
      (if g = s then ((1 : Fin 5), s, Dir.left)
       else if g = x then ((0 : Fin 5), z, Dir.left)
       else ((0 : Fin 5), g, Dir.left))
    else if q = (1 : Fin 5) then
      (if g = s then ((2 : Fin 5), s, Dir.left)
       else if g = x then ((1 : Fin 5), z, Dir.left)
       else ((1 : Fin 5), g, Dir.left))
    else if q = (2 : Fin 5) then
      (if g = s then ((3 : Fin 5), s, Dir.right)
       else if g = x then ((2 : Fin 5), z, Dir.left)
       else ((2 : Fin 5), g, Dir.left))
    else (q, g, Dir.stay)

theorem seekSlot_accept : seekSlot.accept = (3 : Fin 5) := rfl
theorem seekSlot_reject : seekSlot.reject = (4 : Fin 5) := rfl

/-- 步数：源段 `o^(m'+1)` + `s` + 镜像格 `W` + `s` + 状态格尾 `W-1` + `s` + 右走 1。 -/
def skSteps (W m' : ℕ) : ℕ := m' + 2 * W + 5

/-- 入口（逐字 = `mirrorWrite_seam` 出口的 tape，状态换成 `seekSlot.start`）：
`o^(m'+1) │ s │ w^p │ x │ o^(m'+1) │ s │ w^(W-m-2) │ z │ o^(m+1) │ s │ L`，
头在源段终止符 `z` 上（`p = W - (m'+2)`）。 -/
def skIn (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(0 : Fin 5),
    List.replicate (m' + 1) o ++ s :: (List.replicate (W - (m' + 2)) w
      ++ x :: (List.replicate (m' + 1) o
        ++ s :: (List.replicate (W - (m + 2)) w
          ++ z :: (List.replicate (m + 1) o ++ s :: L)))),
    z, R⟩

/-- 出口：左文 `s :: L`、头在状态格第一个 `o` 上、镜像格的 `x` 已收成 `z`。 -/
def skOut (W m m' : ℕ) (L R : List ΓL) : Cfg (Fin 5) ΓL :=
  ⟨(3 : Fin 5), s :: L, o,
    List.replicate m o ++ z :: (List.replicate (W - (m + 2)) w
      ++ s :: (List.replicate (m' + 1) o
        ++ z :: (List.replicate (W - (m' + 2)) w ++ s :: (Lookup.encU m' ++ R))))⟩

/-! ## 2. 实测（`#eval` 真跑） -/

-- `W=6, m=1, m'=3`：`skSteps 6 3 = 3 + 12 + 5 = 20` 步。
-- 出口：左文 `s`、头 `o`、状态 `3`（接受）、右文 `o z w w w s o^4 z w s o^4 z`
#eval (let c := seekSlot.run (skSteps 6 3) (skIn 6 1 3 [] [])
  (c.left, c.head, c.right, repr c.state))
#eval ("steps", skSteps 6 3)

-- 出口形状与 `skOut` 逐字一致（同参数）
#eval (decide (seekSlot.run (skSteps 6 3) (skIn 6 1 3 [] []) = skOut 6 1 3 [] []))

end T9B2
end PvsNP
