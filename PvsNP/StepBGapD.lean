import PvsNP.StepBGapF
import PvsNP.StepErase
import PvsNP.StepWrite

/-!
# T3 · 缺件 D 的布局判定：两条硬事实（把「状态槽落哪」变成可判的命题）

`NOTES_T3_gapD_design.md` 要在三个候选布局里选一个。选择靠两条**机器级事实**，本文件把它们钉死：

## 事实 1（`b3Right_ne_mrEntry`）：把 `copyRun` 从行尾拿掉也救不了缺件 F

`StepBGapF.b3Right_ne_tail9` 只否证了「`bridge3` 出口右文 = 带目标格的阶段 9 入口」。
有人会说：那就别要目标格，把阶段 10 的 `copyRun` 移走，行尾只剩 `moveRight ▸ backToSep`。
本文件否证这条退路：阶段 9（`StepMove.moveRight`）的入口右文是
`w^npad ++ o^(u+1) ++ z :: R`，而 `bridge3` 的出口右文（`A = []`，即本仓库装配实际用的那支）
剥掉 `w` 前缀后第一个符号是 `z`（表残余的段间 `z`），`moveRight` 要的第一个符号是 `o`。
⇒ **缺的不是「目标格」这一件家具，是「格区那一格」整个不存在**；缺件 F 不是独立缺口，
它是「格区布局没定」的症状（= 缺件 D 的右半边）。

## 事实 2（`slotOut_rev`）：`copyRun` 写出来的东西**已经是** `encHeadW` 格

`Carry.slotOut k pad X`（`copyRun` 的出口左文）倒过来（= 物理序）恰好是

```
X.reverse ++ encHeadW (pad+1) k ++ (s :: o^(k+1))
```

即：`copyRun` 的产物就是「一个宽 `pad+1` 的定宽格 `o^(k+1) x w^(pad-k-1)`」+ `s` + 原样留下的源段。
所以两套约定（`CfgCodec.encCellsW` 的均匀定宽格 / `Carry.slotOut` 的 `s` 分隔槽）
**在格子这一层是同一个东西**，差别只有两处：格内终止符 `x` vs `z`、以及格与格之间多不多那个 `s`。
这决定了「统一到 `encCfgW` 约定」不是换一套编码，是给 `slotOut` 的产物补一步 `x → z`。

## 事实 3（`#eval`/`decide` 真跑）：固定槽位原地重写一格，三台现成机就能做完

`encCellW` 形的格子（宽 `W`，值 `v`）在「光标 `x` 紧贴格内 `z` 右侧」的位置上，
`eraseCell ▸ pushx ▸ copyRun` 把它原地重写成「同宽、值 `k`」的 `encHeadW` 格，
源段原样留在 `s` 右边。这就是选定方案（槽位固定在第 0 格）的核心动作，
不需要任何「造格机」（TM 也造不出格）。

判据：零 sorry、零新 axiom（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace StepB

open PvsNP Lookup Lookup.CfgCodec

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## 1. 事实 1：`bridge3` 的出口右文连「不带目标格」的行尾机也喂不进去 -/

/-- **`b3Right_ne_mrEntry`**：`bridge3` 出口右文（`A = []`）**永不**等于阶段 9
（`StepMove.moveRight`）的入口右文 `w^npad ++ o^(u+1) ++ z :: R'`。

证据链同 `b3Right_ne_tail9`：剥掉 `w` 前缀后，`bridge3` 那边第一个符号是 `z`、
`moveRight` 入口那边第一个符号是 `o`（`u+1 ≥ 1`）⇒ 第一段就岔。

这条定理把「把阶段 10 的 `copyRun` 从行尾移走、只留 `moveRight`」这条退路封死：
缺的不是目标格，是那一格。 -/
theorem b3Right_ne_mrEntry (P k1 k2 k3 : ℕ) (R : List ΓL) (npad u : ℕ) (R' : List ΓL) :
    b3Right P k1 k2 k3 [] R
      ≠ List.replicate npad w ++ List.replicate (u + 1) o ++ z :: R' := by
  intro h
  rw [b3Right_nil_eq, List.append_assoc] at h
  have hY : (b3Rest k1 k2 k3 R).head? ≠ some w := by
    simp [b3Rest, show z ≠ w from by decide]
  have hZ : (List.replicate (u + 1) o ++ z :: R').head? ≠ some w := by
    rw [List.replicate_succ, List.cons_append]
    simp [show o ≠ w from by decide]
  have h1 := congrArg (takeRun w) h
  rw [takeRun_rep_prefix w _ _ hY,
    takeRun_rep_prefix w npad (List.replicate (u + 1) o ++ z :: R') hZ] at h1
  have h2 : b3Rest k1 k2 k3 R = List.replicate (u + 1) o ++ z :: R' := by
    simpa using congrArg Prod.snd h1
  -- 左边那个 `z` 吃不掉任何 `o`；右边是 `u+1 ≥ 1` 个 `o`
  have ho1 : (b3Rest k1 k2 k3 R).head? ≠ some o := by
    simp [b3Rest, show z ≠ o from by decide]
  have ho2 : (z :: R').head? ≠ some o := by
    simp [show z ≠ o from by decide]
  have h3 := congrArg (takeRun o) h2
  rw [takeRun_of_head_ne o _ ho1, takeRun_rep_prefix o (u + 1) _ ho2] at h3
  have h4 : (0 : ℕ) = u + 1 := congrArg Prod.fst h3
  omega

/-! ## 2. 事实 2：`slotOut` 的物理序 = `X.reverse ++ encHeadW (pad+1) k ++ s :: o^(k+1)` -/

/-- **`slotOut_rev`**：`copyRun` 出口左文倒过来（物理序）就是「一格 `encHeadW (pad+1) k`」
加分隔符 `s` 加原样留下的源段 `o^(k+1)`（源段终止符 `z` 还在更右边，由调用方的 `R` 提供）。

这条是把 `slotOut` 世界和 `encCfgW` 世界缝起来的那一行：两套约定的格子层是同一个形状。 -/
theorem slotOut_rev (k pad : ℕ) (X : List ΓL) (h : k + 2 ≤ pad + 1) :
    (Carry.slotOut k pad X).reverse
      = X.reverse ++ encHeadW (pad + 1) k ++ (s :: List.replicate (k + 1) o) := by
  have hw : pad + 1 - (k + 2) = pad - k - 1 := by omega
  have hw2 : pad - (k + 1) = pad - k - 1 := by omega
  simp only [Carry.slotOut, encHeadW, hw, hw2, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.nil_append, List.append_assoc, List.cons_append]

/-! ## 3. 事实 3：固定槽位原地重写一格（`#eval` 真跑 + `decide` 核对）

参数：格宽 `W = 5`（`v = 1`、`pad_orig = 2`），新值 `k = 1`，源段 `o^(k+1) z = o,o,z`。
物理带（左→右）：`L | o,o,z | ⟨x⟩ | w,w | s | o,o,z | R`
—— 即 `x` 紧贴被改写那格的 `z` 右侧（`stepA` 阶段 3 之后的位置），
被改写那格（`o,o,z,w,w`，宽 5）在 `x` 左边。 -/

/-- 阶段 4：擦掉左边那格的一元段（`o,o → w,w`），长度不变。 -/
example : StepErase.eraseCell.run (2 * 1 + 5)
    ⟨(0 : Fin 5), [o, o, z], x, [w, w]⟩ = ⟨3, [w, w, z], x, [w, w]⟩ := by decide

/-- 阶段 5：把光标 `x` 推过 `w,w`，落到格内 `z` 右侧（格子左端）。 -/
example : StepWrite.pushx.run (4 * (1 + 1) + 2)
    ⟨(0 : Fin 6), [w, w, z], x, [w, w]⟩ = ⟨1, [z], x, [w, w, w, w]⟩ := by decide

/-- 阶段 6：把源段 `o,o,z` 抄进这块空白（`pad = 4`），产物 = `slotOut 1 4 [z]`。 -/
example : StepWrite.copyRun.run (Carry.csteps 1 4)
    ⟨(0 : Fin 10), [z], x, List.replicate 4 w ++ (s :: (o :: o :: z :: []))⟩
      = ⟨8, Carry.slotOut 1 4 [z], z, []⟩ := by decide

/-- 三步合起来的物理结果：**同宽**（`W = 5`）的新格 `o,o,x,w,w` + `s` + 源段原样。 -/
example : (Carry.slotOut 1 4 [z]).reverse
    = [z] ++ encHeadW 5 1 ++ (s :: List.replicate 2 o) := by decide

/-- 对照：这格把 `x` 换成 `z` 就是 `encCellW 5 1`（下一趟阶段 1 要的形状）。 -/
example : encCellW 5 1 = o :: o :: (z :: (w :: (w :: []))) := by decide

/-- `bridge3` 真出口右文（`P=7`、三项全 `0`、`A=[]`）：`w z o z o z o z`。 -/
example : b3Right 7 0 0 0 [] []
    = w :: z :: o :: z :: o :: z :: o :: z :: [] := by decide

/-- 事实 1 的具体实例：这条右文不是 `moveRight` 的入口（`npad=1`、`u=0`）。 -/
example : b3Right 7 0 0 0 [] [] ≠ w :: (o :: (z :: [])) := by decide

end StepB
end PvsNP

#print axioms PvsNP.StepB.b3Right_ne_mrEntry
#print axioms PvsNP.StepB.slotOut_rev
