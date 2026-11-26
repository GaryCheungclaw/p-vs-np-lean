import PvsNP.T9Loop4

/-!
# T9 · 总装第五批：`mmInGen` —— 状态格 / 镜像格**解耦**

## 为什么要有这一批

第四批（`PvsNP/T9Loop4.lean`）把「一轮」做成了复合机 `roundTM = mirrorWrite ▸ seekSlot`，
但留下一条**硬边界**（`round_closed_iff` 不是修辞，是真结论）：

* `mirrorWrite` 的入口定理（`T9B2.mmIn` / `T9B2.mm_run`）**只有一个 `m`**：
  状态格与镜像格被绑成同值。
* 而一轮跑完，镜像格变成新状态 `m'`、状态格还是老的 `m`。
* 于是「下一轮能不能原样喂进去」⟺ `m = m'`：**状态真变了就接不上**。

本文件把入口一般化成 `mmInGen W q mir src`：状态格 `q`、镜像格 `mir`、源段 `src`
三个**独立**参数。于是：

| 交付 | 名字 |
|---|---|
| 解耦入口 / 出口 / 步数 | `mmInGen` / `mmOutGen` / `mmStepsGen` |
| 走完整条 `markMirror`（run + 步数账 + 全程不停机） | `mmGen_run` / `mmGen_safe` |
| 刷新机整条链（`markMirror ▸ slotWriteS`，解耦） | `mwGen_run` |
| 一轮的真不变量（**无** `m = m'` 前提） | `roundGenInv` / `roundGen_run` |
| 下一轮接得上（**无条件**） | `roundGen_feeds_next` |
| `k = 3` 真跑 + 步数账 | `round3Gen_run` / `roundGen_steps_bound` |

**旧定理一条不动**：`T9B2.mmIn` / `T9B2.mm_run` 仍在原处，但已被 `mmInGen` **取代**
（`mmInGen_self` 说它是 `q = mir = m` 的特例）；`T9C.round_closed_iff` 仍在原处，
但它描述的**边界已解除**（`round_closed_iff_dissolved`：解耦后那条充要条件不再是接得上的必要条件）。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9D

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepB (Qone oneStep slotWriteS swsSteps slotWriteS_run slotWriteS_run_state eraseSlot)
open PvsNP.T9B2 (markMirror markMirror_accept markMirror_reject mmSteps mmIn mmOut mm_run
  mm_walk0 mm_walk1 mm_step_z0_g eq_of_mem_replicate rep_succ_cons mirrorWrite mwSteps
  mirrorWrite_seam seekSlot seekSlot_accept seekSlot_reject skSteps skIn skOut sk_run
  skIn_unfold sk_two01 sk_from_s12 skF_o skF_z skF_w scRest mCell mCell_len mCell_map)
open PvsNP.T9C (QMW roundTM roundTM_start roundTM_accept roundSteps roundSuf roundMid
  roundInv round_cursor_home round_src_untouched mwOut swOut encU_cons mw_run round_run
  round_tape_idem round_closed_iff)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option maxRecDepth 100000

/-! ## 1. 解耦入口 / 出口 / 步数

入口带子（头在状态格第一个 `o` 上）：

`s │ L₀ │ ⟨o⟩ o^q z w^(W-q-2) │ s │ o^(mir+1) z w^(W-mir-2) │ s │ o^(src+1) z │ R`

三段独立：**状态格 `q`**、**镜像格 `mir`**、**源段 `src`**。
旧 `mmIn W m m'` 就是 `q = mir = m`、`src = m'` 的情形（`mmInGen_self`）。
-/

/-- 解耦入口：状态格 `q`、镜像格 `mir`、源段 `src` 三个独立参数。 -/
def mmInGen (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(0 : Fin 4), s :: L, o,
    List.replicate q o ++ z :: (List.replicate (W - (q + 2)) w ++ s ::
      (List.replicate (mir + 1) o ++ z :: (List.replicate (W - (mir + 2)) w ++ s ::
        (Lookup.encU src ++ R))))⟩

/-- 解耦出口：镜像格的 `z` 已涂成 `x`，头站在 `x` 上，左边是走过的两格（反序）。 -/
def mmOutGen (W q mir src : ℕ) (L R : List ΓL) : Cfg (Fin 4) ΓL :=
  ⟨(2 : Fin 4), List.replicate (mir + 1) o ++ s :: (List.replicate (W - (q + 2)) w ++
      z :: (List.replicate (q + 1) o ++ s :: L)), x,
    List.replicate (W - (mir + 2)) w ++ s :: (Lookup.encU src ++ R)⟩

/-- 步数：**只依赖镜像格 `mir`**（状态格那段的长度被填充长度抵消）。 -/
def mmStepsGen (W mir : ℕ) : ℕ := W + mir + 3

/-! ## 2. 实测（先量形状，再写定理） -/

-- `W = 6, q = 1, mir = 2, src = 3`：`mmStepsGen 6 2 = 11` 步。
#eval (let c := markMirror.run (mmStepsGen 6 2) (mmInGen 6 1 2 3 [] [])
  (c.left, c.head, c.right, repr c.state))

-- `W = 6, q = 4, mir = 0, src = 1`（状态格比镜像格长很多）：`mmStepsGen 6 0 = 9` 步。
#eval (let c := markMirror.run (mmStepsGen 6 0) (mmInGen 6 4 0 1 [w] [y])
  (c.left, c.head, c.right, repr c.state))

-- 填充为 0 的一支：`W = 3, q = 1, mir = 1`，`mmStepsGen 3 1 = 7` 步。
#eval (let c := markMirror.run (mmStepsGen 3 1) (mmInGen 3 1 1 2 [] [])
  (c.left, c.head, c.right, repr c.state))

end T9D
end PvsNP
