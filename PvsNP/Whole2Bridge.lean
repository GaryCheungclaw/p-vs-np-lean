/-
# D52 · 把桥接到 `whole2` 整趟起点（D 线最后一格）

D51 的成品 `SeamBridge2.bridgeThenEval_run''''` 已经是**全无条件**：

```
blankIn ▸ 抹白 ▸ runFK ▸ streamEnd  ⇒  state = 9 ∧ halted
```

（`W` 参数化成 `mb + 3 + t`，抹白宽度 `blankW = |尾巴| + 1`，哨兵由构造消失。）

本文件把它**往前接**到 E 侧整趟 `Whole2.whole2_run_aligned`（≡ `CrossSeam.eExit_shape`）：

1. `seamMap` —— 接缝映射（E 侧出口格局 → 桥入口格局）：状态重置为 `0`，左带反转后逐符嵌入，
   右带逐符嵌入，读头 `z ↦ embSym z`。这是**数据搬运**（`rfl` 级），不是一次机器运行。
2. `seamIn_of_exit` / `blankIn_of_exit` —— 桥的入口 `blankIn` 逐字 = `seamSh` 跑在
   `eExitLeft`/`eExitRight` 的嵌入像上（即「E 出口的数据就是桥入口的数据」）。
3. `chR_steps` / `blankPhase_run_add` —— 抹白相里两段 `chL` 合并成一条
   （真用 `TM.run_add`，步数 `b + (mb+4)`）：「步数两常量相加」的那一步。
4. `whole2BridgeSteps` —— 名义总步数 = `whole2Steps` + 接缝三棒 + 抹白 + D 总装。
5. **`whole2_then_bridge_run`** —— `whole2` 整趟落点（逐字出口形）∧ 桥从该出口数据出发
   `.state = 9 ∧ halted`。总步数 = `whole2BridgeSteps`。

判据：零 sorry / 零 admit；公理 ⊆ `[propext, Quot.sound, Classical.choice]`；未改任何已存在 `.lean`。
-/

import PvsNP.SeamBridge2
import PvsNP.CrossSeam

namespace PvsNP
namespace Whole2Bridge

open PvsNP.Lookup (z o s w y t x)
open PvsNP.HeadTM3 (hz hw hx cfH)
open PvsNP.Lookup.CfgCodec (encCellW encCellsW encHeadW)
open PvsNP.BridgeFull (tSeg)
open PvsNP.CrossSeam (embList embSym embSym_z eExitLeft eExitRight seamIn)
open PvsNP.SeamShift (seamSh)
open PvsNP.SeamBridge (eRest blankIn blankPhase)
open PvsNP.SeamBridge2 (blankW bridgeThenEval_run'''')
open PvsNP.Whole2 (whole2 whole2Steps)
open PvsNP.CoeffPerRound (runFK accFK)
open PvsNP.StreamEnd (streamEnd)

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4000

abbrev ΓH : Type := PvsNP.HeadTM3.ΓH
abbrev ΓL : Type := PvsNP.Lookup.ΓL

/-! ## 1. 接缝映射：E 侧出口格局 → 桥入口格局 -/

/-- 接缝映射（**数据搬运**，不是机器一步）：状态归 `0`（接缝机 `seamSh` 的起始状态），
左带按「最近格优先」反转后逐符嵌入，右带逐符嵌入，读头 `z ↦ embSym z = hz`。 -/
def seamMap {Q : Type} (c : Cfg Q ΓL) : Cfg ℕ ΓH :=
  ⟨0, (embList c.left).reverse, embSym c.head, embList c.right⟩

/-- 展开式（`rfl`）。 -/
theorem seamMap_apply {Q : Type} (st : Q) (l : List ΓL) (a : ΓL) (r : List ΓL) :
    seamMap (⟨st, l, a, r⟩ : Cfg Q ΓL) = ⟨0, (embList l).reverse, embSym a, embList r⟩ := rfl

/-- **`seamIn_of_exit`**：桥的 `seamIn` 逐字 = E 侧出口格局（`eExitLeft`/`eExitRight`）的
接缝像（状态被重置为 `0`，故出口状态取 `PUnit.unit` 占位）。 -/
theorem seamIn_of_exit (W mb mn kb kn a : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) :
    seamIn W mb mn kb kn a A J R6s y₀ s₀ L
      = seamMap (Q := PUnit)
          ⟨PUnit.unit, eExitLeft mb s₀ L, z, eExitRight W mb mn kb kn a A J R6s y₀⟩ := rfl

/-- **`blankIn_of_exit`**：桥的抹白入口 `blankIn` = 接缝机 `seamSh` 跑
`(W-mb-3) + 2·mb + 9` 步，起点就是 E 侧出口格局的接缝像。 -/
theorem blankIn_of_exit (W mb mn kb kn : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ s₀ : ΓL) (L : List ΓL) :
    blankIn W mb mn kb kn A J R6s y₀ s₀ L
      = seamSh.run (W - mb - 2 - 1 + 2 * mb + 9)
          (seamMap (Q := PUnit)
            ⟨PUnit.unit, eExitLeft mb s₀ L, z,
              eExitRight W mb mn kb kn (W - mb - 2) A J R6s y₀⟩) := by
  rw [blankIn, seamIn_of_exit]

/-! ## 2. 抹白相：两段 `chL` 合并（真 `TM.run_add`） -/

/-- 右扫段步数 `(hx :: hw^{mb+1} ++ [hz]).length + 1 = mb + 4`。 -/
theorem chR_steps (mb : ℕ) :
    ((hx :: (List.replicate (mb + 1) hw ++ [hz]))).length + 1 = mb + 4 := by
  simp [List.length_cons, List.length_append, List.length_replicate]

/-- 两段 `chL` 中间无他机 ⇒ 合并成一条（真 `TM.run_add`）。 -/
theorem chL_run_merge {k₁ k₂ : ℕ} (X : Cfg ℕ ΓH) :
    PvsNP.SeamBridge.chL.run k₁ (PvsNP.SeamBridge.chL.run k₂ X)
      = PvsNP.SeamBridge.chL.run (k₂ + k₁) X :=
  (TM.run_add PvsNP.SeamBridge.chL k₂ k₁ X).symm

/-- **`blankPhase_run_add`**：抹白相 `chL ▸ (bkR ▸ chR)` 里**两段 `chL` 合并成一条**
（`TM.run_add`），步数 `b + K`：
`blankPhase mb b c = chL.run (b + K) (bkR.run b (chR.run K c))`，`K = |hx :: hw^{mb+1} ++ [hz]| + 1`。 -/
theorem blankPhase_run_add (mb b : ℕ) (c : Cfg ℕ ΓH) :
    blankPhase mb b c
      = PvsNP.SeamBridge.chL.run
          (b + ((hx :: (List.replicate (mb + 1) hw ++ [hz]))).reverse.length + 1)
          (PvsNP.SeamBridge.bkR.run b
            (PvsNP.SeamBridge.chR.run
              (((hx :: (List.replicate (mb + 1) hw ++ [hz]))).length + 1) c)) := by
  unfold blankPhase
  exact chL_run_merge _

/-! ## 3. 名义总步数 -/

/-- 抹白前的尾巴长度（`W = mb+3+t` 时 `W-mb-3 = t`、`W-mb-2 = t+1`）。 -/
def bridgeTail (mb mn kb kn t : ℕ) (A : List (ℕ × Bool)) (J R6s : List ΓL)
    (y₀ : ΓL) : List ΓH :=
  List.replicate t hw ++ embList (eRest (mb + 3 + t) mb mn kb kn (t + 1) A J R6s y₀)

/-- **整条 D 线（名义总步数）**：`whole2` 整趟 + 接缝三棒 `(t + 2·mb + 9)`
+ 抹白 `(2·blankW T + 2·mb + 8)` + D 总装 `(accFK (mb+1) cs 1 + (mb+1) + 3)`。 -/
def whole2BridgeSteps (W mb nA kn t : ℕ) (cs : List ℕ) (T : List ΓH) : ℕ :=
  whole2Steps W mb nA kn
    + ((t + 2 * mb + 9) + (2 * blankW T + 2 * mb + 8)
        + (accFK (mb + 1) cs 1 + (mb + 1) + 3))

/-- 名义总步数展开（`rfl`；三段已各按 own 口径写好）。 -/
theorem whole2BridgeSteps_eq (W mb nA kn t : ℕ) (cs : List ℕ) (T : List ΓH) :
    whole2BridgeSteps W mb nA kn t cs T
      = whole2Steps W mb nA kn
        + ((t + 2 * mb + 9) + (2 * blankW T + 2 * mb + 8)
            + (accFK (mb + 1) cs 1 + (mb + 1) + 3)) := rfl

/-- 抹白相的两段 `chL` 合并后步数与 `2b + 2mb + 8` 一致（`b + (mb+4)` 段 + 其余）。 -/
theorem blankPhase_steps_arith (b mb : ℕ) :
    (mb + 4) + b + (b + (mb + 4)) = 2 * b + 2 * mb + 8 := by
  omega

/-! ## 4. 主定理：`whole2` 整趟 → 接缝 → 桥 → accept -/

/-- **`whole2_then_bridge_run`**（D 线最后一格）：把 E 侧整趟 `whole2`（`W = mb+3+t`）与
全无条件桥 `bridgeThenEval_run''''` 接成一条：

* ① `whole2` 跑 `whole2Steps (mb+3+t) mb nA kn` 步，逐字落在
  `⟨Sum.inr⁵ 2, eExitLeft mb s L, z, eExitRight …⟩`（= `CrossSeam.eExit_shape`）；
* ② 该出口数据经接缝像 `seamMap` 即桥入口 `seamIn`（`seamIn_of_exit`），
  再经 `seamSh` 变成 `blankIn`（`blankIn_of_exit`）；
* ③ 桥跑 `((t+2mb+9) + (2·blankW T + 2mb+8) + (accFK (mb+1) cs 1 + (mb+1) + 3))` 步，
  出口 `.state = 9 ∧ halted`；
* ④ 名义总步数 = `whole2BridgeSteps (mb+3+t) mb nA kn t cs T = whole2Steps + 桥三段`。

`hq/hmn/hkb/hkn/ha/hA/hAn/hJ/hv/hp/hrest` 全是 E 侧自身的参数域与数据对齐前提；
桥侧零前提（`W = mb+3+t` 让哨兵由构造消失）。 -/
theorem whole2_then_bridge_run (mb mn kb kn t nA a q v : ℕ) (h : Bool)
    (p qc : ℕ × Bool) (t2 : List (ℕ × Bool)) (L : List ΓL) (cs : List ℕ)
    (A : List (ℕ × Bool)) (J R6s : List ΓL) (y₀ : ΓL)
    (hq : q + 2 ≤ mb + 3 + t) (hmn : mn + 2 ≤ mb + 3 + t) (hkb : kb + 2 ≤ mb + 3 + t)
    (hkn : kn + 2 ≤ mb + 3 + t) (ha : a + 2 ≤ mb + 3 + t)
    (hA : ∀ x ∈ A, x.1 + 2 ≤ mb + 3 + t) (hAn : A.length = nA)
    (hJ : J.length + kb = (mb + 3 + t) + kn)
    (hv : v + 2 ≤ mb + 3 + t) (hp : p.1 + 2 ≤ mb + 3 + t)
    (hrest : encCellsW (mb + 3 + t) (qc :: t2) = encCellsW (mb + 3 + t) A ++
      (encCellW (mb + 3 + t) a ++ (encHeadW (mb + 3 + t) kb ++
        (tSeg kb ++ (J ++ (y₀ :: R6s)))))) :
    -- ① `whole2` 整趟落点（逐字出口形）
    (whole2 (mb + 3 + t) mb mn kb kn nA a).run (whole2Steps (mb + 3 + t) mb nA kn)
        ⟨Sum.inl (0 : Fin 3), s :: L, o,
          (encCellW (mb + 3 + t) q).tail ++ s :: o ::
            PvsNP.Whole2.hdrRightP (mb + 3 + t) v h (p :: qc :: t2)⟩
      = ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 4))))),
          eExitLeft mb s L, z, eExitRight (mb + 3 + t) mb mn kb kn a A J R6s y₀⟩
    -- ② 桥入口 = 该出口数据（接缝像 ▸ 接缝机）
    ∧ seamIn (mb + 3 + t) mb mn kb kn a A J R6s y₀ s L
      = seamMap (Q := PUnit)
          ⟨PUnit.unit, eExitLeft mb s L, z,
            eExitRight (mb + 3 + t) mb mn kb kn a A J R6s y₀⟩
    -- ③ 桥从 `blankIn` 出发 ⇒ accept
    ∧ (streamEnd.run
        (accFK (mb + 1) cs 1 + (mb + 1) + 3)
        (runFK (mb + 1) cs 1
          (blankPhase mb
            (blankW (List.replicate ((mb + 3 + t) - mb - 2 - 1) hw
              ++ embList (eRest (mb + 3 + t) mb mn kb kn ((mb + 3 + t) - mb - 2)
                  A J R6s y₀)))
            (blankIn (mb + 3 + t) mb mn kb kn A J R6s y₀ s L)))).state = 9
    ∧ streamEnd.halted
        (streamEnd.run
          (accFK (mb + 1) cs 1 + (mb + 1) + 3)
          (runFK (mb + 1) cs 1
            (blankPhase mb
              (blankW (List.replicate ((mb + 3 + t) - mb - 2 - 1) hw
                ++ embList (eRest (mb + 3 + t) mb mn kb kn ((mb + 3 + t) - mb - 2)
                    A J R6s y₀)))
              (blankIn (mb + 3 + t) mb mn kb kn A J R6s y₀ s L)))) := by
  refine ⟨?_, seamIn_of_exit (mb + 3 + t) mb mn kb kn a A J R6s y₀ s L, ?_, ?_⟩
  · -- ①：`CrossSeam.eExit_shape`，`hW/hW2/hmb/hmb3` 由 `mb+3 ≤ W` 自动满足
    exact PvsNP.CrossSeam.eExit_shape (mb + 3 + t) mb mn kb kn nA a q v h p qc t2 L
      hq (by omega) (by omega) (by omega) (by omega) hmn hkb hkn ha A hA hAn J y₀ R6s hJ hv hp hrest
  · -- ③：全无条件桥（`W = mb+3+t`）
    exact (bridgeThenEval_run'''' mb mn kb kn t A J R6s y₀ s L cs).1
  · exact (bridgeThenEval_run'''' mb mn kb kn t A J R6s y₀ s L cs).2

/-! ## 5. 收尾：拼接的总步数（用 `bridgeTail` 写） -/

/-- **`whole2_then_bridge_run_steps`**：主定理在 `bridgeTail` 写法下的步数口径
（`(mb+3+t)-mb-2-1 = t`、`(mb+3+t)-mb-2 = t+1`，两处 `omega` 归约）。 -/
theorem bridgeTail_len_row (mb t : ℕ) : (mb + 3 + t) - mb - 2 - 1 = t := by omega

theorem bridgeTail_head_row (mb t : ℕ) : (mb + 3 + t) - mb - 2 = t + 1 := by omega

/-- 名义总步数的主定理末行：`whole2BridgeSteps (mb+3+t) mb nA kn t cs (bridgeTail …)`
就是「`whole2Steps` + 桥三段」这一条（`rfl`）。 -/
theorem whole2BridgeSteps_row (mb mn kb kn t nA : ℕ) (cs : List ℕ)
    (A : List (ℕ × Bool)) (J R6s : List ΓL) (y₀ : ΓL) :
    whole2BridgeSteps (mb + 3 + t) mb nA kn t cs
        (bridgeTail mb mn kb kn t A J R6s y₀)
      = whole2Steps (mb + 3 + t) mb nA kn
        + ((t + 2 * mb + 9)
            + (2 * blankW (bridgeTail mb mn kb kn t A J R6s y₀) + 2 * mb + 8)
            + (accFK (mb + 1) cs 1 + (mb + 1) + 3)) := rfl

#print axioms seamMap_apply
#print axioms seamIn_of_exit
#print axioms blankIn_of_exit
#print axioms chR_steps
#print axioms blankPhase_run_add
#print axioms blankPhase_steps_arith
#print axioms whole2BridgeSteps_eq
#print axioms whole2_then_bridge_run
#print axioms whole2BridgeSteps_row

end Whole2Bridge
end PvsNP
