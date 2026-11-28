import PvsNP.DecTM
import PvsNP.PadGrow

/-!
# E6 四合一判定器（组合机 `decPTM` 待建）：摊开机 + 左插垫 + 右插垫 + 回合机

本文件把 E3/E4/E5 的部件接成一台机器（组合机 `decPTM` 待建）：

```
setup（`setupTM` 左半）→ padL（`padLTM`）→ padR（`padRTM`）→ sim（`stepAccTM` 右半）
```

## 交付 ①：纯列表恒等式

`TOutPadLR` 是「`TOut` 左补 `j` 格、再右补 `j` 格」的复合带（= `padLTM` 输出再让 `padRTM`
在 `hm` 前插 `j` 格）。`TOutPadLR_eq_initEncR` 说它与 `SimBound.initEncR`（`sim_acc`/`sim_rej`
的入口编码）**逐字相同**（取 `P := 2k+1`）。

## 交付 ②：`Rep` 在任意垫数 `j` 上成立

`SimBound.initEncR_rep` 只对 `pad = n+1` 成立；`initEncR_rep_j` 是把 `n+1` 换成任意 `j` 的
参数化版（证明逐行照抄）。`rep_after_pad` 把它与 ① 拼起来：复合插垫带满足 `Rep`。

零 sorry、零 admit。
-/

namespace PvsNP
namespace DecPad

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SetupTM
open PvsNP.PadGrow
open PvsNP.SimRel
open PvsNP.SimBound
open PvsNP.SimInit

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## ① 复合插垫带与 `initEncR` 逐字相同 -/

/-- `TOut` 先左补 `j` 格空白（`padLTM`），再在 `hm` 前右补 `j` 格空白（`padRTM`）。
即 `TOutPadL` 的 `cellsOf vs ++ [hm]` 换成 `cellsOf vs ++ cellsBlank j ++ [hm]`。 -/
def TOutPadLR (M : TM (Fin k) (Fin K)) (W j v₀ : ℕ) (vs : List ℕ) : List ΓH :=
  preCell M ++ (hs :: (cellsBlank M W j ++ (headcell W v₀ ++
    (cellsOf W vs ++ (cellsBlank M W j ++ [hm])))))

/-- **① 主恒等式**：复合插垫带 = `initEncR M W (2k+1 − q₀) j x`（逐字相同）。 -/
theorem TOutPadLR_eq_initEncR (M : TM (Fin k) (Fin K)) (W j : ℕ) (x : List Bool) :
    TOutPadLR M W j (M.init x).head.val ((M.init x).right.map Fin.val)
      = initEncR M W (2 * k + 1 - M.start.val) j x := by
  simp only [TOutPadLR, initEncR, EncTape, preCell_eq, cellsBlank, cellsOf_append,
    List.append_assoc, List.cons_append]

/-! ## ② `Rep` 参数化（任意垫数 `j`） -/

/-- **② 参数化 `Rep`**：`initPadR M j x` 的编码是 `initEncR M W (P − start) j x`
（`SimBound.initEncR_rep` 的 `n+1 ↦ j` 版）。 -/
theorem initEncR_rep_j (M : TM (Fin k) (Fin K)) (W P j : ℕ) (x : List Bool) :
    PvsNP.SimRel.Rep W (P - (initPadR M j x).state.val) (initPadR M j x) []
      (initEncR M W (P - M.start.val) j x) := by
  refine ⟨List.replicate j M.blank.val,
    (M.init x).right.map Fin.val ++ List.replicate j M.blank.val, [], ?_, ?_, ?_⟩
  · cases x <;> simp [initPadR, initPad, lc, List.map_replicate, List.reverse_replicate]
  · cases x <;> simp [initPadR, initPad, rc, List.map_append, List.map_replicate]
  · cases x <;> simp [initEncR, EncTape, initPadR, initPad, TM.init]

/-- **①②拼装**：复合插垫带满足 `sim` 的 `Rep` 入口条件（`P := 2k+1`）。 -/
theorem rep_after_pad (M : TM (Fin k) (Fin K)) (W j : ℕ) (x : List Bool) :
    PvsNP.SimRel.Rep W ((2 * k + 1) - (initPadR M j x).state.val) (initPadR M j x) []
      (TOutPadLR M W j (M.init x).head.val ((M.init x).right.map Fin.val)) := by
  rw [TOutPadLR_eq_initEncR]
  exact initEncR_rep_j M W (2 * k + 1) j x

end DecPad
end PvsNP
