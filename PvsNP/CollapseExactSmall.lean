/-
# L268 · 收口工单 ①：`|x| ≤ 1` 派发（A 路线 `ExactGapBigD` 的短输入分支）

`ExactBlockOdo` 的 `odoTM d` 只覆盖 `|x| ≥ 2`。本文件补**短输入**（`|x| ≤ 1`，共 3 个：
`[]`、`[true]`、`[false]`）：这三条输入的精确查询串

* `codeQuery s [] s.d`（`|x| = 0` 时 `|x|^d + d = d`，只需 `1 ≤ d`）、
* `codeQuery s [true] (1 + s.d)`、`codeQuery s [false] (1 + s.d)`（`|x| = 1` 时 `1^d + d = 1 + d`）

都是**常数串**（只依赖 `s`，不依赖输入以外的任何东西）。于是「打印」退化成
「一步守卫派发 + 三段常数发射」。

## 结构

`smallOTM s` 的状态布局（`L₀ = |sq0|`、`L₁ = |sq1| = |sq2|`）：

```
0                 派发（读头格：空白 → 分支 0；c1 → 分支 1；其他 → 分支 2）
1 .. L₀           分支 0 发射 sq0
L₀+1              跳转（→ ask）
L₀+2 .. L₀+1+L₁   分支 1 发射 sq1
L₀+2+L₁           跳转（→ ask）
L₀+3+L₁ .. L₀+2+2L₁  分支 2 发射 sq2
L₀+3+2L₁          跳转（→ ask）
ask = L₀+4+2L₁    accept = ask+1   reject = ask+2
```

步数：`T(0) = L₀ + 2`、`T(1) = L₁ + 2`（派发 1 步 + 发射 `L` 步 + 跳转 1 步）。

## 本轮交出（第一批）

* `emitRun`：**通用**发射段闭式（任意 `OTM (Fin N)`，只要在 `[i0, i0+|C|)` 上是
  「`wr` 吐 `C[j]`、`δ` 右走一格、非停机非询问」——跑 `|C|` 步缓冲多 `C`）。已证（零 sorry）。

## 尚未落地（下一批，机器骨架已写好但接线未闭合）

`smallOTM s`（状态布局如上）+ `small_run_nil` / `small_run_one` / `smallPrints_small`
的草稿在 `scratch/wip_L268_small.lean`；卡在 `sqNext` 的 `split_ifs` 收尾与三个 `some`/索引
重写上（纯工程）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
-/

import PvsNP.ExactPrinter
import PvsNP.CodeEmit

set_option maxHeartbeats 1600000

namespace PvsNP

/-! ## §1 通用发射段：`wr` 吐 `C[j]`、`δ` 逐格右走 -/

/-- **发射段闭式**：从状态 `i0` 出发，只要在 `[i0, i0+|C|)` 上
`wr` 吐 `C[j]`、`δ` 走 `i0+j → i0+j+1`（符号不动）、且这些状态都非停机非询问，
就跑 `|C|` 步到 `i0+|C|`，缓冲变成 `pre ++ C`（带子原样）。 -/
theorem emitRun {N : ℕ} (M : OTM (Fin N) Γ₅) (A : List Bool → Bool) (C : List Bool)
    (i0 : ℕ) (hN : i0 + C.length < N)
    (hwr : ∀ (j : ℕ) (hj : j < C.length), ∀ g : Γ₅, M.wr ⟨i0 + j, by omega⟩ g = C[j]?)
    (hδ : ∀ (j : ℕ) (hj : j < C.length), ∀ g : Γ₅,
      M.δ ⟨i0 + j, by omega⟩ g = (⟨i0 + j + 1, by omega⟩, g, Dir.stay))
    (hacc : ∀ (j : ℕ) (hj : j < C.length), M.accept ≠ ⟨i0 + j, by omega⟩)
    (hrej : ∀ (j : ℕ) (hj : j < C.length), M.reject ≠ ⟨i0 + j, by omega⟩)
    (hask : ∀ (j : ℕ) (hj : j < C.length), M.ask ≠ ⟨i0 + j, by omega⟩) :
    ∀ (t : ℕ) (ht : t ≤ C.length), ∀ (pre : List Bool) (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      M.orun A t (⟨⟨⟨i0, by omega⟩, l, a, r⟩, pre⟩ : OCfg (Fin N) Γ₅)
        = ⟨⟨⟨i0 + t, by omega⟩, l, a, r⟩, pre ++ C.take t⟩ := by
  -- 单步：`i0+j` 处吐 `C[j]`
  have step : ∀ (j : ℕ) (hj : j < C.length) (pre : List Bool)
      (l : List Γ₅) (a : Γ₅) (r : List Γ₅),
      M.ostep A (⟨⟨⟨i0 + j, by omega⟩, l, a, r⟩, pre⟩ : OCfg (Fin N) Γ₅)
        = ⟨⟨⟨i0 + j + 1, by omega⟩, l, a, r⟩, pre ++ [C[j]'hj]⟩ := by
    intro j hj pre l a r
    have hnh : ¬ M.toTM.halted (⟨⟨i0 + j, by omega⟩, l, a, r⟩ : Cfg (Fin N) Γ₅) := by
      rintro (h | h)
      · exact hacc j hj h.symm
      · exact hrej j hj h.symm
    have hne : (⟨⟨i0 + j, by omega⟩, l, a, r⟩ : Cfg (Fin N) Γ₅).state ≠ M.ask :=
      fun h => hask j hj h.symm
    simp only [OTM.ostep, if_neg hnh, if_neg hne, OTM.plain, TM.step, if_neg hnh]
    show ({ cfg := M.move (M.δ ⟨i0 + j, by omega⟩ a).1 l (M.δ ⟨i0 + j, by omega⟩ a).2.1 r
              (M.δ ⟨i0 + j, by omega⟩ a).2.2,
            buf := pre ++ (M.wr ⟨i0 + j, by omega⟩ a).toList } : OCfg (Fin N) Γ₅)
      = ⟨⟨⟨i0 + j + 1, by omega⟩, l, a, r⟩, pre ++ [C[j]'hj]⟩
    rw [hδ j hj a, hwr j hj a, List.getElem?_eq_getElem hj]
    simp only [Option.toList_some, TM.move]
  intro t
  induction t with
  | zero =>
    intro _ pre l a r
    simp only [OTM.orun, Nat.add_zero, List.take_zero, List.append_nil]
  | succ t ih =>
    intro ht pre l a r
    have ht' : t ≤ C.length := by omega
    have hjt : t < C.length := by omega
    rw [OTM.orun_succ, ih ht' pre l a r, step t hjt]
    have htk : C.take (t + 1) = C.take t ++ [C[t]'hjt] := by
      rw [List.take_succ, List.getElem?_eq_getElem hjt]
      simp
    rw [htk, List.append_assoc]
    simp only [Nat.add_assoc]

end PvsNP

#print axioms PvsNP.emitRun
