import PvsNP.SyncLemma
import PvsNP.PrefixGap
import PvsNP.UniversalSim

/-!
# T27 · 收口命题：`HSem` 的干净「若…则…」+ 剩下的**那一格**

## 0. 一句话

已证完的零件拼起来，能给出的最强干净命题是

```
DeviceLayer M T B q bb  →  FlipAccept B j  →  HSem j q M T
```

即：**设备层（机器构造）+ 内层机的补判定性 ⇒ `HSem`**。反过来，`HSem` 失败必然
`FlipAccept` 失败（逆否），所以在设备层下**剩下的那一格就是 `FlipAccept` 本身**，
没有第二处空白。

## 1. 剩下那一格的三种读法（都写成显式 `Prop`，不含糊）

| 名字 | 形状 | 状态 |
|---|---|---|
| `HFlipReal.ResidualObligation j` | ∃ 机器 `B`,`bb`：`InnerOK` + `FlipAccept`（`homeAt` 逐字返回）| ❌ 未证 |
| `ResidualMachine j` | ∃ 机器 `B`：`FlipAccept B j`（丢掉 `InnerOK`）| ❌ 未证 |
| `PvsNP.UniversalSim.ComplementDeciderInit j` | 同上，但出口只要**状态**到 `accept`（`B.init` 形状）| ✅ `∀ j` 无条件 |

第三行是关键：把出口从「`homeAt` 逐字返回」放宽成「状态到 accept」，`∀ j` 立刻成立
（`complementDeciderInit_all`）。所以缺的**不是可计算性**，而是表示层的原位返回。

## 2. 剩下那一格不是空的、也不是免费的（三条硬约束）

* `residual_prefix_closed`：`ResidualMachine j` ⇒ `OtmAccept j` 非空前缀封闭；
* `residual_unsat_of_gap`：目标有前缀缺口 ⇒ `ResidualMachine j` **假**；
* `¬ residualMachine_jWalk`：具体编号 `jWalk` 上确实假（T26 的实例）；
* `residualMachine_of_no_otm` / `residualMachine_of_all_otm`：恒假/恒真两端都**真**。

判据：零 sorry/admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace FinalStatement

open TM
open Polynomial
open PvsNP.HFlipReal (FlipAccept ResidualObligation)
open PvsNP.SelfRefSem (HSem OtmAccept)

/-! ## 3. 收口命题（正向：假设 ⇒ `HSem`） -/

/-- **`hsem_conditional`** —— 本棒最干净的一条「若…则…」：

`DeviceLayer`（设备层：前缀 + 环 + 编码同步，全部机器构造）与
`FlipAccept`（内层机是全的补判定器）⇒ `HSem j q M T`。

两条前提各自的地位已在别处钉死：`DeviceLayer` 是**机器缺口**（T17 的规格），
`FlipAccept` 是**语义缺口**（T18 证明「符号翻转」是免费的，剩下的就是它）。
-/
theorem hsem_conditional {j : ℕ} {q : ℕ[X]} {k K : ℕ} {Qb : Type} [DecidableEq Qb]
    (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ) (B : TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hD : PvsNP.HSemAssembly.DeviceLayer M T B q bb) (h : FlipAccept B j) :
    HSem j q M T :=
  PvsNP.HFlipReal.hsem_of_device_flipAccept M T bb h hD

/-- **收口命题（打包成单个存在命题的版本）**：
「存在一台机器同时是设备层的内层机、且满足 `FlipAccept`」⇒ `HSem`。
这版把「同一台 `B`」这个唯一的技术点显式写进前提，不留歧义。 -/
theorem hsem_conditional_of_packaged {j : ℕ} {q : ℕ[X]} {k K : ℕ}
    (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ) :
    (∃ (Qb : Type) (_ : DecidableEq Qb) (B : TM Qb (Option Bool)) (bb : ℕ → ℕ),
        PvsNP.HSemAssembly.DeviceLayer M T B q bb ∧ FlipAccept B j) → HSem j q M T := by
  rintro ⟨Qb, inst, B, bb, hD, hf⟩
  exact @hsem_conditional j q k K Qb inst M T B bb hD hf

/-! ## 4. 反向（逆否）：`HSem` 失败 ⇒ 剩下的那一格失败

在设备层下，`FlipAccept` 是 `HSem` 的**充分条件**；它的逆否说 `HSem` 失败必然
`FlipAccept` 失败 —— 即「剩下的那一格」就是唯一的出口。 -/

/-- **`hsem_residual_obligation`**：设备层下，`¬ HSem` ⇒ `¬ FlipAccept B j`。
（等价于 `hsem_conditional` 的逆否；写成这一侧是因为它把「剩余义务」定位死了：
`HSem` 若不成立，问题**只能**出在 `FlipAccept` 这一格上。） -/
theorem hsem_residual_obligation {j : ℕ} {q : ℕ[X]} {k K : ℕ} {Qb : Type} [DecidableEq Qb]
    (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ) (B : TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hD : PvsNP.HSemAssembly.DeviceLayer M T B q bb) (h : ¬ HSem j q M T) :
    ¬ FlipAccept B j :=
  fun hf => h (hsem_conditional M T B bb hD hf)

/-- 打包成一条「设备层下 `HSem` 与剩余义务同真假」的对照表（正向 + 逆否）。 -/
theorem hsem_iff_residual_table {j : ℕ} {q : ℕ[X]} {k K : ℕ} {Qb : Type} [DecidableEq Qb]
    (M : TM (Fin k) (Fin K)) (T : List Bool → ℕ) (B : TM Qb (Option Bool)) (bb : ℕ → ℕ)
    (hD : PvsNP.HSemAssembly.DeviceLayer M T B q bb) :
    (FlipAccept B j → HSem j q M T) ∧ (¬ HSem j q M T → ¬ FlipAccept B j) :=
  ⟨fun hf => hsem_conditional M T B bb hD hf,
    fun h => hsem_residual_obligation M T B bb hD h⟩

/-! ## 5. 剩余义务的显式 `Prop`（机器存在版，丢掉 `InnerOK`）

`HFlipReal.ResidualObligation` 带 `bb` 与 `InnerOK`（那是设备层已经给的东西）。
把它剥到只剩「机器存在」这一句，就是下面这条 —— 它是**唯一**没说的一格。 -/

/-- **剩余义务（显式、最省的写法）**：存在一台 `TM`，它在 `homeAt` 形状上
「跑到 accept ⟺ 证书不是 OTM 接受」。不含量化在机器上的附加数据。
（`InnerOK` 由 `DeviceLayer.1` 补给，故此处不重复要求。） -/
def ResidualMachine (j : ℕ) : Prop :=
  ∃ (Q : Type) (_ : DecidableEq Q) (B : TM Q (Option Bool)), FlipAccept B j

/-- `HFlipReal.ResidualObligation` ⇒ `ResidualMachine`（剥掉 `bb`/`InnerOK`）。 -/
theorem residualMachine_of_residualObligation {j : ℕ} (h : ResidualObligation j) :
    ResidualMachine j := by
  obtain ⟨Q, inst, B, _bb, _hok, hflip⟩ := h
  exact ⟨Q, inst, B, hflip⟩

/-! ## 6. 这一格的三条硬约束 -/

/-- **必要性（前缀封闭）**：`ResidualMachine j` 迫使 `OtmAccept j` 在非空前缀上封闭。
（这是 T25 的 `flipAccept_otmAccept_prefix_closed` 的直接读法：`FlipAccept` 是
**强**规格，它反过来约束目标语言。） -/
theorem residual_prefix_closed {j : ℕ} (h : ResidualMachine j) :
    ∀ (s extra : List Bool), s ≠ [] → OtmAccept j (s ++ extra) → OtmAccept j s := by
  obtain ⟨Q, inst, B, hf⟩ := h
  intro s extra hs hacc
  exact PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed B j hf hs hacc

/-- **空的那些目标**：目标有前缀缺口 ⇒ 剩余义务**假**（不是「难证」，是不可能）。 -/
theorem residual_unsat_of_gap {j : ℕ}
    (hgap : ∃ (s extra : List Bool), s ≠ [] ∧ OtmAccept j (s ++ extra) ∧ ¬ OtmAccept j s) :
    ¬ ResidualMachine j := by
  rintro ⟨Q, inst, B, hf⟩
  exact @PvsNP.PrefixGap.flipAccept_unsat_of_extension_gap j hgap Q inst B hf

/-- **具体反例**：`jWalk` 上剩余义务假（T26 的实例化）。 -/
theorem residualMachine_jWalk_false : ¬ ResidualMachine (PvsNP.PrefixGap.jWalk) := by
  rintro ⟨Q, inst, B, hf⟩
  exact PvsNP.PrefixGap.flipAccept_needs_prefix_gap Q B hf

/-- **恒假端**：目标语言空 ⇒ 剩余义务**真**（恒接受机即可）。 -/
theorem residualMachine_of_no_otm {j : ℕ} (h : ∀ s : List Bool, ¬ OtmAccept j s) :
    ResidualMachine j :=
  ⟨Fin 3, inferInstance, PvsNP.SyncLemma.eagerTM, PvsNP.SyncLemma.flipAccept_eagerTM j h⟩

/-- **恒真端**：目标语言全 ⇒ 剩余义务**真**（恒拒绝机即可）。 -/
theorem residualMachine_of_all_otm {j : ℕ} (h : ∀ s : List Bool, OtmAccept j s) :
    ResidualMachine j :=
  ⟨Fin 3, inferInstance, PvsNP.SyncLemma.neverTM, PvsNP.SyncLemma.flipAccept_neverTM j h⟩

/-- 于是剩余义务**既不空也不免费**：两端都可满足，却在前缀缺口处为假。 -/
theorem residualMachine_nontrivial :
    (∃ j : ℕ, ResidualMachine j) ∧ (∃ j : ℕ, ¬ ResidualMachine j) :=
  ⟨⟨PvsNP.FlipAcceptSat.jReject,
      residualMachine_of_no_otm (j := PvsNP.FlipAcceptSat.jReject)
        PvsNP.FlipAcceptSat.not_otmAccept_jReject⟩,
    ⟨PvsNP.PrefixGap.jWalk, residualMachine_jWalk_false⟩⟩

/-! ## 7. 放宽出口（`init` 形状）：`∀ j` 无条件成立 —— 精确指认缺口所在

`ComplementDeciderInit j`（出口只要状态到 accept，不要求 `homeAt` 逐字返回）
对**每个** `j` 都成立（`complementDeciderInit_all`，T21）。所以剩余义务卡住的
确实只是「`homeAt` 原位返回」这一条表示层要求，而不是「找不到机器」。 -/

/-- **`init` 形状的剩余义务无条件成立**（`∀ j`）。 -/
theorem initShapeResidual_all (j : ℕ) : PvsNP.UniversalSim.ComplementDeciderInit j :=
  PvsNP.UniversalSim.complementDeciderInit_all j

/-- **缺口指认（显式 `Prop`，未证）**：把 `init` 形状的判定器升级成 `homeAt` 形状。
这是本仓库剩下的唯一表示层桥（T21 §3 论证它非平凡：读输入须踩空白，一踩就把
空白记进带子，回不到 `homeAt` 的逐字形状）。文件名带 `_open`，明确它不是定理。 -/
def InitToHomeAtBridge (j : ℕ) : Prop :=
  PvsNP.UniversalSim.ComplementDeciderInit j → ResidualMachine j

/-- 该桥的等价展开（只做逐字展开，不作断言）。 -/
theorem initToHomeAtBridge_iff (j : ℕ) :
    InitToHomeAtBridge j ↔
      (PvsNP.UniversalSim.ComplementDeciderInit j → ResidualMachine j) :=
  Iff.rfl

end FinalStatement
end PvsNP

/-! ## 8. 公理审计 -/

#print axioms PvsNP.FinalStatement.hsem_conditional
#print axioms PvsNP.FinalStatement.hsem_conditional_of_packaged
#print axioms PvsNP.FinalStatement.hsem_residual_obligation
#print axioms PvsNP.FinalStatement.hsem_iff_residual_table
#print axioms PvsNP.FinalStatement.residualMachine_of_residualObligation
#print axioms PvsNP.FinalStatement.residual_prefix_closed
#print axioms PvsNP.FinalStatement.residual_unsat_of_gap
#print axioms PvsNP.FinalStatement.residualMachine_jWalk_false
#print axioms PvsNP.FinalStatement.residualMachine_of_no_otm
#print axioms PvsNP.FinalStatement.residualMachine_of_all_otm
#print axioms PvsNP.FinalStatement.residualMachine_nontrivial
#print axioms PvsNP.FinalStatement.initShapeResidual_all
#print axioms PvsNP.FinalStatement.initToHomeAtBridge_iff
