/-
# L165 · `stay` 支闭合：无条件帧引理填进 `hEngine`

新文件，**不改任何已存在 `.lean`**。零 sorry / 零假定理 / **零引擎假设**。

## 做了什么

`PvsNP.UnivEngineGuards.engineFrameGenFits_proof`（L147，无条件）给出：对任意
左帧 `L`、任意右首格 `g`、任意右尾 `rest`，引擎 `7w+3` 步从
`⟨go1 0, L, f6(some true), bits.tail.map f6 ++ g :: rest⟩` 落到
`⟨haltAccept, bits(e').map f6 |>.reverse ++ L, f6 (dec6 g), rest⟩`。

取 `g = f6 none`（`dec6_f6 none : dec6 (f6 none) = none`），并把结论里的
`DSt.haltAccept` 换成 `(deltaEngine6 U w).accept`（`deltaEngine6_accept`，`rfl`），
就**逐字**得到 `UnivStep6Stay.stayEngineLanding` 在 `f6 none :: rest` 尾形上的实例。
再喂给 `UnivStep6Stay.stayBranch_wire` ⇒ `stay` 支一条假设都不剩。

## 交付

| 名 | 内容 |
|---|---|
| `stay_landing_entry` | 引擎 `7w+3` 步落点（`f6 none` 尾形），即 `hEngine` 的无条件值 |
| **`stay_branch_closed`** | **★ 无条件 stay 支**：`7w+3+2 = 7w+5` 步落到 `⟨inr 1, bits(e').map f6 |>.reverse ++ L, mkA, rest⟩` |
| `stay_branch_closed_tape` | 带子形：`L.reverse ++ mkA :: rest` |
-/
import PvsNP.UniversalEngineGuards
import PvsNP.UniversalStep6Stay

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivStayClosed

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Final
open PvsNP.UnivAnchorWire

/-! ## §1 把无条件帧引理逐字喂成 `stayEngineLanding`

引擎结论里右首格是 `f6 (dec6 g)`；取 `g = f6 none` 并用 `dec6_f6` 收到 `f6 none`，
这正是 `ea6_run_restore` 需要的「引擎落点头格 = `f6 none`」。 -/
theorem stay_landing_entry {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (L rest : List Sym6) :
    UnivStep6Stay.stayEngineLanding w U
      ⟨DSt.go1 0, L, f6 (some true),
        (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: rest⟩
      (((bitsList w (entryOf U q a)).map f6).reverse ++ L) rest := by
  show (deltaEngine6 U w).run (7 * w + 3) _ = _
  rw [show (deltaEngine6 U w).accept = DSt.haltAccept from rfl]
  have hframe := PvsNP.UnivEngineGuards.engineFrameGenFits_proof U w q a d0 he he' hq ha
  have hrun := hframe (PvsNP.UnivEngineFrameFits.entFits_d0_lt he) L (f6 none) rest
  simpa only [dec6_f6] using hrun

/-! ## §2 无条件 `stay` 支（零引擎假设） -/

/-- **★ stay 支闭合**：`EntFits` 齐全 + `q`/`a` 余量 ⇒ `7w+3+2` 步后
接受态、锚补回头格、左帧 `L` 与右尾 `rest` 原样。**不含任何引擎假设**。 -/
theorem stay_branch_closed {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (L rest : List Sym6) :
    (ea6 U w).run (7 * w + 3 + 2)
        ⟨Sum.inl (DSt.go1 0), L, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: rest⟩
      = ⟨Sum.inr 1, ((bitsList w (entryOf U q a)).map f6).reverse ++ L, mkA, rest⟩ := by
  exact UnivStep6Stay.stayBranch_wire U
    ⟨DSt.go1 0, L, f6 (some true),
      (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: rest⟩
    (((bitsList w (entryOf U q a)).map f6).reverse ++ L) rest
    (stay_landing_entry U q a d0 he he' hq ha L rest)

/-- 带子形：落点带子 = `(((bits e').map f6).reverse ++ L).reverse ++ mkA :: rest`
（= `L.reverse ++ (bits e').map f6 ++ mkA :: rest`；锚回到下一入口块起点）。 -/
theorem stay_branch_closed_tape {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (L rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf
        ((ea6 U w).run (7 * w + 3 + 2)
          ⟨Sum.inl (DSt.go1 0), L, f6 (some true),
            (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: rest⟩)
      = ((((bitsList w (entryOf U q a)).map f6).reverse ++ L)).reverse ++ mkA :: rest := by
  exact UnivStep6Stay.stayBranch_wire_tape U
    ⟨DSt.go1 0, L, f6 (some true),
      (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: rest⟩
    (((bitsList w (entryOf U q a)).map f6).reverse ++ L) rest
    (stay_landing_entry U q a d0 he he' hq ha L rest)

end UnivStayClosed
end PvsNP

#print axioms PvsNP.UnivStayClosed.stay_landing_entry
#print axioms PvsNP.UnivStayClosed.stay_branch_closed
#print axioms PvsNP.UnivStayClosed.stay_branch_closed_tape
