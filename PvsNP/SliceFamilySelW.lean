/-
  PvsNP/SliceFamilySelW.lean

  **L95 · 让 `sel` 真的依赖 `W`**。

  背景（L93 `PvsNP/AuditVacuity.lean`）：
  * `hnil : ∀ W ∈ OracleP A, [] ∉ W` 不可满足（`hnil_forallW_unsat`）；
  * `SliceFamilyCorrect A (fun _ q => sel0 q)`（`sel` 不随 `W` 变）不可满足
    （`sliceFamilyCorrect_const_unsat`）。

  所以最终 `hNP : SliceFamilyCorrect A sel` 的 `sel` 必须真的依赖 `W`。

  本文件交付（零 sorry / 零假定理；不改任何已存在 `.lean`）：

  §0 `selW`：把 `Bof : Language → TM Qb (Option Bool)` 塞进 `sliceMachineForAllD`，
     得到 `selW Bof : Language → ℕ[X] → SliceMachine`，`W` 通过 `Bof W` 进来。
  §1 **精确等价**：`Bof W := B.swapOut` 时，
     `hbrW`（`RejB (B.swapOut) y ↔ y ∈ W`）**当且仅当** `B` 在**plain（无 oracle）**
     跑动上「干净地在家接受」恰好 `W`。这是把「取判定机 `swapHalt`」这一步的全部内容
     摊平（`rejB_swapOut_iff` / `hbrW_swapOut_iff`）。
  §2 **硬化障碍（诚实结论）**：
     * `hbrW ⇒ W = {y | RejB B y}`——`W` 必须是**纯 `TM` 的可拒语言**；
     * `OracleP A` 的判定机是 `OTM (Fin k) (Fin m)`，`m` 任意；而 `RejB` 要
       `TM Qb (Option Bool)`（3 符号）。`Fin 4 ↪ Option Bool` 不存在（基数），
       所以 `swapHalt (M 的底层机)` **不能**无条件塞进 `RejB`。
     * `ODecidesInTime` 说的是 **oracle 跑动**（`orun`），`RejB` 说的是 **plain 跑动**
       （`run`）；两者只有在「判定机不查 oracle」时才一致，这不是 `ODecidesInTime` 能给的。
  §3 装配骨架：给定逐 `W` 的 `hbrW (Bof W) W`，把 V3 结论对 `W` 逐点取，
     得到 `SliceFamilyCorrect A (selW Bof …)`（每个 `W` 用自己的 `B`，无需 `∀W` 的 `hnil`）。
  §4 `selW` 必须依赖 `W`：`Bof` 与 `W` 无关时 `SliceFamilyCorrect` 不可满足（接 L93）。

  判据：零 sorry / 零 admit；公理只 `propext` / `Classical.choice` / `Quot.sound`。
-/

import PvsNP.SliceFamilyHbr
import PvsNP.SliceFamilyPerQ
import PvsNP.CollapseFinal
import PvsNP.AuditVacuity

namespace PvsNP
namespace SliceFamilySelW

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §0 `selW`：`W` 通过 `Bof W` 进入切片机族 -/

/-- **切片机族，逐 `W` 选 `B`**（全局 `d` 版）：把 `Bof W` 塞进 `sliceMachineForAll`。

    `selW Bof l Hof CT d W q = sliceMachineForAll (Bof W) l Hof CT d q`；
    机器族的唯一 `W`-入口是 `B := Bof W`，所以 `W` 真的流进了机器（见 §4 为什么必须如此）。

    这里用**全局 `d`**，而不是 L90 的逐 `q` `D`：V3/`sliceFamilyCorrect_pointwise` 的
    `hspace` 是对 `∀ q` 拿同一个 `d` 陈述的，逐 `q` `D` 需要一个别行的 `v3D`（尚未有，
    见 `NOTES_L95_SELW.md` 的「剩余槽」）。故装配骨架走全局 `d`；逐 `q` 的 `selWD`
    只作定义保留、不作正确性声称。 -/
noncomputable def selW {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (d : ℕ) : Language → ℕ[X] → SliceMachine :=
  fun W q => SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q

/-- `selW` 摊平（`rfl`）。 -/
theorem selW_eq {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (d : ℕ) (W : Language) (q : ℕ[X]) :
    selW Bof l Hof CT d W q
      = SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q := rfl

/-- **逐 `q` `D` 版（L90 形状），仅定义**：正确性需 `v3D`（剩余槽），本文件不作声称。 -/
noncomputable def selWD {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (D : ℕ[X] → ℕ) : Language → ℕ[X] → SliceMachine :=
  fun W q => SliceFamilyPerQ.sliceMachineForAllD (Bof W) l Hof CT D q

/-! ## §1 `Bof := swapOut` 时的 `hbrW` = 「plain 干净接受语言」

`swapOut` 的两个「不变/交换」字段里，`start` 不变、`reject := accept`，
但 Lean 不会自动穿过结构更新做投影归约，先补两条 `rfl` 引理。 -/

@[simp] theorem TM.swapOut_start {Q Γ : Type} (M : TM Q Γ) :
    M.swapOut.start = M.start := rfl

@[simp] theorem TM.swapOut_reject {Q Γ : Type} (M : TM Q Γ) :
    M.swapOut.reject = M.accept := rfl

/- `RejB B y` 是「`B` 从 `homeBlanks start y 1` 出发某步落到 `homeBlanks reject y 1`」。
`B.swapOut` 只换 `accept/reject` 两字段、轨迹逐字不变（`TM.swapOut_run`），
所以 `RejB B.swapOut y` 恰好变成「`B` 在**同一 plain 轨迹**上落到 `homeBlanks accept y 1`」。
这一步把「取判定机 `swapHalt`」的全部内容摊平——没有 oracle、没有 `ODecidesInTime`。 -/

/-- **`swapOut` 版 `RejB` 摊平**：`B.swapOut` 被拒 ⟺ `B` 干净地在家接受。 -/
theorem rejB_swapOut_iff {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (y : List Bool) :
    SliceFamilyLang.RejB B.swapOut y ↔
      ∃ t : ℕ,
        B.run t (PvsNP.EnumLoop.homeBlanks B.start y 1)
          = PvsNP.EnumLoop.homeBlanks B.accept y 1 := by
  unfold SliceFamilyLang.RejB
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [TM.swapOut_run] at ht
    simpa using ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [TM.swapOut_run]
    simpa using ht

/-- **逐 `W` 版 `hbrW` 摊平**：把 §1 的单点等价上升到「对全体 `y`」。 -/
theorem hbrW_swapOut_iff {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (W : Language) :
    (∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB B.swapOut y ↔ y ∈ W))
      ↔ (∀ (m : ℕ) (y : List Bool), y.length = m →
        ((∃ t : ℕ,
            B.run t (PvsNP.EnumLoop.homeBlanks B.start y 1)
              = PvsNP.EnumLoop.homeBlanks B.accept y 1) ↔ y ∈ W)) := by
  simp only [rejB_swapOut_iff]

/-- **内容刻画（诚实性）**：若某台**纯** `TM` `B` 满足 `hbrW`，则
    `W` 逐字就是 `B` 的「被拒语言」`{y | RejB B y}`。

    也就是说：能填 `hbrW` 的 `W` **必须是纯 `TM` 可拒的**（模拟 `B` 即得，是 c.e.）。
    这是 §2 障碍的机器核算版本。 -/
theorem hbrW_eq_rejLang {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (W : Language)
    (h : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W)) :
    W = { y : List Bool | SliceFamilyLang.RejB B y } := by
  ext y
  simp only [Set.mem_ofPred_eq]
  exact (h y.length y rfl).symm

/-! ## §2 硬化障碍：这个接口到底能不能由 `OracleP` 现成给出？

三条机器核算的事实（都是**无条件**、`Fin` 基数色）。

### 2(a) 单个 `B` 服务不了 `OracleP A` 的所有 `W`

`SliceFamilyHbr.hbr_unsat` 原样：若 `B` 与 `W` 无关，则 `hbrW` 对两个不同语言同时成立
就矛盾（`W = Set.univ` 与 `W = ∅` 都在 `OracleP A`）。⇒ **`Bof` 必须随 `W` 变**。 -/

/-- **单个 `B` 不行**：`B` 与 `W` 无关时，`hbrW` 对全部 `W ∈ OracleP A` 恒假。 -/
theorem no_single_B_for_all_W {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (A : List Bool → Bool) :
    ¬ (∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB B y ↔ y ∈ W)) :=
  SliceFamilyHbr.hbr_unsat B A

/-! ### 2(b) 字母表：`RejB` 要 `Option Bool`（3 符号），`OracleP` 的判定机是 `Fin m`（任意）

`OracleP A` 的定义里判定机是 `OTM (Fin k) (Fin m)`，`m` 任意；`RejB` 只收
`TM Qb (Option Bool)`。`Option Bool` 只有 3 个符号，所以 `Fin m ↪ Option Bool`
要求 `m ≤ 3`。`m ≥ 4` 时**连类型都对不上**——`swapHalt (M 的底层机)` 根本不能
被当成 `RejB` 的 `B`。这是「取判定机 `swapHalt`」这条路的第一道硬墙。 -/

/-- `Option Bool` 恰好 3 个符号。 -/
theorem card_optionBool : Fintype.card (Option Bool) = 3 := by
  decide

/-- **没有 `Fin m ↪ Option Bool`（`m ≥ 4`）**：基数不够。 -/
theorem no_inj_fin_optionBool {m : ℕ} (hm : 4 ≤ m) :
    ¬ ∃ e : Fin m → Option Bool, Function.Injective e := by
  rintro ⟨e, he⟩
  have h1 : Fintype.card (Fin m) ≤ Fintype.card (Option Bool) :=
    Fintype.card_le_of_injective e he
  simp only [Fintype.card_fin, card_optionBool] at h1
  omega

/-- 等价地说：`m ≥ 4` 的 `TM Qb (Fin m)` 不能经 `mapSym` 无损搬到 `Option Bool` 上。 -/
theorem no_mapSym_to_optionBool {m : ℕ} (hm : 4 ≤ m) (Γ' : Type) (e : Fin m → Option Bool) :
    ¬ Function.Injective e := by
  intro he
  exact no_inj_fin_optionBool hm ⟨e, he⟩

/-! ### 2(c) oracle 跑动 vs plain 跑动

`ODecidesInTime M A W` 说的是 **`M.orun A`（带 oracle）**；`RejB` 用的是 **`B.run`（无 oracle）**。
`RejB` 的签名里根本没有 `A`，所以 `{y | RejB B y}` 与 `A` 无关。
⇒ 「`ODecidesInTime M A W` ⇒ `hbrW (M.toTM.swapOut) W`」**只有在 `M` 不查 oracle
时才成立**，而「不查 oracle」不是 `ODecidesInTime` 能保证的（这正是相对化本身的内容）。
这条不做机器否证（要证「存在 `M`」就得量化到不可计算语言），
只在 `NOTES_L95_SELW.md` 里把 `hbrW_swapOut_iff` 的内容摊到位。 -/

/-- **明文收口**：`RejB` 对 `A` 完全无感（签名里就没 `A`），所以能填 `hbrW` 的 `W`
只能是**纯 `TM` 可拒**的 `{y | RejB B y}`（`hbrW_eq_rejLang`）。 -/
theorem hbrW_is_plain_language {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (W : Language)
    (h : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W)) :
    W = { y : List Bool | SliceFamilyLang.RejB B y } :=
  hbrW_eq_rejLang B W h

/-! ## §4 `selW` 必须依赖 `W`（否则接 L93 即不可满足）

若 `Bof` 与 `W` 无关（`Bof := fun _ => Bconst`），则 `selW` 退化成 `fun _ q => sel0 q`
（`sel0 q := sliceMachineForAll Bconst … d q`），而 L93 已证这种形状**恒假**
（`sliceFamilyCorrect_const_unsat`）。这正是「`sel` 必须真的依赖 `W`」的机器核算版。 -/

/-- **`Bof` 与 `W` 无关 ⇒ `selW` 版 `SliceFamilyCorrect` 不可满足**（逐字接 L93）。 -/
theorem selW_const_unsat {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bconst : TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (d : ℕ) (A : List Bool → Bool) :
    ¬ SliceFamilyCorrect A (selW (fun _ => Bconst) l Hof CT d) := by
  have hfun : selW (fun _ => Bconst) l Hof CT d
      = (fun (_ : Language) (q : ℕ[X]) =>
          SliceFamilyCoeffs.sliceMachineForAll Bconst l Hof CT d q) := rfl
  rw [hfun]
  exact AuditVacuity.sliceFamilyCorrect_const_unsat A
    (fun q => SliceFamilyCoeffs.sliceMachineForAll Bconst l Hof CT d q)

/-! ## §3 装配骨架：逐 `W` 取 V3，得到 `SliceFamilyCorrect A (selW …)`

V3（`SliceFamilyHbr.sliceFamilyCorrect_v3`）的结论只在**一个** `W` 上，前提里的 `B` 也钉死。
所以这里把 §`selW` 的 `Bof W` 当一个 `W` 一个 `W` 的 `B` 喂进去，**逐点取**：
每个 `W` 用自己的 `hbrW (Bof W) W`，不需要 `∀W` 的 `hnil`。

剩下的槽（逐 `W`）就是 V3 原本的空间/停机/结构槽：`hH`/`hCT`/`hblank`/`hne`/`hsA`/`hsR`/
`hbrW`/`hclean`/`hspace`/`hchain0`/`hnotRejB`（`hl` 是单一）。它们对每台 `Bof W` 都要单独成立。 -/

theorem sliceFamilyCorrect_selW
    {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (d : ℕ) (A : List Bool → Bool)
    (hsteps : Language → List ℕ → ℕ → ℕ) (ctsteps : Language → ℕ → ℕ)
    (hH : ∀ W : Language, W ∈ OracleP A → ∀ coeffs : List ℕ,
      SliceFamilyFront.Station (Hof coeffs) (fun n => SliceFamilyFront.oneEntry n)
        (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps W coeffs))
    (hCT : ∀ W : Language, W ∈ OracleP A →
      SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
        (fun m => EnumChainFull.entryTape (Bof W) l m) (ctsteps W))
    (hblank : ∀ W : Language, W ∈ OracleP A → (Bof W).blank = none)
    (hne : ∀ W : Language, W ∈ OracleP A → (Bof W).reject ≠ (Bof W).accept)
    (hsA : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).accept)
    (hsR : ∀ W : Language, W ∈ OracleP A → (Bof W).start ≠ (Bof W).reject)
    (hl : l ≠ [])
    (hbrW : ∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W))
    (b : ℕ → ℕ)
    (hclean : ∀ W : Language, W ∈ OracleP A → ∀ m : ℕ,
      PvsNP.EnumLoop.CleanHaltsPTB (Bof W) m (b m) 1)
    (hspace : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      1 ≤ q.eval x.length →
      ∀ t ≤ (SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q).T x.length,
        (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM (Bof W) l.length)).run t
            (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM (Bof W) l.length)).init x)).space
          ≤ (SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q).S x.length)
    (hchain0 : ∀ W : Language, W ∈ OracleP A → ∀ (q : ℕ[X]) (x : List Bool),
      q.eval x.length = 0 →
      ¬ ∃ T0, (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM (Bof W) l.length)).run T0
          (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM (Bof W) l.length)).init x)).state
            = ((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
                (PvsNP.EnumChain.chainTM (Bof W) l.length)).accept)
    (hnotRejB : ∀ W : Language, W ∈ OracleP A → ¬ SliceFamilyLang.RejB (Bof W) []) :
    SliceFamilyCorrect A (selW Bof l Hof CT d) := by
  intro W q hW x
  have hv3 :
      ∀ (q : ℕ[X]) (x : List Bool),
        (x ∈ sliceOf W q ↔
          OAcceptsInSpace
            (SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q).M A x
            ((SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q).S x.length)
            ((SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q).T x.length)) :=
    SliceFamilyHbr.sliceFamilyCorrect_v3 (Bof W) l Hof CT d A hW
      (hsteps := hsteps W) (ctsteps := ctsteps W)
      (hH W hW) (hCT W hW) (hblank W hW) (hne W hW) (hsA W hW) (hsR W hW) hl
      (hbrW W hW) b (hclean W hW) (hspace W hW) (hchain0 W hW) (hnotRejB W hW)
  simpa only [selW_eq] using hv3 q x

end SliceFamilySelW
end PvsNP

/-! 公理审计：只应出现 `propext` / `Classical.choice` / `Quot.sound`。 -/
#print axioms PvsNP.SliceFamilySelW.selW_eq
#print axioms PvsNP.SliceFamilySelW.rejB_swapOut_iff
#print axioms PvsNP.SliceFamilySelW.hbrW_swapOut_iff
#print axioms PvsNP.SliceFamilySelW.hbrW_eq_rejLang
#print axioms PvsNP.SliceFamilySelW.no_single_B_for_all_W
#print axioms PvsNP.SliceFamilySelW.card_optionBool
#print axioms PvsNP.SliceFamilySelW.no_inj_fin_optionBool
#print axioms PvsNP.SliceFamilySelW.selW_const_unsat
#print axioms PvsNP.SliceFamilySelW.sliceFamilyCorrect_selW
