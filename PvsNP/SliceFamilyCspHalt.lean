/-
# L94 · `hCsp` 与 `hhalt` 两条命名槽的实例化（`NOTES_L94_CSPHALT.md`）

L90（`SliceFamilyPerQ.lean`）把 `hspace` 在逐 `q` 指数下装配成只剩三条**命名槽**：
`hPsp`（泛 `q` 前端空间，**真缺口**，本文件不碰）、`hCsp`（链从交接带的空间）、
`hhalt`（整链在 `frontSteps + 1 + s` 已停机）。本文件把后两条填掉。

## 做法（全部机械，零 sorry / 零假定理）

1. **`hCsp_perQ`**：`ChainFront` 的 `export` 字段就是那条 `PaddedTape`
   （「交接带与 `entryTape` 只差远端空白」）—— **不需要额外补实例**，
   `sliceChainFront` 已经产出它。于是 L59 `chainTM_space_padded_entry` 直接可用：
   理想链 `≤ n^normE + normE`、交接带格数 `≤ |x|^e + e`（正是 `hPsp`），
   两段相加 `≤ n^(normE+e+1) + (normE+e+1)`（`pow_add_pow_add_le`）。
2. **`hhalt_perQ`**：`ChainFront` + 理想链在 `s` 步已停机 ⇒ 复合机在 `p x + 1 + s` 已停机
   （L? `SliceFamilyV2.seq_chain_halted_of_ideal`，即 V2 §2 的 `hhalt` 桥）。
   只要把前端机的 `export` 与理想入口的 `Padded` 对上即可 —— 已对上，一条 `simpa`。
3. **`hspace_normE_filled`**：把 `hideal`（L90 `chainTM_space_le_normE_restricted`，
   由 `Witness` + 数值供给）与 `hih`（L80 `chainTM_ideal_halted_budget_restricted`）
   灌进去，得到逐 `t ≤ T` 的空间界。

## ⚠️ 一处**诚实的设计说明**：指数是 `normE + e + 1`，不是裸 `normE`

L59 的 `chainTM_space_padded_entry` 给的是 **加法**：
`space(链从交接带) ≤ space(链从理想入口) + 交接带格数`。
L90 的理想链界 `≤ n^normE + normE` 已经把 `normE` 这一档**用完**了，
再往上加 `n^e + e` 只能靠「指数留一档」吸收：
`(n^normE + normE) + (n^e + e) ≤ n^(normE+e+1) + (normE+e+1)`（`dT5, e ≥ 1`）。
所以本文件的 `hspace` 右端是 `S n = n^(N) + N`，`N := normE (coeffsOf q) tab + e + 1`。

这不是「偷换目标」：`sliceMachineForAllD` 的 `d` 本来就逐 `q` 自由
（`sliceMachineForAllD_S : .S n = n ^ (D q) + D q` 对**任意** `D` 成立），
取 `D q := normE (coeffsOf q) tab + e + 1` 即可，逐 `q` 复现同一个 `S`。
若要**严格**保留裸 `normE`，需要把 `SliceFamilyNorm.pow_le_norm_core` 的末段
重证成 `encLen^dT5 + dT5 + (n^e + e) ≤ n^normE + normE`（core 内部实际达到的指数
是 `normE - dT5`，有一档 `dT5` 的余量），但那是 `Norm` 那边的新算术，
不在本文件的机械接线范围内 —— 明确记为**未做**。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyPerQ
import PvsNP.SliceFamilyChainSpace
import PvsNP.SliceFamilyV2

namespace PvsNP
namespace SliceFamilyCspHalt

open Polynomial
open PvsNP.SliceFamilyNorm (normE normE_of)
open PvsNP.SliceFamilyCoeffs (coeffsOf polyEval_coeffsOf)
open PvsNP.EnumChain (chainTM)
open PvsNP.EnumChainFull (ChainFront PaddedTape entryTape)
open PvsNP.SliceFamilyBC2 (Witness)
open PvsNP.EnumLoop (encInput)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 1. 算术：`1 ≤ normE`（`coeffsOf q` 非空用） -/

/-- `normE cs tab ≥ 1`（只要 `cs` 非空）：`normE_of` 自带 `(L+1)*dT5 + dT5` 两项，
`dT5 ≥ 2`。 -/
theorem one_le_normE {cs : List ℕ} {tab : List Bool} (hcs : 0 < cs.length) :
    1 ≤ normE cs tab := by
  have hd2 : 2 ≤ PvsNP.T5.dT5 := PvsNP.T5.two_le_dT5
  have h2 : 2 ≤ (cs.length + 1) * PvsNP.T5.dT5 := by
    calc 2 = 1 * 2 := by norm_num
      _ ≤ (cs.length + 1) * PvsNP.T5.dT5 :=
          Nat.mul_le_mul (by omega) hd2
  unfold normE normE_of
  omega

/-- `coeffsOf q` 非空（`natDegree + 1 ≥ 1`）。 -/
theorem coeffsOf_pos (q : ℕ[X]) : 0 < (coeffsOf q).length := by
  rw [PvsNP.SliceFamilyCoeffs.coeffsOf_length]; omega

/-! ## 2. `hCsp`：链从交接带起跑的空间（`ChainFront` 的 `export` 直接给 `PaddedTape`）

下面这条就是 L59 `chainTM_space_padded_entry` 的 `hspace` 形：理想入口 `≤ n^normE + normE`
（L90 已证）、交接带格数 `≤ |x|^e + e`（`hPsp`），加法吸收到 `n^(normE+e+1)`。 -/
theorem hCsp_perQ {Qb QH QCT : Type} [DecidableEq Qb] [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s e : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hfront : ChainFront B l (fun y => EvalPolyTM.polyEval (coeffsOf q) y.length)
      (fun _ => True) (SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT)
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps))
    (hideal : ∀ j ≤ s, ((chainTM B l.length).run j
      ((chainTM B l.length).init
        (encInput (EvalPolyTM.polyEval (coeffsOf q) x.length) (l.flatMap CodeBits.unary)
          (List.replicate (EvalPolyTM.polyEval (coeffsOf q) x.length) false)))).space
      ≤ x.length ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
          + normE (coeffsOf q) (l.flatMap CodeBits.unary))
    (he : 1 ≤ e)
    (hPsp : ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).run
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x)
      ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e) :
    ∀ j ≤ s,
      ((chainTM B l.length).run j
        (PvsNP.SliceFamilyPerQ.handoffCfg B l Hof CT hsteps ctsteps q x)).space
        ≤ x.length ^ (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1)
          + (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1) := by
  obtain ⟨-, hexp⟩ := hfront
  obtain ⟨L, a, R, hrunP, hpad, -⟩ := hexp x trivial
  -- 交接带格数 = 前端最后一步的格数 ≤ `|x|^e + e`（`hPsp`）
  have hBf : L.length + 1 + R.length ≤ x.length ^ e + e := by
    have h := hPsp
    rw [hrunP] at h
    simpa [Cfg.space] using h
  intro j hj
  -- 链从交接带 ≤ 理想链 + 交接带格数
  have hb := PvsNP.SliceFamilyChainSpace.chainTM_space_padded_entry B l
    (m := EvalPolyTM.polyEval (coeffsOf q) x.length)
    (Bsp := x.length ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
      + normE (coeffsOf q) (l.flatMap CodeBits.unary)) (N := s) hideal hpad hj
  -- 加法吸收
  have hone : 1 ≤ normE (coeffsOf q) (l.flatMap CodeBits.unary) :=
    one_le_normE (cs := coeffsOf q) (coeffsOf_pos q)
  have hsum : (x.length ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
        + normE (coeffsOf q) (l.flatMap CodeBits.unary)) + (L.length + 1 + R.length)
      ≤ x.length ^ (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1)
        + (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1) := by
    refine le_trans (Nat.add_le_add_left hBf _) ?_
    exact PvsNP.SliceFamilyV2.pow_add_pow_add_le hone he le_rfl
  have hgoal : ((chainTM B l.length).run j
      (PvsNP.SliceFamilyPerQ.handoffCfg B l Hof CT hsteps ctsteps q x)).space
      = ((chainTM B l.length).run j (⟨(chainTM B l.length).start, L, a, R⟩ :
          Cfg _ (Option Bool))).space := by
    simp only [PvsNP.SliceFamilyPerQ.handoffCfg, hrunP]
  rw [hgoal]
  exact le_trans hb hsum

/-! ## 3. `hhalt`：理想链停机 ⇒ 复合机停机（V2 §2 桥，`ChainFront` 的 `Padded` 对上） -/
theorem hhalt_perQ {Qb QH QCT : Type} [DecidableEq Qb] [DecidableEq QH] [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hfront : ChainFront B l (fun y => EvalPolyTM.polyEval (coeffsOf q) y.length)
      (fun _ => True) (SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT)
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps))
    (hih : (chainTM B l.length).halted
      ((chainTM B l.length).run s
        ((chainTM B l.length).init
          (encInput (EvalPolyTM.polyEval (coeffsOf q) x.length) (l.flatMap CodeBits.unary)
            (List.replicate (EvalPolyTM.polyEval (coeffsOf q) x.length) false))))) :
    (PvsNP.SliceFamilyPerQ.fullTM B l Hof CT q).halted
      ((PvsNP.SliceFamilyPerQ.fullTM B l Hof CT q).run
        (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s)
        ((PvsNP.SliceFamilyPerQ.fullTM B l Hof CT q).init x)) := by
  simpa [PvsNP.SliceFamilyPerQ.fullTM] using
    PvsNP.SliceFamilyV2.seq_chain_halted_of_ideal (B := B) (l := l)
      (mOf := fun y => EvalPolyTM.polyEval (coeffsOf q) y.length)
      (P := SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT)
      (p := SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps)
      (dom := fun _ => True) hfront trivial (s := s) hih

/-! ## 4. 装配：`hspace`（逐 `q`，只剩 `hPsp` 一条槽）

`hideal` 由 L90 `chainTM_space_le_normE_restricted`（吃 `Witness` + 数值）供给，
`hih` 由 L80 `chainTM_ideal_halted_budget_restricted` 供给，
`hCsp`/`hhalt` 是 §2/§3，剩下的**唯一**机器语义槽是前端空间 `hPsp`。 -/
theorem hspace_normE_filled {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {e : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => entryTape B l m) ctsteps)
    (a : Bool) (as : List Bool) (htab : l.flatMap CodeBits.unary = a :: as) (hl : l ≠ [])
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    {b C E0 : ℕ}
    (hb : b + 2 * q.eval x.length + 7 ≤ C * (q.eval x.length) ^ E0)
    (W : Witness B b (q.eval x.length))
    (hm : 1 ≤ q.eval x.length) (hn : 1 ≤ x.length) (he : 1 ≤ e)
    (hPsp : ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).run
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x)
      ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e)
    (T : ℕ) :
    ∀ t ≤ T,
      ((PvsNP.SliceFamilyPerQ.fullTM B l Hof CT q).run t
        ((PvsNP.SliceFamilyPerQ.fullTM B l Hof CT q).init x)).space
        ≤ x.length ^ (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1)
          + (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1) := by
  -- 步数上界：L90 / L80 受限版的显式预算
  let Nq : ℕ := (q.eval x.length + 1) + (l.sum + l.length) + 1
    + ((2 * (q.eval x.length) + 2) + 1 + (2 ^ (q.eval x.length) * (C * (q.eval x.length) ^ E0)))
  -- `ChainFront`：由 `sliceChainFront` 机检（前端站 + `CT` 站）
  have hfront : ChainFront B l (fun y => EvalPolyTM.polyEval (coeffsOf q) y.length)
      (fun _ => True) (SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT)
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps) := by
    simpa [PvsNP.SliceFamilyCoeffs.polyEval_coeffsOf] using
      PvsNP.SliceFamilyFront.sliceChainFront B l (coeffsOf q) (Hof (coeffsOf q)) CT hH hCT
  -- `hideal`：L90 链槽（`q.eval` 形 → 摊平到 `polyEval` 形）
  have hideal : ∀ j ≤ Nq, ((chainTM B l.length).run j
      ((chainTM B l.length).init
        (encInput (EvalPolyTM.polyEval (coeffsOf q) x.length) (l.flatMap CodeBits.unary)
          (List.replicate (EvalPolyTM.polyEval (coeffsOf q) x.length) false)))).space
      ≤ x.length ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
          + normE (coeffsOf q) (l.flatMap CodeBits.unary) := by
    intro j hj
    have h := PvsNP.SliceFamilyPerQ.chainTM_space_le_normE_restricted B (q.eval x.length) hm
      l hl a as htab hblank hne hb W q x.length hn rfl j hj
    simpa [PvsNP.SliceFamilyCoeffs.polyEval_coeffsOf] using h
  -- `hih`：L80 理想停机
  have hih : (chainTM B l.length).halted
      ((chainTM B l.length).run Nq
        ((chainTM B l.length).init
          (encInput (EvalPolyTM.polyEval (coeffsOf q) x.length) (l.flatMap CodeBits.unary)
            (List.replicate (EvalPolyTM.polyEval (coeffsOf q) x.length) false)))) := by
    have h := PvsNP.SliceFamilyBC2.chainTM_ideal_halted_budget_restricted B (q.eval x.length) hm
      l hl a as htab hblank hne hb W (s := Nq) le_rfl
    simpa [PvsNP.SliceFamilyCoeffs.polyEval_coeffsOf] using h
  -- 前端空间抬到 `n^(normE+e+1)`
  have harith : x.length ^ e + e
      ≤ x.length ^ (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1)
        + (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1) :=
    PvsNP.SliceFamilyV2.pow_add_le_pow_add he (by omega)
  -- `s := Nq` 步内整链 ≤ `n^N + N`
  have hbound := PvsNP.SliceFamilySpace.sliceMachineForAll_frontChain_space
    B l Hof CT q x (s := Nq)
    (Bsp := x.length ^ (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1)
      + (normE (coeffsOf q) (l.flatMap CodeBits.unary) + e + 1))
    hH hCT (le_trans hPsp harith)
    (fun j hj => by
      simpa only [PvsNP.SliceFamilyPerQ.handoffCfg] using
        hCsp_perQ B l Hof CT q x (s := Nq) (e := e) hfront hideal he hPsp j hj)
  exact PvsNP.SliceFamilySpace.space_all_steps_of_halted _ x hbound
    (hhalt_perQ B l Hof CT q x (s := Nq) hfront hih) T

/-! ## 5. 公理审计 -/

#print axioms PvsNP.SliceFamilyCspHalt.hCsp_perQ
#print axioms PvsNP.SliceFamilyCspHalt.hhalt_perQ
#print axioms PvsNP.SliceFamilyCspHalt.hspace_normE_filled

end SliceFamilyCspHalt
end PvsNP
