/-
# L90 · `d` 逐 `q`：`sliceMachineForAllD` + 空间槽的逐 `q` 指数

## 为什么（`NOTES_L86_NORM.md`）

L86 机检了 **不存在全局 `E`**：`normE` 的指数是数据相关的显式式子
`normE cs tab = (2*(cs.sum+1)+2+|tab|)^((|cs|+1)*dT5) + (|cs|+1)*dT5 + dT5`，
对 `q = X^(d+1)` 这类反例，任何固定 `E` 都不够（`no_uniform_norm`）。

但 `SliceMachine.d` 本来是**每台机一个字段**（`FinalBGS.lean` 的 `structure SliceMachine`），
而 `sel W q` 逐 `q` 选机 ⇒ `d` 应当**逐 `q` 变化**。V3 签名把 `(d : ℕ)` 当全局参数
传给 `sliceMachineForAll`，这才是错的落点。

## 本文件交付（零 sorry / 零假定理，不改任何已存在 `.lean`）

1. `sliceMachineForAllD`：`D : ℕ[X] → ℕ`，`q ↦ sliceMachineFront … (D q)`，
   配套 `_k/_alph/_m/_d/_S/_T`（全部 `rfl`）与 `sliceMachineForAllD_eq`；
2. `sliceMachineForAllD_OAccepts_iff`：逐 `q` 的摊平桥（直接由 L52 的全局版以 `d := D q` 得到）；
3. **`chainTM_space_le_normE_restricted`**：链槽（理想入口）在**逐 `q` 指数**
   `n ^ normE (coeffsOf q) tab + …` 下的已证空间界 —— L80 `chainTM_space_le_dT5_restricted`
   ▸ L86 算术桥 `q_encInput_le`，**没有任何槽**；
4. `hspace_perQ_pad` / `hspace_normE`：`hspace` 形状逐 `q` 指数，硬件前提只剩
   前端空间 `hPsp`、交接链空间 `hCsp`、停机 `hhalt` 三个**命名槽**（与 V2 §4 同构，
   只是把全局 `d` 换成 `D q`）。⚠️ 前端空间（泛 `q`）仍是真缺口 —— L66 只有两系数版，
   本文件**不假装**填了它（见 `NOTES_L90_DPERQ.md` §3）。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyNorm
import PvsNP.SliceFamilyBC2
import PvsNP.SliceFamilySpace

namespace PvsNP
namespace SliceFamilyPerQ

open Polynomial
open PvsNP.SliceFamilyNorm (normE q_encInput_le)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_OAccepts_iff)
open PvsNP.SliceFamilySpace (pow_le_pow_of_le)
open PvsNP.SliceFamilyBC2 (Witness)
open PvsNP.EnumChain (chainTM)
open PvsNP.EnumLoop (encInput)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. 定义：`d` 换成逐 `q` 的函数 -/

/-- **`ℕ[X] → SliceMachine`，`d` 逐 `q`**：
`q ↦ 前端机(B, l, Hof (coeffsOf q), CT) + 枚举链`，指数取 `D q`。
与 `sliceMachineForAll` 只差 `d` 这一处（后者把 `d` 提到外面当常数）。 -/
noncomputable def sliceMachineForAllD {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) : ℕ[X] → SliceMachine :=
  fun q => SliceFamilyFront.sliceMachineFront B l (Hof (coeffsOf q)) CT (D q)

/-- `sliceMachineForAllD D q` 与「把 `d := D q` 塞进全局版」定义相等（`rfl`）。 -/
theorem sliceMachineForAllD_eq {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X]) :
    sliceMachineForAllD B l Hof CT D q = sliceMachineForAll B l Hof CT (D q) q := rfl

@[simp] theorem sliceMachineForAllD_k {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X]) :
    (sliceMachineForAllD B l Hof CT D q).k
      = Fintype.card (SliceFamilyFront.FrontState QH QCT Qb l) + 1 := rfl

@[simp] theorem sliceMachineForAllD_m {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X]) :
    (sliceMachineForAllD B l Hof CT D q).m = 3 := rfl

@[simp] theorem sliceMachineForAllD_d {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X]) :
    (sliceMachineForAllD B l Hof CT D q).d = D q := rfl

/-- 空间预算（`SliceMachine.S` 的定义体），指数逐 `q`。 -/
@[simp] theorem sliceMachineForAllD_S {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X]) (n : ℕ) :
    (sliceMachineForAllD B l Hof CT D q).S n = n ^ (D q) + D q := rfl

/-- 步数预算，指数逐 `q`。 -/
@[simp] theorem sliceMachineForAllD_T {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X]) (n : ℕ) :
    (sliceMachineForAllD B l Hof CT D q).T n
      = configCount (Fintype.card (SliceFamilyFront.FrontState QH QCT Qb l) + 1) 3 (n ^ (D q) + D q) :=
  rfl

/-- **逐 `q` 的 `OAcceptsInSpace` 摊平**：与 L52 的全局 `d` 版同一条桥，
把 `d` 换成 `D q`（`sliceMachineForAllD` 的定义式给出）。 -/
theorem sliceMachineForAllD_OAccepts_iff {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (D : ℕ[X] → ℕ) (q : ℕ[X])
    (A : List Bool → Bool) (x : List Bool) (S T : ℕ) :
    OAcceptsInSpace (sliceMachineForAllD B l Hof CT D q).M A x S T ↔
      ((((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).seq (chainTM B l.length)).run T
          (((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).seq
            (chainTM B l.length)).init x)).state
        = ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).seq (chainTM B l.length)).accept ∧
       ∀ t ≤ T, (((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).seq
            (chainTM B l.length)).run t
          (((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).seq
            (chainTM B l.length)).init x)).space ≤ S) := by
  simpa only [sliceMachineForAllD, sliceMachineForAll, PvsNP.EnumChain.chainTM]
    using sliceMachineForAll_OAccepts_iff B l Hof CT (D q) q A x S T

/-! ## 2. 链槽：理想入口，逐 `q` 指数（已证，无槽）

`chainTM_space_le_dT5_restricted`（L80/BC2）给
`space ≤ |encInput m tab 0^m| ^ dT5 + dT5`；
`q_encInput_le`（L86）把 `|encInput (q.eval n) tab 0^m|` 换成 `n ^ normE (coeffsOf q) tab`。
两段接上，链槽就在逐 `q` 指数下成立。 -/

/-- **链槽（逐 `q` 指数，`n = |x|` 口径）**：`Witness` 给出枚举停机见证后，
`chainTM` 从理想入口跑 `i ≤ s` 步的空间被 `n ^ normE (coeffsOf q) tab + …` 盖住
（`m = q.eval n`、`tab = l.flatMap CodeBits.unary`）。 -/
theorem chainTM_space_le_normE_restricted {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept) {b C E0 : ℕ}
    (hb : b + 2 * m + 7 ≤ C * m ^ E0) (W : Witness B b m)
    (q : ℕ[X]) (n : ℕ) (hn : 1 ≤ n) (hmeq : m = q.eval n) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 + (2 ^ m * (C * m ^ E0))),
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ n ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
            + normE (coeffsOf q) (l.flatMap CodeBits.unary) := by
  intro i hi
  have h1 := PvsNP.SliceFamilyBC2.chainTM_space_le_dT5_restricted (D := E0)
    B m hm l hl a as htab hblank hne hb W i hi
  have h2 : (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5
      ≤ n ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
          + normE (coeffsOf q) (l.flatMap CodeBits.unary) := by
    rw [hmeq]
    exact q_encInput_le q (l.flatMap CodeBits.unary) n hn
  exact le_trans h1 h2

/-! ## 3. 算术：`x^e + e ≤ x^D + D`（`1 ≤ e`、`e + 2 ≤ D`） -/

theorem pow_add_le_pow_add {n e D : ℕ} (he : 1 ≤ e) (hD : e + 2 ≤ D) :
    n ^ e + e ≤ n ^ D + D := by
  have heD : e ≤ D := by omega
  exact Nat.add_le_add (pow_le_pow_of_le heD he) heD

/-! ## 4. `hspace` 形状，逐 `q` 指数

`SliceFamilySpace.sliceMachineForAll_frontChain_space` 吃**任意** `Bsp`
（`hPsp`/`hCsp` 都只要 `≤ Bsp`），所以把 `Bsp := x.length ^ (D q) + D q` 一塞，
滞回 `+e` 形的两个槽，再 `space_all_steps_of_halted` 冻结到任意 `T` 步。
**这就是 `hspace` 在逐 `q` 指数下的已证装配**：剩余前提只有 `hPsp`/`hCsp`/`hhalt`。 -/


/-- 前端交出带子后、链起跑的那个格局（`hCsp` 里反复出现的四元组）。
状态取链的起点，带子就是前端最后一步的带子（同一块带子）。 -/
noncomputable def handoffCfg {Qb QH QCT : Type} [DecidableEq Qb] [DecidableEq QH]
    [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (hsteps ctsteps : ℕ → ℕ)
    (q : ℕ[X]) (x : List Bool) :
    Cfg (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6))) (Option Bool) :=
  let A := (SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).run
    (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x)
    ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).init x)
  ⟨(chainTM B l.length).start, A.left, A.head, A.right⟩

/-- `hspace` 里的「整链」：前端 `▸` 枚举链（一个 `seq`）。 -/
noncomputable abbrev fullTM {Qb QH QCT : Type} [DecidableEq Qb] [DecidableEq QH]
    [DecidableEq QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) :
    TM ((Fin 6 ⊕ QH ⊕ QCT) ⊕ Fin (l.length + 6) ⊕ Fin 4 ⊕ Qb ⊕ Fin 6) (Option Bool) :=
  (SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).seq (chainTM B l.length)

/-- **`hspace`（逐 `q` 指数）**：`q` 的整链每步空间 `≤ |x| ^ (Dq q) + Dq q`，
前提只有三条**命名槽**（与 V2 §4 同构，`d` 换成 `Dq q`）：

1. `hPsp`：前端跑完 `frontSteps` 步时带子 `≤ |x|^e + e`；
2. `hCsp`：枚举链从交接带跑 `s` 步时带子 `≤ |x|^e + e`；
3. `hhalt`：整链在 `frontSteps + 1 + s` 步已停机（`space_all_steps_of_halted` 用）；
算术 `1 ≤ e`、`e + 2 ≤ Dq q` 把 `+e` 吸进指数。 -/
theorem hspace_perQ_pad {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (Dq : ℕ[X] → ℕ) (q : ℕ[X]) (x : List Bool) {s e : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => PvsNP.EnumChainFull.entryTape B l m) ctsteps)
    (he : 1 ≤ e) (hD : e + 2 ≤ Dq q)
    (hPsp : ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).run
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x)
      ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e)
    (hCsp : ∀ j ≤ s,
      ((chainTM B l.length).run j (handoffCfg B l Hof CT hsteps ctsteps q x)).space
        ≤ x.length ^ e + e)
    (hhalt : (fullTM B l Hof CT q).halted
      ((fullTM B l Hof CT q).run
        (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s)
        ((fullTM B l Hof CT q).init x)))
    (T : ℕ) :
    ∀ t ≤ T,
      ((fullTM B l Hof CT q).run t ((fullTM B l Hof CT q).init x)).space
        ≤ x.length ^ (Dq q) + Dq q := by
  have harith : x.length ^ e + e ≤ x.length ^ (Dq q) + Dq q := pow_add_le_pow_add he hD
  have hbound := PvsNP.SliceFamilySpace.sliceMachineForAll_frontChain_space
    B l Hof CT q x (s := s) (Bsp := x.length ^ (Dq q) + Dq q) hH hCT
    (le_trans hPsp harith) (fun j hj => le_trans (hCsp j hj) harith)
  exact PvsNP.SliceFamilySpace.space_all_steps_of_halted _ x hbound hhalt T

/-- **`hspace_normE`**：取 `Dq q := normE (coeffsOf q) (l.flatMap CodeBits.unary)`
—— 正是 `sliceMachineForAllD` 的 `S`（`sliceMachineForAllD_S`），逐 `q` 复现 `hspace` 右端。 -/
theorem hspace_normE {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
    [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s e : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => PvsNP.EnumChainFull.entryTape B l m) ctsteps)
    (he : 1 ≤ e) (hD : e + 2 ≤ normE (coeffsOf q) (l.flatMap CodeBits.unary))
    (hPsp : ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).run
      (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x)
      ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e)
    (hCsp : ∀ j ≤ s,
      ((chainTM B l.length).run j (handoffCfg B l Hof CT hsteps ctsteps q x)).space
        ≤ x.length ^ e + e)
    (hhalt : (fullTM B l Hof CT q).halted
      ((fullTM B l Hof CT q).run
        (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s)
        ((fullTM B l Hof CT q).init x)))
    (T : ℕ) :
    ∀ t ≤ T,
      ((fullTM B l Hof CT q).run t ((fullTM B l Hof CT q).init x)).space
        ≤ x.length ^ normE (coeffsOf q) (l.flatMap CodeBits.unary)
          + normE (coeffsOf q) (l.flatMap CodeBits.unary) :=
  hspace_perQ_pad (Dq := fun q => normE (coeffsOf q) (l.flatMap CodeBits.unary))
    B l Hof CT q x hH hCT he hD hPsp hCsp hhalt T

end SliceFamilyPerQ
end PvsNP
