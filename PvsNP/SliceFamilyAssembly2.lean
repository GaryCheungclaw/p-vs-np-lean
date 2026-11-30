/-
# L64 · 整链装配：`H` 站 ▸ `CT` 站 ▸ 枚举链，一台机

## 这是什么

`SliceFamilyFront` 把整前端 `frontTM = unaryTM ▸ (H ▸ CT)` 的**接口**固定成两个
`Station` 槽（`hH`、`hCT`），但两段真机当时都没落。`SliceFamilyH`（L42）现在把
`H`（`oneEntry n ↦ oneEntry (polyEval [c₀,c₁] n)`）**真机落地**了：
`HStation c0 c1`。

本文件做的事只有一件：**把 `H` 真填进去，把 `CT` 留成唯一一个明写的待填槽**，
顺手把整链的步数与空间账拼出来。

## 交付

| 名字 | 内容 | 依赖 |
|---|---|---|
| `frontStation` | 前端站 `H ▸ CT`（`H` 真填，`CT` 吃假设）| `HStation` + `Station.comp` |
| `frontStation_run` | 它的精确出口（`ctsteps` 步内接受、出口带 `entryTape`）| 同上 |
| `frontInitStation` | **从输入 `x` 起**的接口：`unaryTM ▸ (H ▸ CT)`，`In = 1^{|x|}` 侧已真填 | `InitStation.comp` |
| `frontInitStation_run` | 从真 `TM.init x` 起的精确轨迹 | `init_ofTap` |
| `frontChainFront` | **`ChainFront` 实例**（`mOf x = polyEval [c₀,c₁] |x|`）| `sliceChainFront` |
| `wholeChain_accepts_iff` | **整链判定**：接受 ⟺ 存在长度 `c₀+c₁|x|` 的被拒候选 | `chainFront_accept_iff` |
| `wholeChain_run_steps` | **整链步数 = 前端 + 1 + 链**（相加，不是取 max）| `rfl` |
| `frontChain_space_le_max` | **整链空间 `max` 账**：两段各装进 `A`/`C` ⇒ 全程 `≤ max A C` | `frontChain_space_le` |
| `wholeChain_space_le_max` | 上一行套到本装配的具体前端上 | 同上 |
| `wholeChain_space_le_handoff` | 空间账再进一步：**`hCsp` 自动填**，结果 `≤ Bsp0 + Bf` | L59 `frontChain_space_le_handoff` |
| `frontCard_HTM` | `K'` 的具体值：`6 + (c₀+c₁+35) + |QCT|` | `KHh_eq` |

## 待填槽（不许当成已填）

1. **`ctStation`**（站 C+T 的 `Station`）：本文件里它是 `frontStation` /
   `frontChainFront` / `wholeChain_*` 的**显式参数** `hCT`：
   ```
   hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps
   ```
   等 `SliceFamilyCT` 线交 `ctTM (tabOf l) hL` 的 `Station`，这里把
   `CT := ctTM (tabOf l) hL`、`ctsteps := ctSteps (tabOf l).length` 一插即可。
2. **`hPsp`**（前端空间账）：`wholeChain_space_le_max` 的参数 `hPsp`。
3. **`hCsp`**（链段空间账）：`wholeChain_space_le_max` 的参数 `hCsp`。
   ⚠️ 在 `wholeChain_space_le_handoff`（L59 的 `frontChain_space_le_handoff`）里
   这个槽**已自动填**，只剩 `hPsp` + `hideal`（链自身理想空间界）。

判据：零 sorry / 零 admit；`#print axioms` 只出 `propext/Classical.choice/Quot.sound`。
-/

import PvsNP.SliceFamilyFront
import PvsNP.SliceFamilyH
import PvsNP.SliceFamilySpace
import PvsNP.SliceFamilyChainSpace

namespace PvsNP
namespace SliceFamilyAssembly2

open PvsNP.EnumChainFull (Triple ofTap tap PaddedTape ChainFront entryTape
  chainFront_accept_iff)
open PvsNP.SliceFamilyFront (Station oneEntry frontTM frontSteps frontCard)
open PvsNP.SliceFamilyH (HTM HStation hHSteps KHh KHh_eq MQ MA polyEval_pair)
open PvsNP.SliceFamilySpace (frontChain_space_le)
open PvsNP.SliceFamilyChainSpace (frontChain_space_le_handoff)
open PvsNP.EnumLoop (encInput)
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ### 0. `DecidableEq` 的浅层实例

`HTM`/`frontTM` 的状态类型是 4–5 层嵌套的 `Sum`，类搜索在深层嵌套上会超限
（`synthInstanceFailed`，即使各叶子的实例都在）。这里把中间层显式登记成
`local instance`，搜索只需再看一层。 -/

local instance instDE_MQMA (c0 c1 : ℕ) : DecidableEq (MQ c1 ⊕ MA c0) :=
  inferInstance

local instance instDE_Hstate (c0 c1 : ℕ) :
    DecidableEq ((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) := inferInstance

local instance instDE_HCT (c0 c1 : ℕ) {QCT : Type} [DecidableEq QCT] :
    DecidableEq (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) ⊕ QCT) := inferInstance

local instance instDE_front (c0 c1 : ℕ) {QCT : Type} [DecidableEq QCT] :
    DecidableEq (Fin 6 ⊕ (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10) ⊕ QCT)) :=
  inferInstance

/-! ## 1. 前端站：`H` 真填，`CT` 吃假设

`Station.comp` 的步数是**相加**（`p n + 1 + q n`），不是取 max：
`Station.comp hM hN : Station (M.seq N) In Out (fun n => p n + 1 + q n)`。
下面 `frontStation` 的步数函数逐字就是「`H` 的 `hHSteps` + 1 + `CT` 的 `ctsteps`」。

`CT` 那一半先过 `Station.pre (fun n => polyEval [c₀,c₁] n)`——把 `CT` 的索引从
「长度 `m`」预复合上 `m = polyEval [c₀,c₁] n`，好与 `H` 的出口带形对上。 -/

theorem frontStation {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps) :
    Station ((HTM c0 c1).seq CT) (fun n => oneEntry n)
      (fun n => entryTape B l (polyEval [c0, c1] n))
      (fun n => hHSteps c0 c1 n + 1 + ctsteps (polyEval [c0, c1] n)) :=
  Station.comp (HStation c0 c1) (Station.pre (fun n => polyEval [c0, c1] n) hCT)

/-- **前端站的精确出口**：`H` 段 `hHSteps` 步、交接 1 步、`CT` 段
`ctsteps (c₀+c₁n)` 步后接受，出口带子是 `entryTape B l (c₀+c₁n)` 的空白加宽版。 -/
theorem frontStation_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (n : ℕ) :
    (((HTM c0 c1).seq CT).run
        (hHSteps c0 c1 n + 1 + ctsteps (polyEval [c0, c1] n))
        (ofTap ((HTM c0 c1).seq CT).start (oneEntry n))).state
        = ((HTM c0 c1).seq CT).accept ∧
      PaddedTape (entryTape B l (polyEval [c0, c1] n))
        (tap (((HTM c0 c1).seq CT).run
          (hHSteps c0 c1 n + 1 + ctsteps (polyEval [c0, c1] n))
          (ofTap ((HTM c0 c1).seq CT).start (oneEntry n)))) := by
  obtain ⟨L, a, R, hrun, hpad⟩ := (frontStation B l c0 c1 CT hCT).exit n
  rw [hrun]
  exact ⟨rfl, hpad⟩

/-- 前端站步数的显式式：`(|x|+3)+1+hSteps+1+(2|x|+4+(2(c₀+c₁|x|)+4)) + 1 + ctsteps`。 -/
theorem frontStation_steps_eq (c0 c1 n : ℕ) {ctsteps : ℕ → ℕ} :
    hHSteps c0 c1 n + 1 + ctsteps (polyEval [c0, c1] n)
      = ((n + 3) + 1 + (PvsNP.SliceFamilyH.hSteps c0 c1 n) + 1
          + (2 * n + 4 + (2 * (c0 + c1 * n) + 4))) + 1 + ctsteps (c0 + c1 * n) :=
  by rw [hHSteps, polyEval_pair]

/-! ## 2. 整前端 ▸ 链：`ChainFront` 实例（`H` 真填）

直接对 `SliceFamilyFront.sliceChainFront` 喂 `HStation c0 c1`，
`CT` 槽原样传出。这就是「一交就能插」的那行。 -/

theorem frontChainFront {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps) :
    ChainFront B l (fun x => polyEval [c0, c1] x.length) (fun _ => True)
      (frontTM (HTM c0 c1) CT)
      (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps) :=
  PvsNP.SliceFamilyFront.sliceChainFront (B := B) (l := l) (coeffs := [c0, c1])
    (H := HTM c0 c1) (CT := CT) (hsteps := hHSteps c0 c1) (ctsteps := ctsteps)
    (HStation c0 c1) hCT

/-! ### 2b. 从输入 `x` 起的接口（`InitStation`）：`In` 就是 `1^{|x|}` 侧

`InitStation`（`SliceFamilyFront` §6）把「从 `TM.init x` 起步」这一层也包了：
`unaryInitStation`（`x ↦ oneEntry |x|`）▸ 上面 `frontStation` 就是整前端从 `x` 起的接口。
这就是第 2 条里「`In x = 1^{|x|}`」那一半：**已真填**。 -/

theorem frontInitStation {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps) :
    PvsNP.SliceFamilyFront.InitStation (frontTM (HTM c0 c1) CT)
      (fun n => entryTape B l (polyEval [c0, c1] n))
      (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps) :=
  PvsNP.SliceFamilyFront.InitStation.comp PvsNP.SliceFamilyFront.unaryInitStation
    (frontStation B l c0 c1 CT hCT)

/-- **从真 `TM.init x` 起的精确轨迹**：`frontSteps x` 步后接受，出口带子是
`entryTape B l (c₀+c₁|x|)` 的空白加宽版；之前的每一步都没停机。 -/
theorem frontInitStation_run {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (x : List Bool) :
    ∃ L a R, (frontTM (HTM c0 c1) CT).run
        (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
        ((frontTM (HTM c0 c1) CT).init x)
        = ⟨(frontTM (HTM c0 c1) CT).accept, L, a, R⟩ ∧
      PaddedTape (entryTape B l (polyEval [c0, c1] x.length)) ⟨L, a, R⟩ ∧
      ∀ j < frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x,
        ((frontTM (HTM c0 c1) CT).run j ((frontTM (HTM c0 c1) CT).init x)).state
          ≠ (frontTM (HTM c0 c1) CT).accept ∧
        ((frontTM (HTM c0 c1) CT).run j ((frontTM (HTM c0 c1) CT).init x)).state
          ≠ (frontTM (HTM c0 c1) CT).reject := by
  obtain ⟨L, a, R, hrun, hpad⟩ :=
    (frontInitStation B l c0 c1 CT hCT).exit x
  refine ⟨L, a, R, ?_, hpad, fun j hj => ?_⟩
  · rwa [← PvsNP.SliceFamilyFront.init_ofTap (frontTM (HTM c0 c1) CT) x] at hrun
  · have hs := (frontInitStation B l c0 c1 CT hCT).safe x j hj
    rwa [← PvsNP.SliceFamilyFront.init_ofTap (frontTM (HTM c0 c1) CT) x] at hs

/-- 整前端空白是 `none`（`unaryTM` 的）——`TM.seq` 交接要用。 -/
theorem frontTM_blank {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps) :
    (frontTM (HTM c0 c1) CT).blank = none :=
  (frontChainFront B l c0 c1 CT hCT).1

/-! ## 3. 整链判定与步数合成（第 2、3 条）

`p` 的语义：`Station.comp` 和 `TM.seq` 都是**相加**——前端 `p x` 步 → 交接 1 步 →
链 `s` 步，共 `p x + 1 + s`。下面是 `rfl` 级的逐字展开，供后面空间账直接引用。 -/

theorem wholeChain_run_steps {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (x : List Bool) (s : ℕ) :
    frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x + 1 + s
      = (PvsNP.ChainFrontUnary.unarySteps x + 1
          + (hHSteps c0 c1 x.length + 1
             + ctsteps (polyEval [c0, c1] x.length))) + 1 + s := rfl

theorem wholeChain_run_steps' {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (x : List Bool) (s : ℕ) :
    frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x + 1 + s
      = (2 * x.length + 4 + 1 + hHSteps c0 c1 x.length + 1
          + ctsteps (c0 + c1 * x.length)) + 1 + s :=
  by rw [PvsNP.SliceFamilyFront.frontSteps_eq', polyEval_pair]

/-- **整链接受判据**：前端（`H` 真填、`CT` 吃假设）▸ 枚举链，从 `TM.init x`
起能到接受态 ⟺ 存在长度 `polyEval [c₀,c₁] |x|` 的被 `B` 拒绝的候选。
前提 `hblank/hne/hsA/hsR/hl` 是 `B` 与 `l` 的形状条件（与前端无关，逐字照
`chainFront_accept_iff` 抄）。`hclean` 是候选枚举的干净停机界。 -/
theorem wholeChain_accepts_iff {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    {x : List Bool} (hm : 1 ≤ polyEval [c0, c1] x.length)
    {b : ℕ} (hclean : PvsNP.EnumLoop.CleanHaltsPTB B (polyEval [c0, c1] x.length) b 1) :
    (∃ T : ℕ, (((frontTM (HTM c0 c1) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).run T
        (((frontTM (HTM c0 c1) CT).seq
          (PvsNP.EnumChain.chainTM B l.length)).init x)).state
        = ((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = polyEval [c0, c1] x.length ∧
          B.run t (PvsNP.EnumLoop.homeBlanks B.start s 1)
            = PvsNP.EnumLoop.homeBlanks B.reject s 1) :=
  chainFront_accept_iff (frontChainFront B l c0 c1 CT hCT) hblank hne hsA hsR hl
    trivial hm hclean

/-! ## 4. 整链空间 `max` 账（第 4 条，L39 未落的那条）

`frontChain_space_le` 给的是「两段各装进同一个 `Bsp` ⇒ 全程装进 `Bsp`」。
把它实例化成 `Bsp := max A C` 就得到**无共同上界、只看两段各自账**的 `max` 形式。 -/

theorem frontChain_space_le_max {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) {x : List Bool} (hx : dom x)
    {s A C : ℕ}
    (hPsp : (P.run (p x) (P.init x)).space ≤ A)
    (hCsp : ∀ j ≤ s, ((PvsNP.EnumChain.chainTM B l.length).run j
      ⟨(PvsNP.EnumChain.chainTM B l.length).start,
        (P.run (p x) (P.init x)).left, (P.run (p x) (P.init x)).head,
        (P.run (p x) (P.init x)).right⟩).space ≤ C) :
    ∀ t ≤ p x + 1 + s,
      ((P.seq (PvsNP.EnumChain.chainTM B l.length)).run t
        ((P.seq (PvsNP.EnumChain.chainTM B l.length)).init x)).space ≤ max A C := by
  refine frontChain_space_le (Bsp := max A C) hfront hx ?_ ?_
  · exact le_trans hPsp (le_max_left _ _)
  · intro j hj
    exact le_trans (hCsp j hj) (le_max_right _ _)

/-- **整链空间 `max` 账（装配版）**：前端（`H` 真填、`CT` 吃假设）的空间 ≤ `A`，
链段空间 ≤ `C` ⇒ 整链 `frontSteps x + 1 + s` 步内全程 `≤ max A C`。
两个空间账 `hPsp`/`hCsp` 是**明写的待填槽**。 -/
theorem wholeChain_space_le_max {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    {x : List Bool} {s A C : ℕ}
    (hPsp : (((frontTM (HTM c0 c1) CT).run
        (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
        ((frontTM (HTM c0 c1) CT).init x)).space) ≤ A)
    (hCsp : ∀ j ≤ s, ((PvsNP.EnumChain.chainTM B l.length).run j
      ⟨(PvsNP.EnumChain.chainTM B l.length).start,
        ((frontTM (HTM c0 c1) CT).run
          (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
          ((frontTM (HTM c0 c1) CT).init x)).left,
        ((frontTM (HTM c0 c1) CT).run
          (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
          ((frontTM (HTM c0 c1) CT).init x)).head,
        ((frontTM (HTM c0 c1) CT).run
          (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
          ((frontTM (HTM c0 c1) CT).init x)).right⟩).space ≤ C) :
    ∀ t ≤ frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x + 1 + s,
      (((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).run t
        (((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).init x)).space
        ≤ max A C :=
  frontChain_space_le_max (frontChainFront B l c0 c1 CT hCT) trivial hPsp hCsp

/-! ### 4b. 空间账再进一步：`hCsp` 自动填（`SliceFamilyChainSpace.frontChain_space_le_handoff`）

`frontChain_space_le_handoff`（L59）已经证明：链从**理想入口** `s` 步内 `≤ Bsp0`
即可推出「从交接带」的链段账 `≤ Bsp0 + Bf`（`Bf` = 前端末端格数）。
所以在本装配上，链段空间槽 **`hCsp` 不再是槽**——只剩 `hPsp` 与
`hideal`（链自身理想空间界，`EnumCandLen` 那块已有的东西）。 -/

theorem wholeChain_space_le_handoff {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (c0 c1 : ℕ)
    {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool)) {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    {x : List Bool} {s Bsp0 Bf : ℕ}
    (hideal : ∀ j ≤ s, ((PvsNP.EnumChain.chainTM B l.length).run j
      ((PvsNP.EnumChain.chainTM B l.length).init
        (encInput (polyEval [c0, c1] x.length) (l.flatMap PvsNP.CodeBits.unary)
          (List.replicate (polyEval [c0, c1] x.length) false)))).space ≤ Bsp0)
    (hPsp : (((frontTM (HTM c0 c1) CT).run
        (frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x)
        ((frontTM (HTM c0 c1) CT).init x)).space) ≤ Bf) :
    ∀ t ≤ frontSteps [c0, c1] (hHSteps c0 c1) ctsteps x + 1 + s,
      (((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).run t
        (((frontTM (HTM c0 c1) CT).seq (PvsNP.EnumChain.chainTM B l.length)).init x)).space
        ≤ Bsp0 + Bf :=
  frontChain_space_le_handoff (frontChainFront B l c0 c1 CT hCT) trivial hideal hPsp

/-! ## 5. `K'` 的具体值：`6 + (c₀+c₁+35) + |QCT|`

`frontCard = 6 + |QH| + |QCT|`，而 `HTM` 的状态数 `KHh = c₀+c₁+35`。 -/

theorem frontCard_HTM (c0 c1 : ℕ) (QCT : Type) [Fintype QCT] :
    frontCard (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10)) QCT
      = (c0 + c1 + 35) + (6 + Fintype.card QCT) := by
  unfold frontCard
  have h1 : Fintype.card (((Fin 5 ⊕ (MQ c1 ⊕ MA c0)) ⊕ Fin 10)) = KHh c0 c1 := by
    simp [KHh, PvsNP.SliceFamilyH.KH, MQ, MA, Fintype.card_sum, Fintype.card_fin]
  rw [h1, KHh_eq]
  omega

/-! ## 6. 自检：槽接上来那一刻，`frontStation` 的类型逐字对上
`sliceChainFront` 的 `hinner`（`H` 真填、`CT` 槽原样）。 -/

example {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (l : List ℕ)
    (c0 c1 : ℕ) {QCT : Type} [DecidableEq QCT] (CT : TM QCT (Option Bool))
    {ctsteps : ℕ → ℕ}
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps) :
    Station ((HTM c0 c1).seq CT) (fun n => oneEntry n)
      (fun n => entryTape B l (polyEval [c0, c1] n))
      (fun n => hHSteps c0 c1 n + 1 + ctsteps (polyEval [c0, c1] n)) :=
  frontStation B l c0 c1 CT hCT

#print axioms frontStation
#print axioms frontStation_run
#print axioms frontInitStation
#print axioms frontInitStation_run
#print axioms frontTM_blank
#print axioms frontChainFront
#print axioms wholeChain_accepts_iff
#print axioms wholeChain_run_steps
#print axioms wholeChain_space_le_max
#print axioms wholeChain_space_le_handoff
#print axioms frontCard_HTM

end SliceFamilyAssembly2
end PvsNP
