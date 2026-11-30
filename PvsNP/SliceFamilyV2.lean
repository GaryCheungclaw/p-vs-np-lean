/-
# L78 · 装配 v2：把 L59/L67/L72/L76 的定理真的接进最终定理

## 本文件做什么

以 L69 的 `sliceFamilyCorrect_final`（`hspace` 显式那版）为底，把**能证的全证掉**：

| 原前提（L69 清单） | 现在 | 出处 |
|---|---|---|
| `hchain0`（零预算链不接受） | **定理**（`hchain0_v2`） | `SliceFamilyChain0.chainFront0_no_accept`（L67） |
| `hfront0`（零预算前端交接） | **定理**（直接内联） | `SliceFamilyFront0.sliceChainFront_zero_hfront0`（L72） |
| `hnil`（`[] ∉ W`） | **定理**（`hnil_all`） | `SliceFamilyFinal.hnil_of_not_rejB_all` + `hbr` + `¬RejB B []` |
| `hhalt`（整链停机） | **定理**（`hhalt_v2`，§2 桥 + `hih`） | 桥 `seq_chain_halted_of_ideal` + L76 的理想停机 |
| `hCsp`（链从交接带空间） | **定理**（`hCsp_v2`，§3） | 桥 `chainTM_hCsp_pad` + `hideal`（L76 `chainTM_space_le_dT5'`） |
| `hspace` | **定理**（`hspace_v2`，§4，非空不再有空洞） | 本节 §4 的 `sliceMachineForAll_space_all_pad` |

## 顺手修掉的 L69 空洞（重要）

`SliceFamilySpace.sliceMachineForAll_space{,_all}` 的 `hPsp`/`hCsp` 是**纯幂**
`|x|^e`。当 `x = []` 时 `0^e = 0`（`e ≥ 1`），而任何真实前端/链在空输入上空间 ≥ 1，
所以 `hPsp`/`hCsp` 在 `x = []` **恒假** ⇒ `sliceFamilyCorrect_final_of_slots` 的前提
整体不可满足（∀ q x 里含 `x = []`、`q.eval 0 ≥ 1` 那些点）⇒ **那条定理是空的**。

本文件全部改用 **`|x|^e + e`** 形（`e ≥ 1` 时在 `x = []` 也给 `e ≥ 1`，可满足），
所以 `sliceFamilyCorrect_v2` 不是空定理。见 §1 `pow_add_const_le`。

## 诚实清单（v2 仍收的前提，一条不少）

**语言半 / 机器接口**：`hH` · `hCT` · `hblank` · `hne` · `hsA` · `hsR` · `hl` ·
`b`+`hclean` · `hbr` · `hnotRejB`（`¬ RejB B []`）。

**空间/停机半（三条真槽，全部带 `1 ≤ q.eval |x|` 守卫）**：

1. `hPsp`：泛 `q` 前端跑完 `frontSteps` 步 ≤ `|x|^e + e`
   —— L66 `SliceFamilyPsp.hPsp` 只给**两系数** `q`（`[c0,c1]`），泛 `q` 未证；
2. `hideal`：理想入口整链 ≤ `|x|^dT5 + dT5`
   —— **可直接由 L76 `chainTM_space_le_dT5'` 填**（需 `hacc`/`k₀`/`hbody`/`hsafe` 等语义见证，
   即「`B` 是多项式判定器」那条线）；本文件只当接口收；
3. `hih`：理想入口整链在 `sfun q x` 步内已停机（`sfun` 是 `q,x` 的函数：步数预算随
   `q.eval |x|` 增长，**不能**用一个全局常数，否则 `hih` 对泛 `q` 必假）
   —— **可直接由 L76 `chainTM_ideal_halted_budget'` 填**（同一套语义见证 + 数值 `hs`）。

**数值**：`1 ≤ e`、`T5.dT5 + e + 3 ≤ d`。

（`hchain0`/`hfront0`/`hnil`/`hhalt`/`hCsp`/`hspace` 已**不在**前提里。）
-/

import PvsNP.SliceFamilyFinal
import PvsNP.SliceFamilyPigeon
import PvsNP.SliceFamilyChain0
import PvsNP.SliceFamilyFront0
import PvsNP.SliceFamilyPsp
import PvsNP.SliceFamilyChainSpace
import PvsNP.EnumChainTMHloop
import PvsNP.EnumChainFull

namespace PvsNP
namespace SliceFamilyV2

open Polynomial
open PvsNP.SliceFamilyFront (Station oneEntry frontTM FrontState frontSteps)
open PvsNP.SliceFamilyCoeffs (coeffsOf sliceMachineForAll sliceMachineForAll_OAccepts_iff
  sliceMachineForAll_S sliceMachineForAll_T)
open PvsNP.EnumChainFull (ChainFront entryTape tap ofTap PaddedTape run_padded ofTap_tap)
open PvsNP.EnumLoop (encInput)
open PvsNP.SliceFamilyFinal (selOf)
open PvsNP (OAcceptsInSpace)

/-! ## 1. 算术：`+e` 形（在 `n = 0` 也可满足） -/

/-- `n^e + e ≤ n^D + D`（`1 ≤ e`、`e + 2 ≤ D`）。与 `three_mul_pow_le_of_le` 同族，
但**右边带常数**，所以 `n = 0` 时不塌成 `0 ≤ 0`。 -/
theorem pow_add_const_le {n e D : ℕ} (he : 1 ≤ e) (hD : e + 2 ≤ D) :
    n ^ e + e ≤ n ^ D + D := by
  have h1 : n ^ e ≤ n ^ D := PvsNP.SliceFamilySpace.pow_le_pow_of_le (by omega) he
  omega

/-- `n^e + e ≤ n^F + F`（`e ≤ F`、`1 ≤ e`）。把指数从 `e` 抬到 `F`（槽换位用）。 -/
theorem pow_add_le_pow_add {n e F : ℕ} (he : 1 ≤ e) (hEF : e ≤ F) :
    n ^ e + e ≤ n ^ F + F := by
  have h1 : n ^ e ≤ n ^ F := PvsNP.SliceFamilySpace.pow_le_pow_of_le hEF he
  omega

/-- **两段相加的 `+` 形吸收**：`n^d + d + (n^e + e) ≤ n^F + F`
（`1 ≤ d`、`1 ≤ e`、`d + e + 1 ≤ F`）。

`n ≥ 2`：`n^d + n^e ≤ 2·n^max ≤ n^(max+1) ≤ n^F`，常数 `d + e ≤ F`；
`n ≤ 1`：两边都是常数，`omega` 一把。 -/
theorem pow_add_pow_add_le {n d e F : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hF : d + e + 1 ≤ F) :
    n ^ d + d + (n ^ e + e) ≤ n ^ F + F := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
      omega
    · rw [Nat.one_pow, Nat.one_pow, Nat.one_pow]; omega
  · have hpos : 0 < n := by omega
    have h1 : n ^ d ≤ n ^ max d e := Nat.pow_le_pow_right hpos (le_max_left _ _)
    have h2 : n ^ e ≤ n ^ max d e := Nat.pow_le_pow_right hpos (le_max_right _ _)
    have h3 : n ^ max d e + n ^ max d e ≤ n ^ (max d e + 1) := by
      calc n ^ max d e + n ^ max d e = 2 * n ^ max d e := (Nat.two_mul _).symm
        _ ≤ n * n ^ max d e := Nat.mul_le_mul_right _ hn
        _ = n ^ (max d e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h4 : n ^ (max d e + 1) ≤ n ^ F := Nat.pow_le_pow_right hpos (by omega)
    omega

/-! ## 2. 桥 A：理想停机 ⇒ 复合机停机（`hhalt` 槽） -/

/-- **`hhalt` 桥**：`ChainFront` 把 `x` 送到整链入口、整链从**理想入口** `s` 步内已停机
⇒ 复合机 `P ▸ chainTM` 在 `p x + 1 + s` 步时已停机。

证明是 `chainFront_accept_iff` 的「停机版」：左半段 `seq_run_inl`、交接 `seq_step_accept`、
右半段 `seq_run_inr_any`；交接带与理想入口只差远端空白（`PaddedTape`），
`run_padded` 给出两边状态沿 run 一致。 -/
theorem seq_chain_halted_of_ideal {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) {x : List Bool} (hx : dom x) {s : ℕ}
    (hih : (EnumChain.chainTM B l.length).halted
      ((EnumChain.chainTM B l.length).run s
        ((EnumChain.chainTM B l.length).init
          (encInput (mOf x) (l.flatMap CodeBits.unary) (List.replicate (mOf x) false))))) :
    (P.seq (EnumChain.chainTM B l.length)).halted
      ((P.seq (EnumChain.chainTM B l.length)).run (p x + 1 + s)
        ((P.seq (EnumChain.chainTM B l.length)).init x)) := by
  obtain ⟨hPblank, hexp⟩ := hfront
  obtain ⟨L, a, R, hrunP, hpad, hsafeP⟩ := hexp x hx
  set C := EnumChain.chainTM B l.length with hC
  have hCblank : C.blank = none := by rw [hC]; exact EnumChain.chainTM_blank B l.length
  have hbl : P.blank = C.blank := by rw [hPblank, hCblank]
  have hpadt : PaddedTape (tap (C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
      (List.replicate (mOf x) false)))) ⟨L, a, R⟩ := by
    rw [hC]; exact hpad
  -- 左半段：`p x` 步内 `P` 没进接受/拒绝
  have hhand : (P.seq C).run (p x) ((P.seq C).init x) = ⟨Sum.inl P.accept, L, a, R⟩ := by
    rw [TM.seq_run_inl P C x (p x) hsafeP, hrunP]
  have hbridge : (P.seq C).step ⟨Sum.inl P.accept, L, a, R⟩ =
      ⟨Sum.inr C.start, L, a, R⟩ :=
    TM.seq_step_accept (M := P) (N := C) L a R
  have hhand1 : (P.seq C).run (p x + 1) ((P.seq C).init x) =
      ⟨Sum.inr C.start, L, a, R⟩ := by
    rw [TM.run_add (m := p x) (n := 1), hhand]; exact hbridge
  have hright : ∀ n : ℕ, (P.seq C).run (p x + 1 + n) ((P.seq C).init x) =
      ⟨Sum.inr (C.run n ⟨C.start, L, a, R⟩).state,
        (C.run n ⟨C.start, L, a, R⟩).left, (C.run n ⟨C.start, L, a, R⟩).head,
        (C.run n ⟨C.start, L, a, R⟩).right⟩ := by
    intro n
    rw [show p x + 1 + n = (p x + 1) + n by omega, TM.run_add, hhand1,
      EnumLoop.seq_run_inr_any P C hbl ⟨C.start, L, a, R⟩ n]
  -- 交接带 ↔ 理想入口：状态一致
  have hstate_eq : ∀ n : ℕ, (C.run n ⟨C.start, L, a, R⟩).state
      = (C.run n (C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
          (List.replicate (mOf x) false)))).state := by
    intro n
    have h := (run_padded C hCblank n C.start hpadt).2
    have hs : (C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
        (List.replicate (mOf x) false))).state = C.start :=
      EnumLoop.init_state C _
    have hof : ofTap C.start (tap (C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
        (List.replicate (mOf x) false)))) = C.init (encInput (mOf x) (l.flatMap CodeBits.unary)
        (List.replicate (mOf x) false)) := by
      rw [← hs]; exact EnumChainFull.ofTap_tap _
    rw [hof] at h
    exact h.symm
  rcases hih with h | h
  · refine Or.inl ?_
    rw [hright s]
    show Sum.inr (C.run s ⟨C.start, L, a, R⟩).state = (P.seq C).accept
    rw [hstate_eq s, h]
    rfl
  · refine Or.inr ?_
    rw [hright s]
    show Sum.inr (C.run s ⟨C.start, L, a, R⟩).state = (P.seq C).reject
    rw [hstate_eq s, h]
    rfl

/-! ## 3. 桥 B：`hCsp` 槽（链从交接带的空间，`+e` 形） -/

/-- **`hCsp` 桥**：理想入口整链 `s` 步内 ≤ `Bsp0`、前端交接带格数 ≤ `|x|^e + e`
⇒ 链从**交接带**起跑 `s` 步内 ≤ `|x|^E`（只要 `Bsp0 + (|x|^e + e) ≤ |x|^E`）。

证明：`chainTM_space_padded_entry`（理想 + 格数差），格数差由 `hPsp` 兜住。 -/
theorem chainTM_hCsp_pad {Qb QP : Type} [DecidableEq Qb] [DecidableEq QP]
    {B : TM Qb (Option Bool)} {l : List ℕ} {mOf : List Bool → ℕ}
    {P : TM QP (Option Bool)} {p : List Bool → ℕ} {dom : List Bool → Prop}
    (hfront : ChainFront B l mOf dom P p) {x : List Bool} (hx : dom x) {s e Bsp0 E : ℕ}
    (hideal : ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
        ((EnumChain.chainTM B l.length).init
          (encInput (mOf x) (l.flatMap CodeBits.unary)
            (List.replicate (mOf x) false)))).space ≤ Bsp0)
    (hPsp : (P.run (p x) (P.init x)).space ≤ x.length ^ e + e)
    (hnum : Bsp0 + (x.length ^ e + e) ≤ x.length ^ E + E) :
    ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        (P.run (p x) (P.init x)).left,
        (P.run (p x) (P.init x)).head,
        (P.run (p x) (P.init x)).right⟩ : Cfg _ (Option Bool))).space ≤ x.length ^ E + E := by
  obtain ⟨L, a, R, hrunP, hpad, hsafe⟩ := hfront.2 x hx
  have hBf : L.length + 1 + R.length ≤ x.length ^ e + e := by
    have h := hPsp
    rw [hrunP] at h
    simpa [Cfg.space] using h
  intro j hj
  have hb := PvsNP.SliceFamilyChainSpace.chainTM_space_padded_entry B l (m := mOf x)
    (Bsp := Bsp0) (N := s) hideal hpad hj
  rw [hrunP]
  refine le_trans hb ?_
  omega

/-! ## 4. 空间半：`sliceMachineForAll` 的 `+D` 形（`x = []` 也有内容） -/

section SpacePad

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **`hspace`（`+e` 槽版）**：`hPsp`/`hCsp` 收 `|x|^e + e`（`x = []` 时可满足），
停机点 `frontSteps + 1 + s` 已停 ⇒ 任意 `T` 步内空间 ≤ `|x|^D + D`。

与 `SliceFamilySpace.sliceMachineForAll_space_all` 相同，只把两条槽从纯幂换成 `+e` 形
（否则 `x = []` 时槽恒假，整条定理是空的；见文件头说明）。 -/
theorem sliceMachineForAll_space_all_pad
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (q : ℕ[X]) (x : List Bool) {s e D : ℕ}
    {hsteps ctsteps : ℕ → ℕ}
    (hH : SliceFamilyFront.Station (Hof (coeffsOf q)) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval (coeffsOf q) n)) hsteps)
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => entryTape B l m) ctsteps)
    (hPsp : ((frontTM (Hof (coeffsOf q)) CT).run
      (frontSteps (coeffsOf q) hsteps ctsteps x)
      ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e)
    (hCsp : ∀ j ≤ s, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).left,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).head,
        ((frontTM (Hof (coeffsOf q)) CT).run (frontSteps (coeffsOf q) hsteps ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).right⟩ : Cfg _ (Option Bool))).space
              ≤ x.length ^ e + e)
    (he : 1 ≤ e) (hD : e + 2 ≤ D)
    (hhalt : (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).halted
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run
        (frontSteps (coeffsOf q) hsteps ctsteps x + 1 + s)
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)))))
    (T : ℕ) :
    ∀ t ≤ T,
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run t
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)).space)
          ≤ x.length ^ D + D := by
  have harith : x.length ^ e + e ≤ x.length ^ D + D := pow_add_const_le he hD
  have hbound := PvsNP.SliceFamilySpace.sliceMachineForAll_frontChain_space
    B l Hof CT q x (s := s) (Bsp := x.length ^ D + D) hH hCT
    (le_trans hPsp harith) (fun j hj => le_trans (hCsp j hj) harith)
  exact PvsNP.SliceFamilySpace.space_all_steps_of_halted _ x hbound hhalt T

end SpacePad

/-! ## 5. 主定理：`sliceFamilyCorrect_v2` -/

section Assembly

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **`sliceFamilyCorrect_v2`**：`SliceFamilyCorrect A (selOf B l Hof CT d)` 的装配 v2。

与 L69 `sliceFamilyCorrect_final` 的差别（**前提里已消失**的）：

* `hspace` —— 由 §4 `sliceMachineForAll_space_all_pad` 现证；
* `hhalt` —— 由 §2 `seq_chain_halted_of_ideal` + `hih` 现证；
* `hchain0` —— 由 L67 `chainFront0_no_accept` + L72 `sliceChainFront_zero_hfront0` 现证；
* `hnil` —— 由 L69 `hnil_of_not_rejB_all` + `hbr` + `hnotRejB` 现证；

**剩下真前提**（三条空间/停机槽 + 语言/机器接口）：

1. `hPsp`：泛 `q` 前端空间（`+e` 形；L66 只有两系数版）；
2. `hideal`：理想入口整链空间 ≤ `|x|^dT5 + dT5`（L76 可填，需 `B` 判定器语义见证）；
3. `hih`：理想入口整链在 `s` 步内停机（L76 可填，同上）。

另加 `hbr`（`W` ↔ `RejB`）与 `hnotRejB`（`¬ RejB B []`）—— 语言半的真实缺口。 -/
theorem sliceFamilyCorrect_v2
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool)
    {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, Station (Hof coeffs) (fun n => oneEntry n)
      (fun n => oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (sfun : ℕ[X] → List Bool → ℕ) {e : ℕ}
    (he : 1 ≤ e)
    -- 槽 1：泛 `q` 前端空间（`+e` 形）
    (hPsp : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ((frontTM (Hof (coeffsOf q)) CT).run
        (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
        ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e)
    -- 槽 2：理想入口整链空间（L76 `chainTM_space_le_dT5'` 可填）
    (hideal : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ j ≤ sfun q x, ((EnumChain.chainTM B l.length).run j
        ((EnumChain.chainTM B l.length).init
          (encInput (q.eval x.length) (l.flatMap CodeBits.unary)
            (List.replicate (q.eval x.length) false)))).space
        ≤ x.length ^ T5.dT5 + T5.dT5)
    -- 槽 3：理想入口整链停机（L76 `chainTM_ideal_halted_budget'` 可填）
    (hih : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      (EnumChain.chainTM B l.length).halted
        ((EnumChain.chainTM B l.length).run (sfun q x)
          ((EnumChain.chainTM B l.length).init
            (encInput (q.eval x.length) (l.flatMap CodeBits.unary)
              (List.replicate (q.eval x.length) false)))))
    -- 数值：`F = dT5 + e + 1`，最终指数 `d` 要装下 `F + 2`
    (hD : T5.dT5 + e + 3 ≤ d)
    -- 语言半：`[]` 不被拒（`hnil` 的来源）
    (hnotRejB : ¬ SliceFamilyLang.RejB B []) :
    SliceFamilyCorrect A (selOf B l Hof CT d) := by
  -- 指数：`F = dT5 + e + 1`（同时吞下 `dT5` 侧与 `e` 侧）
  set F : ℕ := T5.dT5 + e + 1 with hFdef
  -- ### `hchain0`：L67 + L72
  have hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, (((frontTM (Hof (coeffsOf q)) CT).seq
            (EnumChain.chainTM B l.length)).run T0
          (((frontTM (Hof (coeffsOf q)) CT).seq
            (EnumChain.chainTM B l.length)).init x)).state
            = ((frontTM (Hof (coeffsOf q)) CT).seq
                (EnumChain.chainTM B l.length)).accept := by
    intro q x h0
    intro hcon
    obtain ⟨T0, hT0⟩ := hcon
    exact PvsNP.SliceFamilyChain0.chainFront0_no_accept
      (PvsNP.SliceFamilyFront0.sliceChainFront_zero_hfront0 B l Hof CT hH hCT q)
      (fun _ => rfl) hblank hne hsA hsR hl (x := x) h0 (hclean 0) hnotRejB T0 hT0
  -- ### `hspace`：§4
  have hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
        (((frontTM (Hof (coeffsOf q)) CT).seq
              (EnumChain.chainTM B l.length)).run t
            (((frontTM (Hof (coeffsOf q)) CT).seq
              (EnumChain.chainTM B l.length)).init x)).space
          ≤ (sliceMachineForAll B l Hof CT d q).S x.length := by
    intro q x hm t ht
    -- 前端：`ChainFront`（mOf 换成 `q.eval`），供 §2/§3 用
    have hfront : ChainFront B l (fun y => q.eval y.length) (fun _ => True)
        (frontTM (Hof (coeffsOf q)) CT) (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps) := by
      simpa [PvsNP.SliceFamilyCoeffs.polyEval_coeffsOf] using
        PvsNP.SliceFamilyFront.sliceChainFront B l (coeffsOf q)
          (Hof (coeffsOf q)) CT (hH (coeffsOf q)) hCT
    -- 槽 1 抬到 `F`
    have hPspF : ((frontTM (Hof (coeffsOf q)) CT).run
        (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
        ((frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ F + F :=
      le_trans (hPsp q x hm) (pow_add_le_pow_add he (by omega))
    -- 槽 2+3 → `hCsp`（§3 桥）
    have hCspF : ∀ j ≤ sfun q x, ((EnumChain.chainTM B l.length).run j
      (⟨(EnumChain.chainTM B l.length).start,
        ((frontTM (Hof (coeffsOf q)) CT).run
          (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).left,
        ((frontTM (Hof (coeffsOf q)) CT).run
          (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).head,
        ((frontTM (Hof (coeffsOf q)) CT).run
          (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x)
          ((frontTM (Hof (coeffsOf q)) CT).init x)).right⟩ : Cfg _ (Option Bool))).space
          ≤ x.length ^ F + F := by
      have hnum : (x.length ^ T5.dT5 + T5.dT5) + (x.length ^ e + e) ≤ x.length ^ F + F :=
        pow_add_pow_add_le (by have := T5.two_le_dT5; omega) he (by omega)
      simpa [hfront] using chainTM_hCsp_pad (B := B) (l := l) hfront (x := x) trivial
        (s := sfun q x) (e := e) (Bsp0 := x.length ^ T5.dT5 + T5.dT5) (E := F)
        (fun j hj => hideal q x hm j hj) (hPsp q x hm) hnum
    -- 槽 3 → `hhalt`（§2 桥）
    have hhaltF : (((frontTM (Hof (coeffsOf q)) CT).seq
        (EnumChain.chainTM B l.length)).halted
      ((((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).run
        (frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps x + 1 + sfun q x)
        (((frontTM (Hof (coeffsOf q)) CT).seq (EnumChain.chainTM B l.length)).init x)))) := by
      simpa using seq_chain_halted_of_ideal (B := B) (l := l)
        (mOf := fun y => q.eval y.length) (P := frontTM (Hof (coeffsOf q)) CT)
        (p := frontSteps (coeffsOf q) (hsteps (coeffsOf q)) ctsteps)
        (dom := fun _ => True) hfront trivial (s := sfun q x) (hih q x hm)
    -- 组装：§4
    have hmain := sliceMachineForAll_space_all_pad B l Hof CT q x (s := sfun q x) (e := F) (D := d)
      (hH (coeffsOf q)) hCT hPspF hCspF (by omega) (by omega) hhaltF
      ((sliceMachineForAll B l Hof CT d q).T x.length)
    exact hmain t ht
  -- ### `hnil`：L69
  have hnil := PvsNP.SliceFamilyFinal.hnil_of_not_rejB_all hbr hnotRejB
  -- ### 终局：L69 `_final`（`hspace` 已显式给出）
  exact PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final B l Hof CT d A
    hH hCT hblank hne hsA hsR hl hbr b hclean hspace hnil hchain0

end Assembly

#print axioms PvsNP.SliceFamilyV2.pow_add_const_le
#print axioms PvsNP.SliceFamilyV2.pow_add_pow_add_le
#print axioms PvsNP.SliceFamilyV2.seq_chain_halted_of_ideal
#print axioms PvsNP.SliceFamilyV2.chainTM_hCsp_pad
#print axioms PvsNP.SliceFamilyV2.sliceMachineForAll_space_all_pad
#print axioms PvsNP.SliceFamilyV2.sliceFamilyCorrect_v2

end SliceFamilyV2
end PvsNP
