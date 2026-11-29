import PvsNP.EnumLoopOracle

/-!
# L29 · 验证器包装：把「决定语言」抬成「干净停机」

`ODecidesInTime M A L T` 只说「`T |x|` 步内停在接受/拒绝、判对语言」。
`EnumLoopOracle.CleanHaltsB_O` 要的是**干净**：从「在家」带子出发，`b` 步内首次停在
`ohomeAt accept bs []` / `ohomeAt reject bs []`（带子回原位、**缓冲清空**）。

1. **包装机 `cleanWrap M`**：状态空间 `Q ⊕ Fin 2`，左半边逐字仿真 `M`（询问通道、`yes/no`
   回填、`wr` 全部继承），右半边两个新出口态 `inr 0 = 新接受`、`inr 1 = 新拒绝`。
   `M` 停在接受/拒绝时包装机**下一步**进对应出口（`Dir.stay`，**不写缓冲**）；两个出口态的
   `wr` 恒 `none`。交付：仿真 `cw_orun_sim`、语言不变 `cleanWrap_decides`、步数 `+1`、
   出口不写 `hwrA/hwrR`、**对干净内层机透明** `cleanWrap_clean_of_clean`。

2. **证否第 6 条**（`ODecidesInTime M A p → CleanHaltsB_O (cleanWrap M) A m (p m + c)`
   **不成立**）：两个独立障碍——
   * **缓冲残留**：`M` 可以在不停问的情况下把 bit 写进缓冲就停机——包装机无法清空它
     （清空唯一途径是进 `ask`，而 `ask` 的答案只能落到 `yes/no` 两个态上，会把「从哪来」丢掉；
     单 `ask` 态 ⇒ 无法同时服务于仿真询问和出口清空）。反例 `sloppyM`（见 §9）。
   * **带子还原**：`CleanHaltsB_O` 还要求出口带子**逐字等于入口**；`ODecidesInTime` 对此
     一无所知（决定语言的机器可以随便涂改带子）。单带模型下包装机无法还原被覆盖的内容。

   另有一处**可修**的接口错位：`ODecidesInTime` 从 `oinit x`（`left = []`）出发，
   `CleanHaltsB_O` 从 `ohomeAt`（`left = [none]`）出发——只差一个显式空白格的表示
   （`TM.move .left` 对 `[]` 与 `[none]` 同款），可另证「补白不变」桥接，不在本文件范围。

## 结论（给 L30）

`CleanHaltsB_O` 推不出 `ODecidesInTime`；枚举循环的内层机必须**造得就是干净的**
（`OCat` / `ApplyCompose` 线：出口带子逐字回原位）。`cleanWrap_clean_of_clean` 说明
包装机对这类干净内层机**透明**（只多 1 步），故 `loopOTM (cleanWrap M)` 与 `loopOTM M`
接口等价。零 sorry / 零假定理；不改任何已存在文件。
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace CleanVerifier

open PvsNP.EnumLoopOracle (CleanHaltsB_O ohomeAt)
open PvsNP.EnumLoop

variable {Q : Type} [DecidableEq Q]

/-! ## 1. 包装机 -/

/-- 包装机：`inl q` 逐字仿真 `M`（`q` 是 `M` 的状态），`inr 0` 新接受、`inr 1` 新拒绝。
`M` 的 `ask/yes/no` 原封不动接到 `inl` 上——所以询问在仿真阶段语义完全不变。
`wr`：`M` 的两个停机态（永远不会被 `ostep` 读到）以及两个新出口态一律 `none`。 -/
def cleanWrap (M : OTM Q (Option Bool)) : OTM (Q ⊕ Fin 2) (Option Bool) where
  toTM :=
    { start := Sum.inl M.start
      accept := Sum.inr 0
      reject := Sum.inr 1
      blank := M.blank
      inp := M.inp
      δ := fun q g =>
        match q with
        | Sum.inl q' =>
            if q' = M.accept then (Sum.inr 0, g, Dir.stay)
            else if q' = M.reject then (Sum.inr 1, g, Dir.stay)
            else
              let t := M.δ q' g
              (Sum.inl t.1, t.2.1, t.2.2)
        | Sum.inr _ => (q, g, Dir.stay) }
  ask := Sum.inl M.ask
  yes := Sum.inl M.yes
  no := Sum.inl M.no
  wr := fun q g =>
    match q with
    | Sum.inl q' => if q' = M.accept ∨ q' = M.reject then none else M.wr q' g
    | Sum.inr _ => none

@[simp] theorem cleanWrap_start (M : OTM Q (Option Bool)) :
    (cleanWrap M).start = Sum.inl M.start := rfl

@[simp] theorem cleanWrap_accept (M : OTM Q (Option Bool)) :
    (cleanWrap M).accept = (Sum.inr 0 : Q ⊕ Fin 2) := rfl

@[simp] theorem cleanWrap_reject (M : OTM Q (Option Bool)) :
    (cleanWrap M).reject = (Sum.inr 1 : Q ⊕ Fin 2) := rfl

@[simp] theorem cleanWrap_ask (M : OTM Q (Option Bool)) :
    (cleanWrap M).ask = Sum.inl M.ask := rfl

@[simp] theorem cleanWrap_yes (M : OTM Q (Option Bool)) :
    (cleanWrap M).yes = Sum.inl M.yes := rfl

@[simp] theorem cleanWrap_no (M : OTM Q (Option Bool)) :
    (cleanWrap M).no = Sum.inl M.no := rfl

@[simp] theorem cleanWrap_blank (M : OTM Q (Option Bool)) :
    (cleanWrap M).blank = M.blank := rfl

@[simp] theorem cleanWrap_inp (M : OTM Q (Option Bool)) :
    (cleanWrap M).inp = M.inp := rfl

/-- 仿真阶段的 `wr`：逐字继承（`M` 的停机态上例外，但那里 `ostep` 读不到 `wr`）。 -/
@[simp] theorem cleanWrap_wr_inl (M : OTM Q (Option Bool)) {q : Q}
    (hA : q ≠ M.accept) (hR : q ≠ M.reject) (g : Option Bool) :
    (cleanWrap M).wr (Sum.inl q) g = M.wr q g := by
  simp [cleanWrap, hA, hR]

/-- `M` 接受态上的 `wr`：`none`（出口那一步不写缓冲）。 -/
@[simp] theorem cleanWrap_wr_inl_acc (M : OTM Q (Option Bool)) (g : Option Bool) :
    (cleanWrap M).wr (Sum.inl M.accept) g = none := by simp [cleanWrap]

/-- `M` 拒绝态上的 `wr`：`none`。 -/
@[simp] theorem cleanWrap_wr_inl_rej (M : OTM Q (Option Bool)) (g : Option Bool) :
    (cleanWrap M).wr (Sum.inl M.reject) g = none := by
  simp [cleanWrap]

/-- 新出口态的 `wr`：恒 `none`（出口态永久不写）。 -/
@[simp] theorem cleanWrap_wr_inr (M : OTM Q (Option Bool)) (i : Fin 2) (g : Option Bool) :
    (cleanWrap M).wr (Sum.inr i) g = none := rfl

/-! ## 2. 两个「抬高」函数 -/

/-- 仿真形：把 `M` 的 `OCfg` 逐字抬到左半边（状态 `inl`）。 -/
def cwOCfg {Q : Type} (c : OCfg Q (Option Bool)) : OCfg (Q ⊕ Fin 2) (Option Bool) :=
  ⟨⟨Sum.inl c.cfg.state, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩

/-- 出口形：带子与缓冲照抄 `M` 的格局，只把状态换成 `q : Q ⊕ Fin 2`。 -/
def cwExit {Q : Type} (q : Q ⊕ Fin 2) (c : OCfg Q (Option Bool)) :
    OCfg (Q ⊕ Fin 2) (Option Bool) :=
  ⟨⟨q, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩

@[simp] theorem cwOCfg_cfg {Q : Type} (c : OCfg Q (Option Bool)) :
    (cwOCfg c).cfg = (⟨Sum.inl c.cfg.state, c.cfg.left, c.cfg.head, c.cfg.right⟩ :
      Cfg (Q ⊕ Fin 2) (Option Bool)) := rfl

@[simp] theorem cwOCfg_buf {Q : Type} (c : OCfg Q (Option Bool)) : (cwOCfg c).buf = c.buf := rfl

@[simp] theorem cwExit_cfg {Q : Type} (q : Q ⊕ Fin 2) (c : OCfg Q (Option Bool)) :
    (cwExit q c).cfg = (⟨q, c.cfg.left, c.cfg.head, c.cfg.right⟩ :
      Cfg (Q ⊕ Fin 2) (Option Bool)) := rfl

@[simp] theorem cwExit_buf {Q : Type} (q : Q ⊕ Fin 2) (c : OCfg Q (Option Bool)) :
    (cwExit q c).buf = c.buf := rfl

/-- 仿真形的「在家」= 抬高一层状态空间的「在家」（逐字，靠 `cases bs`）。 -/
theorem cwOCfg_ohomeAt {Q : Type} (q : Q) (bs buf : List Bool) :
    cwOCfg (ohomeAt q bs buf) = (ohomeAt (Sum.inl q) bs buf : OCfg (Q ⊕ Fin 2) (Option Bool)) := by
  cases bs <;> rfl

/-- 出口形的「在家」：显式写开（`rfl`）。 -/
theorem cwExit_ohomeAt {Q : Type} (q : Q) (bs buf : List Bool) (qq : Q ⊕ Fin 2) :
    cwExit qq (ohomeAt q bs buf)
      = (⟨⟨qq, (homeAt q bs).left, (homeAt q bs).head, (homeAt q bs).right⟩, buf⟩ :
          OCfg (Q ⊕ Fin 2) (Option Bool)) := rfl

/-! ## 3. 单步：仿真态走过去就是 `M` 的单步 -/

/-- 仿真态（非 `M` 的停机态）上，包装机的 `TM.step` = `M` 的 `TM.step` 再套 `Sum.inl`。 -/
theorem cw_step_inl (M : OTM Q (Option Bool)) {q : Q} (hA : q ≠ M.accept) (hR : q ≠ M.reject)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (cleanWrap M).toTM.step (⟨Sum.inl q, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool))
      = (⟨Sum.inl ((M.toTM).step (⟨q, l, a, r⟩ : Cfg Q (Option Bool))).state,
          ((M.toTM).step (⟨q, l, a, r⟩ : Cfg Q (Option Bool))).left,
          ((M.toTM).step (⟨q, l, a, r⟩ : Cfg Q (Option Bool))).head,
          ((M.toTM).step (⟨q, l, a, r⟩ : Cfg Q (Option Bool))).right⟩ :
            Cfg (Q ⊕ Fin 2) (Option Bool)) := by
  have hnh : ¬(cleanWrap M).toTM.halted (⟨Sum.inl q, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hnhM : ¬M.toTM.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool)) := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, TM.step, if_neg hnh, if_neg hnhM]
  rcases hδ : M.δ q a with ⟨q', g', d'⟩
  have hδw : (cleanWrap M).δ (Sum.inl q) a = (Sum.inl q', g', d') := by
    simp only [cleanWrap]
    rw [if_neg hA, if_neg hR, hδ]
  rw [hδw]
  cases d' <;> cases l <;> cases r <;> rfl

/-- 仿真态（`M` 接受态）上的一步：进新接受态 `inr 0`，带子不动，方向 `stay`。 -/
theorem cw_step_acc (M : OTM Q (Option Bool))
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (cleanWrap M).toTM.step (⟨Sum.inl M.accept, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool))
      = (⟨Sum.inr 0, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)) := by
  have hnh : ¬(cleanWrap M).toTM.halted (⟨Sum.inl M.accept, l, a, r⟩ :
      Cfg (Q ⊕ Fin 2) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  rw [TM.step, if_neg hnh]
  simp [cleanWrap, TM.move]

/-- 仿真态（`M` 拒绝态）上的一步：进新拒绝态 `inr 1`，带子不动，方向 `stay`。 -/
theorem cw_step_rej (M : OTM Q (Option Bool)) (hne : M.reject ≠ M.accept)
    (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)) :
    (cleanWrap M).toTM.step (⟨Sum.inl M.reject, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool))
      = (⟨Sum.inr 1, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)) := by
  have hnh : ¬(cleanWrap M).toTM.halted (⟨Sum.inl M.reject, l, a, r⟩ :
      Cfg (Q ⊕ Fin 2) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  rw [TM.step, if_neg hnh]
  simp only [cleanWrap]
  rw [if_neg hne]
  simp [TM.move]

/-! ## 4. `ostep`：仿真段 / 两个出口 -/

/-- 仿真段：`M` 没停机（不在接受/拒绝态）⇒ 包装机单步 = `M` 的单步再抬高（缓冲逐字跟上）。 -/
theorem cw_ostep_sim (M : OTM Q (Option Bool)) (A : List Bool → Bool) (c : OCfg Q (Option Bool))
    (hA : c.cfg.state ≠ M.accept) (hR : c.cfg.state ≠ M.reject) :
    (cleanWrap M).ostep A (cwOCfg c) = cwOCfg (M.ostep A c) := by
  obtain ⟨⟨q, l, a, r⟩, buf⟩ := c
  simp only [cwOCfg]
  have hnh : ¬(cleanWrap M).toTM.halted (⟨Sum.inl q, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hnhM : ¬M.toTM.halted (⟨q, l, a, r⟩ : Cfg Q (Option Bool)) := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  by_cases hq : q = M.ask
  · have hask : (⟨Sum.inl q, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)).state
        = (cleanWrap M).ask := by rw [cleanWrap_ask, hq]
    rw [OTM.ostep, if_neg hnh, if_pos hask, OTM.ostep, if_neg hnhM, if_pos hq,
      OTM.answer, OTM.answer]
    simp only [cleanWrap_yes, cleanWrap_no]
    cases A buf <;> rfl
  · have hns : ¬((⟨Sum.inl q, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)).state
        = (cleanWrap M).ask) := by
      rw [cleanWrap_ask]
      exact fun h => hq (Sum.inl.inj h)
    rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.ostep, if_neg hnhM, if_neg hq,
      OTM.plain, OTM.plain, cleanWrap_wr_inl M hA hR, cw_step_inl M hA hR]

/-- 出口（接受）：`M` 停在接受态 ⇒ 包装机一步进新接受态，**缓冲一个 bit 都不写**。 -/
theorem cw_ostep_acc (M : OTM Q (Option Bool)) (A : List Bool → Bool)
    (haskA : M.ask ≠ M.accept) {cfg : Cfg Q (Option Bool)} {buf : List Bool}
    (h : cfg.state = M.accept) :
    (cleanWrap M).ostep A (cwOCfg (⟨cfg, buf⟩ : OCfg Q (Option Bool)))
      = cwExit (Sum.inr 0) (⟨cfg, buf⟩ : OCfg Q (Option Bool)) := by
  obtain ⟨q, l, a, r⟩ := cfg
  subst h
  simp only [cwOCfg]
  have hnh : ¬(cleanWrap M).toTM.halted (⟨Sum.inl M.accept, l, a, r⟩ :
      Cfg (Q ⊕ Fin 2) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hns : ¬((⟨Sum.inl M.accept, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)).state
      = (cleanWrap M).ask) := by
    rw [cleanWrap_ask]
    exact fun h => haskA (Sum.inl.inj h).symm
  rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.plain, cw_step_acc, cleanWrap_wr_inl_acc]
  simp [cwExit, cwOCfg]

/-- 出口（拒绝）：`M` 停在拒绝态 ⇒ 包装机一步进新拒绝态，**缓冲一个 bit 都不写**。 -/
theorem cw_ostep_rej (M : OTM Q (Option Bool)) (A : List Bool → Bool)
    (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept) {cfg : Cfg Q (Option Bool)}
    {buf : List Bool}
    (h : cfg.state = M.reject) :
    (cleanWrap M).ostep A (cwOCfg (⟨cfg, buf⟩ : OCfg Q (Option Bool)))
      = cwExit (Sum.inr 1) (⟨cfg, buf⟩ : OCfg Q (Option Bool)) := by
  obtain ⟨q, l, a, r⟩ := cfg
  subst h
  simp only [cwOCfg]
  have hnh : ¬(cleanWrap M).toTM.halted (⟨Sum.inl M.reject, l, a, r⟩ :
      Cfg (Q ⊕ Fin 2) (Option Bool)) := by
    rintro (h | h) <;> exact Sum.inl_ne_inr h
  have hns : ¬((⟨Sum.inl M.reject, l, a, r⟩ : Cfg (Q ⊕ Fin 2) (Option Bool)).state
      = (cleanWrap M).ask) := by
    rw [cleanWrap_ask]
    exact fun h => haskR (Sum.inl.inj h).symm
  rw [OTM.ostep, if_neg hnh, if_neg hns, OTM.plain, cw_step_rej M hne, cleanWrap_wr_inl_rej]
  simp [cwExit, cwOCfg]

/-! ## 5. 整段：仿真（`t` 步无停机 ⇒ 逐字对应） -/

/-- 仿真段整段 `orun`：`M` 在 `t` 步内没停机 ⇒ 包装机的 `orun` 逐字套 `Sum.inl`（缓冲一样）。 -/
theorem cw_orun_sim (M : OTM Q (Option Bool)) (A : List Bool → Bool) (c : OCfg Q (Option Bool))
    (t : ℕ)
    (hsafe : ∀ i < t, (M.orun A i c).cfg.state ≠ M.accept ∧
      (M.orun A i c).cfg.state ≠ M.reject) :
    ∀ i ≤ t, (cleanWrap M).orun A i (cwOCfg c) = cwOCfg (M.orun A i c) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    obtain ⟨hA, hR⟩ := hsafe i (by omega)
    rw [OTM.orun_succ (M := cleanWrap M) A i (cwOCfg c), hprev,
      cw_ostep_sim M A (M.orun A i c) hA hR, OTM.orun_succ (M := M) A i c]

/-- 出口态永久不动（`inr 0` / `inr 1` 都是停机态）。 -/
theorem cw_exit_frozen (M : OTM Q (Option Bool)) (A : List Bool → Bool) (i : Fin 2)
    (c : OCfg Q (Option Bool)) (n : ℕ) :
    (cleanWrap M).orun A n (cwExit (Sum.inr i) c) = cwExit (Sum.inr i) c := by
  apply OTM.orun_of_halted
  rcases i with ⟨i, hi⟩
  interval_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## 6. 停机那一刻：包装机下一步进出口（缓冲一字不改） -/

/-- `M` 在 `t` 步首次停在接受 ⇒ 包装机在 `t+1` 步进新接受态（带子、缓冲逐字照拄）。 -/
theorem cw_orun_exit_acc (M : OTM Q (Option Bool)) (A : List Bool → Bool)
    (haskA : M.ask ≠ M.accept) (c : OCfg Q (Option Bool)) (t : ℕ)
    (hsafe : ∀ i < t, (M.orun A i c).cfg.state ≠ M.accept ∧
      (M.orun A i c).cfg.state ≠ M.reject)
    (h : (M.orun A t c).cfg.state = M.accept) :
    (cleanWrap M).orun A (t + 1) (cwOCfg c) = cwExit (Sum.inr 0) (M.orun A t c) := by
  rw [OTM.orun_succ (M := cleanWrap M) A t (cwOCfg c),
    cw_orun_sim M A c t hsafe t le_rfl]
  exact cw_ostep_acc M A haskA h

/-- `M` 在 `t` 步首次停在拒绝 ⇒ 包装机在 `t+1` 步进新拒绝态。 -/
theorem cw_orun_exit_rej (M : OTM Q (Option Bool)) (A : List Bool → Bool)
    (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept) (c : OCfg Q (Option Bool)) (t : ℕ)
    (hsafe : ∀ i < t, (M.orun A i c).cfg.state ≠ M.accept ∧
      (M.orun A i c).cfg.state ≠ M.reject)
    (h : (M.orun A t c).cfg.state = M.reject) :
    (cleanWrap M).orun A (t + 1) (cwOCfg c) = cwExit (Sum.inr 1) (M.orun A t c) := by
  rw [OTM.orun_succ (M := cleanWrap M) A t (cwOCfg c),
    cw_orun_sim M A c t hsafe t le_rfl]
  exact cw_ostep_rej M A haskR hne h

/-- `oinit` 抬高：包装机的 `oinit` = 仿真形。 -/
theorem cleanWrap_oinit (M : OTM Q (Option Bool)) (x : List Bool) :
    (cleanWrap M).oinit x = cwOCfg (M.oinit x) := by
  cases x <;> rfl

/-! ## 7. 语言不变 -/

/-- **语言不变**：`M` 在 `p|x|` 步决定 `L`，则包装机在 `p|x| + 1` 步也在同一个接受态上
决定 `L`（只多一步，两个新出口态不改变任何语义）。 -/
theorem cleanWrap_decides (M : OTM Q (Option Bool)) (A : List Bool → Bool) (L : Language)
    (p : ℕ → ℕ) (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject)
    (hne : M.reject ≠ M.accept) (h : ODecidesInTime M A L p) :
    ∀ x : List Bool,
      ((cleanWrap M).orun A (p x.length + 1) ((cleanWrap M).oinit x)).cfg.state
        = (cleanWrap M).accept ↔ x ∈ L := by
  intro x
  obtain ⟨hhalt, hiff⟩ := h x
  let c : OCfg Q (Option Bool) := M.oinit x
  -- 首次停机时刻
  let t₀ := Nat.find (p := fun i => M.toTM.halted (M.orun A i c).cfg) ⟨p x.length, hhalt⟩
  have hspec : M.toTM.halted (M.orun A t₀ c).cfg :=
    Nat.find_spec (p := fun i => M.toTM.halted (M.orun A i c).cfg) ⟨p x.length, hhalt⟩
  have hmin : ∀ i < t₀, ¬M.toTM.halted (M.orun A i c).cfg :=
    fun i hi => Nat.find_min (p := fun i => M.toTM.halted (M.orun A i c).cfg)
      ⟨p x.length, hhalt⟩ hi
  have hle : t₀ ≤ p x.length :=
    Nat.find_min' (H := ⟨p x.length, hhalt⟩) hhalt
  have hsafe : ∀ i < t₀, (M.orun A i c).cfg.state ≠ M.accept ∧
      (M.orun A i c).cfg.state ≠ M.reject := by
    intro i hi
    have hh := hmin i hi
    exact ⟨fun h1 => hh (Or.inl h1), fun h2 => hh (Or.inr h2)⟩
  -- 最终格局 = 首次停机格局（停机后不动）
  have hstab : M.orun A (p x.length) c = M.orun A t₀ c := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, OTM.orun_add]
    exact OTM.orun_of_halted M A hspec k
  have hstiff : (M.orun A t₀ c).cfg.state = M.accept ↔ x ∈ L := by
    rw [← hstab]; exact hiff
  -- 包装机在末刻的状态 ⇔ `M` 首次停机的状态
  have hstate : ((cleanWrap M).orun A (p x.length + 1) ((cleanWrap M).oinit x)).cfg.state
      = (cleanWrap M).accept ↔ (M.orun A t₀ c).cfg.state = M.accept := by
    rw [cleanWrap_oinit]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ hle)
    have hk' : p x.length + 1 = (t₀ + 1) + k := by omega
    by_cases hacc : (M.orun A t₀ c).cfg.state = M.accept
    · rw [hk', OTM.orun_add, cw_orun_exit_acc M A haskA c t₀ hsafe hacc,
        cw_exit_frozen M A 0 (M.orun A t₀ c) k]
      simp [cwExit, hacc]
    · have hrej : (M.orun A t₀ c).cfg.state = M.reject := by
        rcases hspec with hh | hh
        · exact absurd hh hacc
        · exact hh
      rw [hk', OTM.orun_add, cw_orun_exit_rej M A haskR hne c t₀ hsafe hrej,
        cw_exit_frozen M A 1 (M.orun A t₀ c) k]
      simp [cwExit, hrej, hne]
  rw [hstate, hstiff]

/-! ## 8. 对干净内层机透明 -/

/-- 出口形的「在家」：`cwExit qq (ohomeAt q bs buf) = ohomeAt qq bs buf`。 -/
theorem cwExit_ohomeAt_state {Q : Type} (q : Q) (bs buf : List Bool) (qq : Q ⊕ Fin 2) :
    cwExit qq (ohomeAt q bs buf) = ohomeAt qq bs buf := by
  cases bs <;> rfl

/-- `CleanHaltsB_O` 起点格局的对照。 -/
theorem cleanWrap_ohomeAt_start (M : OTM Q (Option Bool)) (bs : List Bool) :
    (ohomeAt (cleanWrap M).start bs [] : OCfg (Q ⊕ Fin 2) (Option Bool))
      = cwOCfg (ohomeAt M.start bs []) := by
  rw [cleanWrap_start, ← cwOCfg_ohomeAt]

/-- `CleanHaltsB_O` 接受出口的对照。 -/
theorem cleanWrap_ohomeAt_acc (M : OTM Q (Option Bool)) (bs : List Bool) :
    (ohomeAt (cleanWrap M).accept bs [] : OCfg (Q ⊕ Fin 2) (Option Bool))
      = cwExit (Sum.inr 0) (ohomeAt M.accept bs []) := by
  rw [cleanWrap_accept, ← cwExit_ohomeAt_state]

/-- `CleanHaltsB_O` 拒绝出口的对照。 -/
theorem cleanWrap_ohomeAt_rej (M : OTM Q (Option Bool)) (bs : List Bool) :
    (ohomeAt (cleanWrap M).reject bs [] : OCfg (Q ⊕ Fin 2) (Option Bool))
      = cwExit (Sum.inr 1) (ohomeAt M.reject bs []) := by
  rw [cleanWrap_reject, ← cwExit_ohomeAt_state]

/-- **对干净内层机透明**：`M` 已满足 `CleanHaltsB_O` ⇒ 包装机也满足（只多 1 步）。
这是第 6 条在「清空缓冲与语言不变冲突」下能拿到的最强真形式：包装机**不改变**内层机
的干净性质，故枚举循环用 `cleanWrap M` 与用 `M` 接口等价。 -/
theorem cleanWrap_clean_of_clean (M : OTM Q (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    (hc : CleanHaltsB_O M A m b) (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject)
    (hne : M.reject ≠ M.accept) :
    CleanHaltsB_O (cleanWrap M) A m (b + 1) := by
  intro bs hlen
  obtain ⟨t, htle, hstop, hs⟩ := hc bs hlen
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · rw [cleanWrap_ohomeAt_start]
    rcases hstop with hstop | hstop
    · have hacc : (M.orun A t (ohomeAt M.start bs [])).cfg.state = M.accept := by
        rw [hstop]; cases bs <;> rfl
      rw [cw_orun_exit_acc M A haskA (ohomeAt M.start bs []) t hs hacc, hstop]
      exact Or.inl (cleanWrap_ohomeAt_acc M bs).symm
    · have hrej : (M.orun A t (ohomeAt M.start bs [])).cfg.state = M.reject := by
        rw [hstop]; cases bs <;> rfl
      rw [cw_orun_exit_rej M A haskR hne (ohomeAt M.start bs []) t hs hrej, hstop]
      exact Or.inr (cleanWrap_ohomeAt_rej M bs).symm
  · rw [cleanWrap_ohomeAt_start]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [cw_orun_sim M A (ohomeAt M.start bs []) t hs i (le_of_lt hlt)]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · subst heq
      rw [cw_orun_sim M A (ohomeAt M.start bs []) i hs i le_rfl]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩

/-! ## 9. 出口的 `wr`：两个新停机态永不写缓冲（`hwrA` / `hwrR` 逐字接口） -/

theorem cleanWrap_hwrA (M : OTM Q (Option Bool)) :
    ∀ g : Option Bool, (cleanWrap M).wr (cleanWrap M).accept g = none :=
  fun g => cleanWrap_wr_inr M 0 g

theorem cleanWrap_hwrR (M : OTM Q (Option Bool)) :
    ∀ g : Option Bool, (cleanWrap M).wr (cleanWrap M).reject g = none :=
  fun g => cleanWrap_wr_inr M 1 g

/-! ## 10. 证否：`ODecidesInTime` ⇏ `CleanHaltsB_O (cleanWrap M)` -/

/-- 「在家」格局的状态就是那个参数。 -/
theorem ohomeAt_state_self {Q : Type} (q : Q) (bs buf : List Bool) :
    (ohomeAt q bs buf).cfg.state = q := by
  cases bs <;> rfl

/-- 反例机：起点**一步**进接受，并在那一步把一个 `true` 写进缓冲——
于是停机时缓冲 = `[true]`。它决定全集（`1` 步），但缓冲不空。 -/
def sloppyM : OTM (Fin 3) (Option Bool) where
  toTM :=
    { start := 0
      accept := 1
      reject := 2
      blank := none
      inp := some
      δ := fun q g => (if q = 0 then 1 else q, g, Dir.stay) }
  ask := 2
  yes := 1
  no := 2
  wr := fun q g => if q = 0 then some true else none

@[simp] theorem sloppyM_start : sloppyM.start = 0 := rfl
@[simp] theorem sloppyM_accept : sloppyM.accept = (1 : Fin 3) := rfl
@[simp] theorem sloppyM_reject : sloppyM.reject = (2 : Fin 3) := rfl
@[simp] theorem sloppyM_ask : sloppyM.ask = (2 : Fin 3) := rfl

/-- 反例机的第一步：从任何候选的「在家」出发，**一步**进接受，缓冲变成 `[true]`。 -/
theorem sloppyM_run_one (A : List Bool → Bool) (bs : List Bool) :
    sloppyM.orun A 1 (ohomeAt (0 : Fin 3) bs []) = ⟨homeAt (1 : Fin 3) bs, [true]⟩ := by
  cases bs <;>
    simp [OTM.orun, OTM.ostep, OTM.plain, sloppyM, TM.step, TM.halted, TM.move, homeAt, homeT]

/-- **证否第 6 条**。反例机 `sloppyM` 1 步决定全集，却永远不满足 `CleanHaltsB_O (cleanWrap ·)`：
包装机不能清空内层机停机时残留的缓冲（清空唯一途径是 `ask`，而 `ask` 的答案只能落到
`yes`/`no` 两个态上、会丢失「从哪个出口来」），而 `CleanHaltsB_O` 要求出口缓冲 = `[]`。 -/
theorem not_cleanWrap_sloppy (A : List Bool → Bool) (b : ℕ) :
    ¬ CleanHaltsB_O (cleanWrap sloppyM) A 1 b := by
  intro hc
  obtain ⟨t, htle, hstop, _⟩ := hc [false] (by simp)
  rw [cleanWrap_ohomeAt_start, sloppyM_start] at hstop
  -- 仿真段一步无停机
  have hs : ∀ i < 1, (sloppyM.orun A i (ohomeAt (0 : Fin 3) [false] [])).cfg.state
        ≠ sloppyM.accept ∧
      (sloppyM.orun A i (ohomeAt (0 : Fin 3) [false] [])).cfg.state ≠ sloppyM.reject := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    refine ⟨?_, ?_⟩
    · simp only [OTM.orun]
      rw [ohomeAt_state_self]; decide
    · simp only [OTM.orun]
      rw [ohomeAt_state_self]; decide
  -- 包装机的第一步 / 第二步（逐字）
  have hrun1 : (cleanWrap sloppyM).orun A 1 (cwOCfg (ohomeAt (0 : Fin 3) [false] []))
      = cwOCfg (⟨homeAt (1 : Fin 3) [false], [true]⟩ : OCfg (Fin 3) (Option Bool)) := by
    rw [cw_orun_sim sloppyM A (ohomeAt (0 : Fin 3) [false] []) 1 hs 1 le_rfl,
      sloppyM_run_one A [false]]
  have hrun2 : (cleanWrap sloppyM).orun A 2 (cwOCfg (ohomeAt (0 : Fin 3) [false] []))
      = cwExit (Sum.inr (0 : Fin 2))
          (⟨homeAt (1 : Fin 3) [false], [true]⟩ : OCfg (Fin 3) (Option Bool)) := by
    rw [OTM.orun_succ (M := cleanWrap sloppyM) A 1 (cwOCfg (ohomeAt (0 : Fin 3) [false] [])),
      hrun1]
    exact cw_ostep_acc sloppyM A (by decide) (ohomeAt_state_self (1 : Fin 3) [false] [true])
  rcases Nat.lt_or_ge t 2 with hsmall | hbig
  · interval_cases t
    · -- `t = 0`：状态 `inl 0`，两个出口都是 `inr _`
      simp only [OTM.orun] at hstop
      rcases hstop with h | h
      · have hs0 := congrArg (fun c => c.cfg.state) h
        exact Sum.inl_ne_inr (hs0 : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 2) = Sum.inr (0 : Fin 2))
      · have hs0 := congrArg (fun c => c.cfg.state) h
        exact Sum.inl_ne_inr (hs0 : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 2) = Sum.inr (1 : Fin 2))
    · -- `t = 1`：状态 `inl 1`
      rw [hrun1] at hstop
      rcases hstop with h | h
      · have hs1 := congrArg (fun c => c.cfg.state) h
        exact Sum.inl_ne_inr (hs1 : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 2) = Sum.inr (0 : Fin 2))
      · have hs1 := congrArg (fun c => c.cfg.state) h
        exact Sum.inl_ne_inr (hs1 : (Sum.inl (1 : Fin 3) : Fin 3 ⊕ Fin 2) = Sum.inr (1 : Fin 2))
  · -- `t ≥ 2`：缓冲恒 `[true]`（出口冻结），`CleanHaltsB_O` 要 `[]`
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbig
    rw [hk, OTM.orun_add, hrun2, cw_exit_frozen] at hstop
    rcases hstop with h | h
    · have hb := congrArg OCfg.buf h
      simp [cwExit] at hb
    · have hst := congrArg (fun c => c.cfg.state) h
      rw [ohomeAt_state_self] at hst
      simp [cwExit] at hst

/-- 反例机确实是「决定语言」的：`1` 步进接受态（对所有输入都接受）。 -/
theorem sloppyM_decides (A : List Bool → Bool) :
    ODecidesInTime sloppyM A Set.univ (fun _ => 1) := by
  intro x
  have hst : (sloppyM.orun A 1 (sloppyM.oinit x)).cfg.state = (1 : Fin 3) := by
    cases x <;>
      simp [OTM.orun, OTM.ostep, OTM.plain, OTM.oinit, TM.step, TM.halted, TM.move, TM.init,
        sloppyM]
  refine ⟨Or.inl hst, ?_⟩
  rw [hst]
  simp

/-- **第 6 条的完整反例**：一台 `1` 步决定全集的机器，其包装机对**任何** `b` 都不满足
`CleanHaltsB_O`。故 `ODecidesInTime M A p → CleanHaltsB_O (cleanWrap M) A m (p m + c)`
作为定理模式是**假的**。 -/
theorem decides_not_imp_clean (A : List Bool → Bool) :
    ODecidesInTime sloppyM A Set.univ (fun _ => 1) ∧
      ∀ b : ℕ, ¬ CleanHaltsB_O (cleanWrap sloppyM) A 1 b :=
  ⟨sloppyM_decides A, not_cleanWrap_sloppy A⟩

end CleanVerifier
end PvsNP
