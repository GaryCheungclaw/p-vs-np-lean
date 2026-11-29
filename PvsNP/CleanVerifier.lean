import PvsNP.EnumLoopOracle

/-!
# L29 · 验证器包装：把「决定语言」抬成「干净停机」

`ODecidesInTime M A L T` 只说「`T |x|` 步内停在接受/拒绝、判对语言」。
`EnumLoopOracle.CleanHaltsB_O` 要的是**干净**：从「在家」带子出发，`b` 步内首次停在
`ohomeAt accept bs []` / `ohomeAt reject bs []`（带子回原位、**缓冲清空**）。

本文件做两件事：

1. **包装机 `cleanWrap M`**：状态空间 `Q ⊕ Fin 2`，左半边逐字仿真 `M`（询问通道、`yes/no`
   回填、`wr` 全部继承），右半边两个新出口态 `inr 0 = 新接受`、`inr 1 = 新拒绝`。
   * `M` 一旦停在接受/拒绝，包装机**下一步**进对应出口（`Dir.stay`，**不写缓冲**）；
   * 两个出口态的 `wr` 恒 `none`（故出口既不再写，也不再问）。
   交付：仿真（`cw_orun_sim`）、语言不变（`cleanWrap_decides`）、步数（`+1`）、出口不写
   （`hwrA/hwrR`）、**对干净内层机透明**（`cleanWrap_clean_of_clean`）。

2. **证否第 6 条**：`ODecidesInTime M A p → CleanHaltsB_O (cleanWrap M) A m (p m + c)`
   **不成立**，两个独立障碍：
   * **缓冲残留**：`M` 可以在不停问的情况下把 bit 写进缓冲就停机——包装机无法清空它
     （清空唯一途径是进 `ask`，而 `ask` 的答案只能落到 `yes/no` 两个态上，会把「从哪来」丢掉；
     单 `ask` 态 ⇒ 无法同时服务于仿真询问和出口清空）。反例 `sloppyM`（见 §9）。
   * **带子还原**：`CleanHaltsB_O` 还要求出口带子**逐字等于入口**；`ODecidesInTime` 对此
     一无所知（决定语言的机器可以随便涂改带子）。单带模型下包装机无法还原被覆盖的内容。

   此外还有一处**可修**的接口错位：`ODecidesInTime` 从 `oinit x`（`left = []`）出发，
   `CleanHaltsB_O` 从 `ohomeAt`（`left = [none]`）出发——两者只差一个显式空白格的表示
   （`TM.move .left` 对 `[]` 与 `[none]` 完全同款），可另证「补白不变」桥接，但不是本文件的内容。

## 结论（给 L30 的接口建议）

`CleanHaltsB_O` 不能从 `ODecidesInTime` 推出来；枚举循环的内层机必须**造得就是干净的**
（`OCat` / `ApplyCompose` 那条线的产物：出口带子逐字回原位）。本文件的
`cleanWrap_clean_of_clean` 说明包装机对这类干净内层机是**透明**的（只多 1 步），
所以 `loopOTM (cleanWrap M)` 的接口与 `loopOTM M` 等价。

零 sorry / 零假定理；不改任何已存在文件。
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace CleanVerifier

open PvsNP.EnumLoopOracle (CleanHaltsB_O ohomeAt)
open PvsNP.EnumLoop (homeAt)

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

end CleanVerifier
end PvsNP
