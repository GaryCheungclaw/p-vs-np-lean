/-
# L284 · `ExactGapBigD` 的 `|x| ≤ 1` 派发守卫（短输入接入 `odo` 链）

`PrintsExactQueryAt` 要求**一台**机器对**所有** `x` 都恰好在其预算步停下并写出精确查询词。
`odo` 链（`CollapsePrinterExact.printer_exact_run`）只覆盖 `|x| ≥ 2`；
`CollapseExactSmallRun.smallOTM` 恰好覆盖 `|x| ≤ 1`（`small_run_nil` / `small_run_one`）。

本文件把两者接到一台**按输入长度分派的机器** `bigOTM s` 前面：

| 输入 | 守卫（2 步内） | 交给 | 步数 |
|---|---|---|---|
| `x = []`       | `g₀` 见空白 ⇒ 1 步直接进 `smallOTM` | `smallOTM` | `1 + (sqL0+2) + 1` |
| `x = [b]`      | `g₀` 右移、`g₀'` 见空白 ⇒ 左移回格 1 | `smallOTM` | `2 + (sqL1+2) + 1` |
| `2 ≤ |x|`      | `g₀` 右移、`g₀'` 见非空白 ⇒ 左移回格 1 | `odo` 链 | `2 + T_C + 1` |

三段都在「到询问态」后**再走一步**落进统一询问态 `gAsk`（`bigOTM.ask`）。
步数界 `bigT` 分段定义（`n = 0` / `n = 1` / `n ≥ 2`），每段多项式 ⇒ 取 max 仍多项式。

关键技术件（都在本文件内新证，零 sorry）：

* `orun_ask_no_early`：**终点是询问态 ⇒ 之前既不早问、也不早停**（靠 `yes = accept` /
  `no = reject` 与 `ask ≠ accept/reject`）。三段机器都用它把「嵌入模拟」的前提一次拿到。
* `stay_run_retape`：`smallOTM` 是「写回原符号 + 头不动」的机器，故其运行与带子两端无关
  —— 于是守卫回卷后「右边多一格空白」的带子与 `oinit [b]` 的带子跑出同样的轨迹。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；不改任何既有 `.lean`。
-/

import PvsNP.CollapsePrinterExact
import PvsNP.CollapseExactSmallRun
import PvsNP.OdoPolyBound
import PvsNP.CountedChainFin

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4000

namespace PvsNP

/-! ## §1 通用件（1）：询问态 ⇒ 之前不早停、不早问 -/

/-- **询问态前无早停 / 无早问**：若第 `T` 步停在询问态，则此前每步都没停机、也不在询问态。

这是「嵌入模拟」的标准前提。证明要点：停机是黏的（`orun_of_halted`）；
而一旦在 `ask` 上，下一步就是 `answer`，落 `yes`/`no` 即 `accept`/`reject`（停机）。 -/
theorem orun_ask_no_early {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    (O : List Bool → Bool)
    (hyes : M.yes = M.accept) (hno : M.no = M.reject)
    (haa : M.accept ≠ M.ask) (har : M.reject ≠ M.ask)
    {c : OCfg Q Γ} {T : ℕ} (h : (M.orun O T c).cfg.state = M.ask) :
    ∀ i < T, ¬ M.toTM.halted (M.orun O i c).cfg ∧ (M.orun O i c).cfg.state ≠ M.ask := by
  -- 停机是黏的：`i ≤ T` 时若已停机，则终点状态就是那个停机态
  have key : ∀ i ≤ T, M.toTM.halted (M.orun O i c).cfg → False := by
    intro i hi hhalt
    have hstable : M.orun O T c = M.orun O i c := by
      rw [show T = i + (T - i) from by omega, OTM.orun_add]
      exact OTM.orun_of_halted (M := M) O hhalt (T - i)
    rw [hstable] at h
    rcases hhalt with h1 | h1
    · exact haa (h1.symm.trans h)
    · exact har (h1.symm.trans h)
  intro i hi
  refine ⟨fun hhalt => key i (by omega) hhalt, ?_⟩
  intro ha
  -- 在 `i` 处是询问态 ⇒ 下一步 `answer` ⇒ 落接受/拒绝 ⇒ 之后不变
  have hnh : ¬ M.toTM.halted (M.orun O i c).cfg := fun hh => key i (by omega) hh
  have hstep : M.orun O (i + 1) c = M.answer (M.orun O i c) (O (M.orun O i c).buf) := by
    rw [OTM.orun_succ]
    unfold OTM.ostep
    rw [if_neg hnh, if_pos ha]
  have hhalt1 : M.toTM.halted (M.orun O (i + 1) c).cfg := by
    rw [hstep]
    show (M.answer (M.orun O i c) (O (M.orun O i c).buf)).cfg.state = M.accept ∨
      (M.answer (M.orun O i c) (O (M.orun O i c).buf)).cfg.state = M.reject
    show (if O (M.orun O i c).buf then M.yes else M.no) = M.accept ∨
      (if O (M.orun O i c).buf then M.yes else M.no) = M.reject
    by_cases hb : O (M.orun O i c).buf
    · left; rw [if_pos hb, hyes]
    · right; rw [if_neg hb, hno]
  exact (key (i + 1) (by omega) hhalt1).elim

/-! ## §2 通用件（2）：写回原符号 + 头不动的机器，轨迹与带子两端无关 -/

/-- 单步后头格符号不变（`δ` 写回原符号且方向 `stay`）。 -/
theorem stay_ostep_head {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (hwr : ∀ q g, (M.δ q g).2 = (g, Dir.stay)) (c : OCfg Q Γ) :
    (M.ostep O c).cfg.head = c.cfg.head := by
  simp only [OTM.ostep]
  by_cases hhalt : M.halted c.cfg
  · rw [if_pos hhalt]
  · rw [if_neg hhalt]
    by_cases ha : c.cfg.state = M.ask
    · rw [if_pos ha]
      rfl
    · rw [if_neg ha]
      simp only [OTM.plain, TM.step, if_neg hhalt]
      obtain ⟨s, cl, ca, cr⟩ := c.cfg
      have h1 : (M.δ s ca).2.1 = ca := by rw [hwr s ca]
      have h2 : (M.δ s ca).2.2 = Dir.stay := by rw [hwr s ca]
      rw [h1, h2]
      rfl

/-- 多步后头格符号不变。 -/
theorem stay_run_head {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (hwr : ∀ q g, (M.δ q g).2 = (g, Dir.stay)) (c : OCfg Q Γ) :
    ∀ t : ℕ, (M.orun O t c).cfg.head = c.cfg.head
  | 0 => rfl
  | t + 1 => by
    rw [OTM.orun_succ, stay_ostep_head M O hwr, stay_run_head M O hwr c t]

/-- **单步换带子（两端随意）**：头符号不变时，`ostep` 与「换掉左右带」可交换。 -/
theorem stay_ostep_retape {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (hwr : ∀ q g, (M.δ q g).2 = (g, Dir.stay)) (c : OCfg Q Γ) (l r : List Γ) (a : Γ)
    (hh : c.cfg.head = a) :
    M.ostep O ⟨⟨c.cfg.state, l, a, r⟩, c.buf⟩ =
      ⟨⟨(M.ostep O c).cfg.state, l, a, r⟩, (M.ostep O c).buf⟩ := by
  obtain ⟨⟨s, cl, ca, cr⟩, buf⟩ := c
  have hca : ca = a := hh
  rw [show a = ca from hca.symm]
  have h1 : (M.δ s ca).2.1 = ca := by rw [hwr s ca]
  have h2 : (M.δ s ca).2.2 = Dir.stay := by rw [hwr s ca]
  simp only [OTM.ostep, OTM.plain, OTM.answer, TM.step, TM.halted]
  by_cases hhalt : s = M.accept ∨ s = M.reject
  · simp only [if_pos hhalt]
  · simp only [if_neg hhalt]
    by_cases ha : s = M.ask
    · simp only [if_pos ha]
    · simp only [if_neg ha, h1, h2]
      rfl

theorem stay_run_retape {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (hwr : ∀ q g, (M.δ q g).2 = (g, Dir.stay)) (c : OCfg Q Γ) (l r : List Γ) (a : Γ)
    (hh : c.cfg.head = a) :
    ∀ t : ℕ,
      M.orun O t ⟨⟨c.cfg.state, l, a, r⟩, c.buf⟩ =
        ⟨⟨(M.orun O t c).cfg.state, l, a, r⟩, (M.orun O t c).buf⟩
  | 0 => rfl
  | t + 1 => by
    rw [OTM.orun_succ, stay_run_retape M O hwr c l r a hh t]
    conv_rhs => rw [OTM.orun_succ (M := M) O t c]
    exact stay_ostep_retape M O hwr (M.orun O t c) l r a
      (by rw [stay_run_head M O hwr c t]; exact hh)

/-! ## §3 派发机的零件 -/

/-- 小输入机的状态集。 -/
abbrev QS (s : SpaceDecider) : Type := Fin (sqAsk s + 3)

/-- `odo` 链的状态集：`odoTM s.d ▸ codeEmitOTM (codeTail s)`。 -/
abbrev QC (s : SpaceDecider) : Type := Fin (2 * s.d + 31) ⊕ Fin ((codeTail s).length + 3)

/-- `odo` 链（短的别名，便于写嵌入引理）。 -/
abbrev odoChain (s : SpaceDecider) : OTM (QC s) Γ₅ :=
  (odoTM s.d).oseq (codeEmitOTM (codeTail s))

/-- 派发机的状态集：守卫 `Fin 5` ⊕（小输入机 ⊕ `odo` 链）。 -/
abbrev QB (s : SpaceDecider) : Type := Fin 5 ⊕ (QS s ⊕ QC s)

/-- 守卫态：起点 `g0`。 -/
def g0 : Fin 5 := ⟨0, by decide⟩
/-- 守卫态：第二格检查 `g1`。 -/
def g1 : Fin 5 := ⟨1, by decide⟩
/-- 统一的询问态（派发机的 `ask`）。 -/
def gAsk : Fin 5 := ⟨2, by decide⟩
/-- 接受态。 -/
def gAcc : Fin 5 := ⟨3, by decide⟩
/-- 拒绝态。 -/
def gRej : Fin 5 := ⟨4, by decide⟩

/-- 小输入机状态的嵌入。 -/
def embS (s : SpaceDecider) (q : QS s) : QB s := Sum.inr (Sum.inl q)
/-- `odo` 链状态的嵌入。 -/
def embC (s : SpaceDecider) (q : QC s) : QB s := Sum.inr (Sum.inr q)

/-- 配置层嵌入（小输入机）。 -/
def cfgS (s : SpaceDecider) (c : Cfg (QS s) Γ₅) : Cfg (QB s) Γ₅ :=
  ⟨embS s c.state, c.left, c.head, c.right⟩

/-- 配置层嵌入（`odo` 链）。 -/
def cfgC (s : SpaceDecider) (c : Cfg (QC s) Γ₅) : Cfg (QB s) Γ₅ :=
  ⟨embC s c.state, c.left, c.head, c.right⟩

/-- 带缓冲的配置层嵌入（小输入机）。 -/
def embSoc (s : SpaceDecider) (c : OCfg (QS s) Γ₅) : OCfg (QB s) Γ₅ :=
  ⟨cfgS s c.cfg, c.buf⟩

/-- 带缓冲的配置层嵌入（`odo` 链）。 -/
def embCoc (s : SpaceDecider) (c : OCfg (QC s) Γ₅) : OCfg (QB s) Γ₅ :=
  ⟨cfgC s c.cfg, c.buf⟩

/-- 派发机的转移表：守卫两步分流；两条支在到达各自询问态后统一落到 `gAsk`。 -/
def bigδ (s : SpaceDecider) : QB s → Γ₅ → QB s × Γ₅ × Dir
  | Sum.inl g, sym =>
      if g = g0 then
        (if sym = (0 : Γ₅) then (embS s (smallOTM s).start, sym, Dir.stay)
          else (Sum.inl g1, sym, Dir.right))
      else if g = g1 then
        (if sym = (0 : Γ₅) then (embS s (smallOTM s).start, sym, Dir.left)
          else (embC s (odoChain s).start, sym, Dir.left))
      else (Sum.inl g, sym, Dir.stay)
  | Sum.inr (Sum.inl q), sym =>
      if q = (smallOTM s).ask then (Sum.inl gAsk, sym, Dir.stay)
      else (embS s ((smallOTM s).δ q sym).1, ((smallOTM s).δ q sym).2.1,
        ((smallOTM s).δ q sym).2.2)
  | Sum.inr (Sum.inr q), sym =>
      if q = (odoChain s).ask then (Sum.inl gAsk, sym, Dir.stay)
      else (embC s ((odoChain s).δ q sym).1, ((odoChain s).δ q sym).2.1,
        ((odoChain s).δ q sym).2.2)

/-- 派发机的写缓冲：守卫不写；两条支最后一步（到 `gAsk`）也不写。 -/
def bigwr (s : SpaceDecider) : QB s → Γ₅ → Option Bool
  | Sum.inl _, _ => none
  | Sum.inr (Sum.inl q), sym =>
      if q = (smallOTM s).ask then none else (smallOTM s).wr q sym
  | Sum.inr (Sum.inr q), sym =>
      if q = (odoChain s).ask then none else (odoChain s).wr q sym

/-- **派发机**：守卫 → 小输入机 / `odo` 链，统一询问态 `gAsk`。 -/
def bigOTM (s : SpaceDecider) : OTM (QB s) Γ₅ where
  start := Sum.inl g0
  accept := Sum.inl gAcc
  reject := Sum.inl gRej
  blank := 0
  inp := (odoChain s).toTM.inp
  ask := Sum.inl gAsk
  yes := Sum.inl gAcc
  no := Sum.inl gRej
  wr := bigwr s
  δ := bigδ s

/-! ### §3.1 基本字段 -/

theorem big_ask_ne_accept (s : SpaceDecider) :
    (bigOTM s).ask ≠ (bigOTM s).accept := by
  intro h
  have h' : (gAsk : Fin 5).val = gAcc.val := congrArg Fin.val (Sum.inl.inj h)
  exact absurd h' (by decide)

theorem big_ask_ne_reject (s : SpaceDecider) :
    (bigOTM s).ask ≠ (bigOTM s).reject := by
  intro h
  have h' : (gAsk : Fin 5).val = gRej.val := congrArg Fin.val (Sum.inl.inj h)
  exact absurd h' (by decide)

theorem big_accept_ne_reject (s : SpaceDecider) :
    (bigOTM s).accept ≠ (bigOTM s).reject := by
  intro h
  have h' : (gAcc : Fin 5).val = gRej.val := congrArg Fin.val (Sum.inl.inj h)
  exact absurd h' (by decide)

theorem small_ask_ne_accept (s : SpaceDecider) :
    (smallOTM s).ask ≠ (smallOTM s).accept := by
  intro h
  have h' := congrArg Fin.val h
  rw [smallOTM_ask_val, smallOTM_accept_val] at h'
  omega

theorem small_ask_ne_reject (s : SpaceDecider) :
    (smallOTM s).ask ≠ (smallOTM s).reject := by
  intro h
  have h' := congrArg Fin.val h
  rw [smallOTM_ask_val, smallOTM_reject_val] at h'
  omega

theorem odoChain_ask_ne_accept (s : SpaceDecider) :
    (odoChain s).ask ≠ (odoChain s).accept := by
  intro h
  have h' := congrArg Fin.val (Sum.inr.inj h)
  simp only [odoChain, OTM.oseq, codeEmitOTM] at h'
  omega

theorem odoChain_ask_ne_reject (s : SpaceDecider) :
    (odoChain s).ask ≠ (odoChain s).reject := by
  intro h
  have h' := congrArg Fin.val (Sum.inr.inj h)
  simp only [odoChain, OTM.oseq, codeEmitOTM] at h'
  omega

theorem odoChain_yes (s : SpaceDecider) : (odoChain s).yes = (odoChain s).accept := rfl
theorem odoChain_no (s : SpaceDecider) : (odoChain s).no = (odoChain s).reject := rfl
theorem small_yes (s : SpaceDecider) : (smallOTM s).yes = (smallOTM s).accept := rfl
theorem small_no (s : SpaceDecider) : (smallOTM s).no = (smallOTM s).reject := rfl

/-- 小输入机是「写回原符号 + 头不动」的机器。 -/
theorem small_wb (s : SpaceDecider) :
    ∀ q g, ((smallOTM s).δ q g).2 = (g, Dir.stay) := by
  intro q g
  rfl

end PvsNP
