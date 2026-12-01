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
      if g.val = 0 then
        (if sym.val = 0 then (embS s (smallOTM s).start, sym, Dir.stay)
          else (Sum.inl g1, sym, Dir.right))
      else if g.val = 1 then
        (if sym.val = 0 then (embS s (smallOTM s).start, sym, Dir.left)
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

/-! ## §4 嵌入模拟（小输入支） -/

theorem big_halted_cfgS (s : SpaceDecider) (c : Cfg (QS s) Γ₅) :
    ¬ (bigOTM s).halted (cfgS s c) := by
  rintro (h | h)
  · have h' : (Sum.inl gAcc : QB s) = Sum.inr (Sum.inl c.state) := by
      simpa [bigOTM, cfgS, embS] using h.symm
    exact Sum.inl_ne_inr h'
  · have h' : (Sum.inl gRej : QB s) = Sum.inr (Sum.inl c.state) := by
      simpa [bigOTM, cfgS, embS] using h.symm
    exact Sum.inl_ne_inr h'

theorem big_ask_cfgS (s : SpaceDecider) (c : Cfg (QS s) Γ₅) :
    (cfgS s c).state ≠ (bigOTM s).ask := by
  intro h
  have h' : (Sum.inl gAsk : QB s) = Sum.inr (Sum.inl c.state) := by
    simpa [bigOTM, cfgS, embS] using h.symm
  exact Sum.inl_ne_inr h'

/-- 带子动作与状态嵌入可交换（小输入支）。 -/
theorem move_embS (s : SpaceDecider) (q : QS s) (l : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (d : Dir) :
    (bigOTM s).toTM.move (embS s q) l a r d
      = cfgS s ((smallOTM s).toTM.move q l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

/-- 单步（配置层）与小输入机一致。 -/
theorem step_embS (s : SpaceDecider) (c : Cfg (QS s) Γ₅)
    (hnh : ¬ (smallOTM s).halted c) (hna : c.state ≠ (smallOTM s).ask) :
    (bigOTM s).toTM.step (cfgS s c) = cfgS s ((smallOTM s).toTM.step c) := by
  rw [TM.step, if_neg (big_halted_cfgS s c), TM.step, if_neg hnh]
  obtain ⟨q, l, a, r⟩ := c
  simp only [cfgS, embS, bigOTM, bigδ, if_neg hna]
  exact move_embS s _ l a r _

/-- 单步（`ostep` 层）：不在询问态时与小输入机一致（含缓冲）。 -/
theorem ostep_embS (s : SpaceDecider) (O : List Bool → Bool) (c : OCfg (QS s) Γ₅)
    (hnh : ¬ (smallOTM s).halted c.cfg) (hna : c.cfg.state ≠ (smallOTM s).ask) :
    (bigOTM s).ostep O (embSoc s c) = embSoc s ((smallOTM s).ostep O c) := by
  have hnh' : ¬ (bigOTM s).halted (embSoc s c).cfg := big_halted_cfgS s c.cfg
  have hna' : (embSoc s c).cfg.state ≠ (bigOTM s).ask := big_ask_cfgS s c.cfg
  have hwr : (bigOTM s).wr (embSoc s c).cfg.state (embSoc s c).cfg.head
      = (smallOTM s).wr c.cfg.state c.cfg.head := by
    simp only [embSoc, cfgS, embS, bigOTM, bigwr, if_neg hna]
  have hstep : (bigOTM s).toTM.step (embSoc s c).cfg
      = cfgS s ((smallOTM s).toTM.step c.cfg) := step_embS s c.cfg hnh hna
  have hpl : (bigOTM s).plain (embSoc s c) = embSoc s ((smallOTM s).plain c) := by
    simp only [OTM.plain]
    rw [hstep, hwr]
    rfl
  rw [show (bigOTM s).ostep O (embSoc s c) = (bigOTM s).plain (embSoc s c) from by
        rw [OTM.ostep, if_neg hnh', if_neg hna'],
      hpl,
      show (smallOTM s).ostep O c = (smallOTM s).plain c from by
        rw [OTM.ostep, if_neg hnh, if_neg hna]]

/-- 多步（`orun` 层）：前提是「这段路里既不早停、也不早问」。 -/
theorem run_embS (s : SpaceDecider) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (QS s) Γ₅),
      (∀ i < t, ¬ (smallOTM s).halted ((smallOTM s).orun O i c).cfg ∧
        ((smallOTM s).orun O i c).cfg.state ≠ (smallOTM s).ask) →
      (bigOTM s).orun O t (embSoc s c) = embSoc s ((smallOTM s).orun O t c)
  | 0, c, _ => rfl
  | t + 1, c, h => by
    rw [OTM.orun_succ, run_embS s O t c (fun i hi => h i (by omega))]
    conv_rhs => rw [OTM.orun_succ (smallOTM s) O t c]
    exact ostep_embS s O ((smallOTM s).orun O t c) (h t (by omega)).1 (h t (by omega)).2

/-! ## §5 嵌入模拟（`odo` 链支） -/

theorem big_halted_cfgC (s : SpaceDecider) (c : Cfg (QC s) Γ₅) :
    ¬ (bigOTM s).halted (cfgC s c) := by
  rintro (h | h)
  · have h' : (Sum.inl gAcc : QB s) = Sum.inr (Sum.inr c.state) := by
      simpa [bigOTM, cfgC, embC] using h.symm
    exact Sum.inl_ne_inr h'
  · have h' : (Sum.inl gRej : QB s) = Sum.inr (Sum.inr c.state) := by
      simpa [bigOTM, cfgC, embC] using h.symm
    exact Sum.inl_ne_inr h'

theorem big_ask_cfgC (s : SpaceDecider) (c : Cfg (QC s) Γ₅) :
    (cfgC s c).state ≠ (bigOTM s).ask := by
  intro h
  have h' : (Sum.inl gAsk : QB s) = Sum.inr (Sum.inr c.state) := by
    simpa [bigOTM, cfgC, embC] using h.symm
  exact Sum.inl_ne_inr h'

theorem move_embC (s : SpaceDecider) (q : QC s) (l : List Γ₅) (a : Γ₅) (r : List Γ₅)
    (d : Dir) :
    (bigOTM s).toTM.move (embC s q) l a r d
      = cfgC s ((odoChain s).toTM.move q l a r d) := by
  cases d <;> cases l <;> cases r <;> rfl

theorem step_embC (s : SpaceDecider) (c : Cfg (QC s) Γ₅)
    (hnh : ¬ (odoChain s).halted c) (hna : c.state ≠ (odoChain s).ask) :
    (bigOTM s).toTM.step (cfgC s c) = cfgC s ((odoChain s).toTM.step c) := by
  rw [TM.step, if_neg (big_halted_cfgC s c), TM.step, if_neg hnh]
  obtain ⟨q, l, a, r⟩ := c
  simp only [cfgC, embC, bigOTM, bigδ, if_neg hna]
  exact move_embC s ((odoChain s).δ q a).1 l ((odoChain s).δ q a).2.1 r
    ((odoChain s).δ q a).2.2

theorem ostep_embC (s : SpaceDecider) (O : List Bool → Bool) (c : OCfg (QC s) Γ₅)
    (hnh : ¬ (odoChain s).halted c.cfg) (hna : c.cfg.state ≠ (odoChain s).ask) :
    (bigOTM s).ostep O (embCoc s c) = embCoc s ((odoChain s).ostep O c) := by
  have hnh' : ¬ (bigOTM s).halted (embCoc s c).cfg := big_halted_cfgC s c.cfg
  have hna' : (embCoc s c).cfg.state ≠ (bigOTM s).ask := big_ask_cfgC s c.cfg
  have hwr : (bigOTM s).wr (embCoc s c).cfg.state (embCoc s c).cfg.head
      = (odoChain s).wr c.cfg.state c.cfg.head := by
    simp only [embCoc, cfgC, embC, bigOTM, bigwr, if_neg hna]
  have hstep : (bigOTM s).toTM.step (embCoc s c).cfg
      = cfgC s ((odoChain s).toTM.step c.cfg) := step_embC s c.cfg hnh hna
  have hpl : (bigOTM s).plain (embCoc s c) = embCoc s ((odoChain s).plain c) := by
    simp only [OTM.plain]
    rw [hstep, hwr]
    rfl
  rw [show (bigOTM s).ostep O (embCoc s c) = (bigOTM s).plain (embCoc s c) from by
        rw [OTM.ostep, if_neg hnh', if_neg hna'],
      hpl,
      show (odoChain s).ostep O c = (odoChain s).plain c from by
        rw [OTM.ostep, if_neg hnh, if_neg hna]]

theorem run_embC (s : SpaceDecider) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (QC s) Γ₅),
      (∀ i < t, ¬ (odoChain s).halted ((odoChain s).orun O i c).cfg ∧
        ((odoChain s).orun O i c).cfg.state ≠ (odoChain s).ask) →
      (bigOTM s).orun O t (embCoc s c) = embCoc s ((odoChain s).orun O t c)
  | 0, c, _ => rfl
  | t + 1, c, h => by
    rw [OTM.orun_succ, run_embC s O t c (fun i hi => h i (by omega))]
    conv_rhs => rw [OTM.orun_succ (odoChain s) O t c]
    exact ostep_embC s O ((odoChain s).orun O t c) (h t (by omega)).1 (h t (by omega)).2


/-! ## §5.5 守卫转移表的取値 -/

theorem odoChain_inp (s : SpaceDecider) (b : Bool) :
    (odoChain s).toTM.inp b = (if b then c1 else cX) := rfl

theorem odoChain_inp_val_ne (s : SpaceDecider) (b : Bool) :
    ((odoChain s).toTM.inp b).val ≠ 0 := by
  rw [odoChain_inp]
  cases b <;> decide

theorem bigwr_g0 (s : SpaceDecider) (a : Γ₅) : bigwr s (Sum.inl g0) a = none := rfl
theorem bigwr_g1 (s : SpaceDecider) (a : Γ₅) : bigwr s (Sum.inl g1) a = none := rfl

/-! ## §6 守卫挡位（单步 / 两步） -/

theorem big_oinit_nil (s : SpaceDecider) :
    (bigOTM s).oinit [] = ⟨⟨Sum.inl g0, [], (0 : Γ₅), []⟩, []⟩ := rfl

theorem big_oinit_cons (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    (bigOTM s).oinit (b :: bs) =
      ⟨⟨Sum.inl g0, [], (odoChain s).toTM.inp b, bs.map (odoChain s).toTM.inp⟩, []⟩ := rfl

/-- 守卫第一挡：空输入（`|x| = 0`），1 步直接进小输入机起点。 -/
theorem big_ostep_g0_blank (s : SpaceDecider) (O : List Bool → Bool) (r : List Γ₅)
    (pre : List Bool) :
    (bigOTM s).ostep O ⟨⟨Sum.inl g0, [], (0 : Γ₅), r⟩, pre⟩ =
      embSoc s ⟨⟨(smallOTM s).start, [], (0 : Γ₅), r⟩, pre⟩ := by
  have hnh : ¬ (bigOTM s).halted (⟨⟨Sum.inl g0, [], (0 : Γ₅), r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg := by
    rintro (h | h)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  have hna : (⟨⟨Sum.inl g0, [], (0 : Γ₅), r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg.state
      ≠ (bigOTM s).ask := by
    intro h
    exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain, TM.step, if_neg hnh]
  simp [bigOTM, bigδ, bigwr, embS, embSoc, cfgS, g0, g1, TM.move]

/-- 守卫第一挡：非空输入，右移一格到第二格。 -/
theorem big_ostep_g0_nb (s : SpaceDecider) (O : List Bool → Bool) (a : Γ₅) (ha : a.val ≠ 0)
    (r : List Γ₅) (pre : List Bool) :
    (bigOTM s).ostep O ⟨⟨Sum.inl g0, [], a, r⟩, pre⟩ =
      ⟨⟨Sum.inl g1, [a], r.headD 0, r.tail⟩, pre⟩ := by
  have hnh : ¬ (bigOTM s).halted (⟨⟨Sum.inl g0, [], a, r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg := by
    rintro (h | h)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  have hna : (⟨⟨Sum.inl g0, [], a, r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg.state
      ≠ (bigOTM s).ask := by
    intro h
    exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain, TM.step, if_neg hnh]
  cases r with
  | nil => simp [bigOTM, bigδ, bigwr, embS, g0, g1, TM.move, ha]
  | cons b r' => simp [bigOTM, bigδ, bigwr, embS, g0, g1, TM.move, ha]

/-- 守卫第二挡：第二格是空白（`|x| = 1`），左移回格 1 后进小输入机起点。 -/
theorem big_ostep_g1_blank (s : SpaceDecider) (O : List Bool → Bool) (l r : List Γ₅)
    (pre : List Bool) (hl : l ≠ []) :
    (bigOTM s).ostep O ⟨⟨Sum.inl g1, l, (0 : Γ₅), r⟩, pre⟩ =
      ⟨⟨embS s (smallOTM s).start, l.tail, l.headD 0, (0 : Γ₅) :: r⟩, pre⟩ := by
  have hnh : ¬ (bigOTM s).halted (⟨⟨Sum.inl g1, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg := by
    rintro (h | h)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  have hna : (⟨⟨Sum.inl g1, l, (0 : Γ₅), r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg.state
      ≠ (bigOTM s).ask := by
    intro h
    exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain, TM.step, if_neg hnh]
  cases l with
  | nil => exact absurd rfl hl
  | cons b l' => simp [bigOTM, bigδ, bigwr, embS, g0, g1, TM.move]

/-- 守卫第二挡：第二格非空白（`|x| ≥ 2`），左移回格 1 后进 `odo` 链起点。 -/
theorem big_ostep_g1_nb (s : SpaceDecider) (O : List Bool → Bool) (l : List Γ₅) (a : Γ₅)
    (ha : a.val ≠ 0) (r : List Γ₅) (pre : List Bool) (hl : l ≠ []) :
    (bigOTM s).ostep O ⟨⟨Sum.inl g1, l, a, r⟩, pre⟩ =
      ⟨⟨embC s (odoChain s).start, l.tail, l.headD 0, a :: r⟩, pre⟩ := by
  have hnh : ¬ (bigOTM s).halted (⟨⟨Sum.inl g1, l, a, r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg := by
    rintro (h | h)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
    · exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  have hna : (⟨⟨Sum.inl g1, l, a, r⟩, pre⟩ : OCfg (QB s) Γ₅).cfg.state
      ≠ (bigOTM s).ask := by
    intro h
    exact absurd (congrArg Fin.val (Sum.inl.inj h)) (by decide)
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain, TM.step, if_neg hnh]
  cases l with
  | nil => exact absurd rfl hl
  | cons b l' => simp [bigOTM, bigδ, bigwr, embC, g0, g1, TM.move, ha]

/-! ## §7 两条支的「收口」步（到统一询问态） -/

theorem big_ostep_redirectS (s : SpaceDecider) (O : List Bool → Bool) (c : OCfg (QS s) Γ₅)
    (hc : c.cfg.state = (smallOTM s).ask) :
    (bigOTM s).ostep O (embSoc s c) =
      ⟨⟨Sum.inl gAsk, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩ := by
  obtain ⟨⟨q, l, a, r⟩, buf⟩ := c
  have hq : q = (smallOTM s).ask := hc
  have hnh : ¬ (bigOTM s).halted (embSoc s ⟨⟨q, l, a, r⟩, buf⟩).cfg := big_halted_cfgS s _
  have hna : (embSoc s ⟨⟨q, l, a, r⟩, buf⟩).cfg.state ≠ (bigOTM s).ask := big_ask_cfgS s _
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain, TM.step, if_neg hnh]
  simp [bigOTM, bigδ, bigwr, embS, embSoc, cfgS, g0, g1, TM.move, hq]

theorem big_ostep_redirectC (s : SpaceDecider) (O : List Bool → Bool) (c : OCfg (QC s) Γ₅)
    (hc : c.cfg.state = (odoChain s).ask) :
    (bigOTM s).ostep O (embCoc s c) =
      ⟨⟨Sum.inl gAsk, c.cfg.left, c.cfg.head, c.cfg.right⟩, c.buf⟩ := by
  obtain ⟨⟨q, l, a, r⟩, buf⟩ := c
  have hq : q = (odoChain s).ask := hc
  have hnh : ¬ (bigOTM s).halted (embCoc s ⟨⟨q, l, a, r⟩, buf⟩).cfg := big_halted_cfgC s _
  have hna : (embCoc s ⟨⟨q, l, a, r⟩, buf⟩).cfg.state ≠ (bigOTM s).ask := big_ask_cfgC s _
  rw [OTM.ostep, if_neg hnh, if_neg hna, OTM.plain, TM.step, if_neg hnh]
  simp [bigOTM, bigδ, bigwr, embC, embCoc, cfgC, g0, g1, TM.move, hq]

/-! ## §8 三段总账 -/

/-- 步数函数：`n = 0` / `n = 1` / `n ≥ 2` 各一段。 -/
def bigT (s : SpaceDecider) : ℕ → ℕ
  | 0 => sqL0 s + 4
  | 1 => sqL1 s + 5
  | (n + 2) => odoTotalSteps s.d (n + 2) + (codeTail s).length + 4

theorem bigT_zero (s : SpaceDecider) : bigT s 0 = sqL0 s + 4 := rfl
theorem bigT_one (s : SpaceDecider) : bigT s 1 = sqL1 s + 5 := rfl
theorem bigT_succ_succ (s : SpaceDecider) (n : ℕ) :
    bigT s (n + 2) = odoTotalSteps s.d (n + 2) + (codeTail s).length + 4 := rfl

theorem bigT_poly (s : SpaceDecider) : PolyBoundedSteps (bigT s) := by
  refine ⟨sqL0 s + 4 + (sqL1 s + 5) + (500 * (s.d + 1) ^ 3 + (codeTail s).length + 4),
    s.d + 3, fun n => ?_⟩
  match n with
  | 0 =>
    rw [bigT_zero]
    have h1 : 1 ≤ (0 + 1) ^ (s.d + 3) := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_left (sqL0 s + 4 + (sqL1 s + 5)
      + (500 * (s.d + 1) ^ 3 + (codeTail s).length + 4)) h1
    omega
  | 1 =>
    rw [bigT_one]
    have h1 : 1 ≤ (1 + 1) ^ (s.d + 3) := Nat.one_le_pow _ _ (by omega)
    have := Nat.mul_le_mul_left (sqL0 s + 4 + (sqL1 s + 5)
      + (500 * (s.d + 1) ^ 3 + (codeTail s).length + 4)) h1
    omega
  | (k + 2) =>
    rw [bigT_succ_succ]
    have h1 : odoTotalSteps s.d (k + 2) ≤ 500 * (s.d + 1) ^ 3 * (k + 2 + 1) ^ (s.d + 3) :=
      odoTotalSteps_le s.d (k + 2)
    have h2 : 1 ≤ (k + 2 + 1) ^ (s.d + 3) := Nat.one_le_pow _ _ (by omega)
    have h3 : (codeTail s).length + 4
        ≤ ((codeTail s).length + 4) * (k + 2 + 1) ^ (s.d + 3) := by
      calc (codeTail s).length + 4 = ((codeTail s).length + 4) * 1 := by ring
        _ ≤ ((codeTail s).length + 4) * (k + 2 + 1) ^ (s.d + 3) := Nat.mul_le_mul_left _ h2
    have h4 : odoTotalSteps s.d (k + 2) + ((codeTail s).length + 4)
        ≤ (500 * (s.d + 1) ^ 3 + ((codeTail s).length + 4)) * (k + 2 + 1) ^ (s.d + 3) := by
      calc odoTotalSteps s.d (k + 2) + ((codeTail s).length + 4)
          ≤ 500 * (s.d + 1) ^ 3 * (k + 2 + 1) ^ (s.d + 3)
            + ((codeTail s).length + 4) * (k + 2 + 1) ^ (s.d + 3) := Nat.add_le_add h1 h3
        _ = (500 * (s.d + 1) ^ 3 + ((codeTail s).length + 4)) * (k + 2 + 1) ^ (s.d + 3) := by
            ring
    have h5 : (500 * (s.d + 1) ^ 3 + ((codeTail s).length + 4)) * (k + 2 + 1) ^ (s.d + 3)
        ≤ (sqL0 s + 4 + (sqL1 s + 5) + (500 * (s.d + 1) ^ 3 + (codeTail s).length + 4))
          * (k + 2 + 1) ^ (s.d + 3) := Nat.mul_le_mul_right _ (by omega)
    have h6 : k + 2 + 1 = (k + 2) + 1 := rfl
    calc odoTotalSteps s.d (k + 2) + (codeTail s).length + 4
        = odoTotalSteps s.d (k + 2) + ((codeTail s).length + 4) := by ring
      _ ≤ _ := h4
      _ ≤ _ := h5

/-! ## §9 三段打印（`n = 0` / `n = 1` / `n ≥ 2`） -/

theorem big_prints_nil (s : SpaceDecider) (hd : 3 ≤ s.d) (O : List Bool → Bool) :
    (bigOTM s).orun O (bigT s 0) ((bigOTM s).oinit []) =
      ⟨⟨Sum.inl gAsk, [], (0 : Γ₅), []⟩,
        codeQuery s ([] : List Bool) (0 ^ s.d + s.d)⟩ := by
  have hgu : (bigOTM s).orun O 1 ((bigOTM s).oinit []) = embSoc s ((smallOTM s).oinit []) := by
    show (bigOTM s).ostep O ((bigOTM s).oinit []) = _
    rw [big_oinit_nil s, big_ostep_g0_blank s O [] []]
    rfl
  have hsm := small_run_nil s (by omega) O
  have hpre : ∀ i < sqL0 s + 2,
      ¬ (smallOTM s).halted ((smallOTM s).orun O i ((smallOTM s).oinit [])).cfg ∧
      ((smallOTM s).orun O i ((smallOTM s).oinit [])).cfg.state ≠ (smallOTM s).ask :=
    orun_ask_no_early (smallOTM s) O (small_yes s) (small_no s)
      (fun h' => small_ask_ne_accept s h'.symm) (fun h' => small_ask_ne_reject s h'.symm)
      (by rw [hsm]; exact Fin.ext (by rw [smallOTM_ask_val]))
  have hrun := run_embS s O (sqL0 s + 2) ((smallOTM s).oinit []) hpre
  rw [bigT_zero, show sqL0 s + 4 = (1 + (sqL0 s + 2)) + 1 from by ring,
    OTM.orun_add, OTM.orun_add, hgu, hrun, hsm]
  show (bigOTM s).ostep O (embSoc s ⟨⟨(smallOTM s).ask, [], (0 : Γ₅), []⟩,
      codeQuery s [] (0 ^ s.d + s.d)⟩) = _
  rw [big_ostep_redirectS s O _ rfl]

/-- 守卫回卷后的「补一格空白」配置：`smallOTM` 跑出与 `oinit [b]` 相同的轨迹。 -/
theorem small_run_one_padded (s : SpaceDecider) (b : Bool) (O : List Bool → Bool) :
    (smallOTM s).orun O (sqL1 s + 2)
        ⟨⟨(smallOTM s).start, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩, []⟩ =
      ⟨⟨(smallOTM s).ask, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩,
        codeQuery s [b] (1 + s.d)⟩ := by
  have hret := stay_run_retape (smallOTM s) O (small_wb s) ((smallOTM s).oinit [b])
    [] [(0 : Γ₅)] ((odoChain s).toTM.inp b) rfl (sqL1 s + 2)
  rw [small_run_one s b O] at hret
  rw [show ((smallOTM s).oinit [b]).cfg.state = (smallOTM s).start from rfl,
    show ((smallOTM s).oinit [b]).buf = [] from rfl] at hret
  exact hret

theorem big_prints_one (s : SpaceDecider) (hd : 3 ≤ s.d) (b : Bool) (O : List Bool → Bool) :
    (bigOTM s).orun O (bigT s 1) ((bigOTM s).oinit [b]) =
      ⟨⟨Sum.inl gAsk, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩,
        codeQuery s [b] (([b].length : ℕ) ^ s.d + s.d)⟩ := by
  have hgu2 : (bigOTM s).orun O 2 ((bigOTM s).oinit [b]) =
      embSoc s ⟨⟨(smallOTM s).start, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩, []⟩ := by
    show (bigOTM s).ostep O ((bigOTM s).ostep O ((bigOTM s).oinit [b])) = _
    rw [big_oinit_cons s b []]
    simp only [List.map_nil]
    rw [big_ostep_g0_nb s O ((odoChain s).toTM.inp b) (odoChain_inp_val_ne s b) [] []]
    simp only [List.headD_nil, List.tail_nil]
    rw [big_ostep_g1_blank s O [(odoChain s).toTM.inp b] [] [] (by simp)]
    simp [embSoc, cfgS, embS]
  have hret := small_run_one_padded s b O
  have hpre : ∀ i < sqL1 s + 2,
      ¬ (smallOTM s).halted ((smallOTM s).orun O i
        ⟨⟨(smallOTM s).start, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩, []⟩).cfg ∧
      ((smallOTM s).orun O i
        ⟨⟨(smallOTM s).start, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩, []⟩).cfg.state
        ≠ (smallOTM s).ask :=
    orun_ask_no_early (smallOTM s) O (small_yes s) (small_no s)
      (fun h' => small_ask_ne_accept s h'.symm) (fun h' => small_ask_ne_reject s h'.symm)
      (by rw [hret])
  have hrun := run_embS s O (sqL1 s + 2)
    ⟨⟨(smallOTM s).start, [], (odoChain s).toTM.inp b, [(0 : Γ₅)]⟩, []⟩ hpre
  rw [bigT_one, show sqL1 s + 5 = (2 + (sqL1 s + 2)) + 1 from by ring,
    OTM.orun_add, OTM.orun_add, hgu2, hrun, hret]
  show (bigOTM s).ostep O (embSoc s ⟨⟨(smallOTM s).ask, [], (odoChain s).toTM.inp b,
      [(0 : Γ₅)]⟩, codeQuery s [b] (1 + s.d)⟩) = _
  rw [big_ostep_redirectS s O _ rfl]
  rw [show ([b].length : ℕ) ^ s.d + s.d = 1 + s.d from by simp]

theorem embCoc_odoChain_oinit (s : SpaceDecider) (b : Bool) (bs : List Bool) :
    embCoc s ((odoChain s).oinit (b :: bs)) =
      ⟨⟨embC s (odoChain s).start, [], (odoChain s).toTM.inp b,
        bs.map (odoChain s).toTM.inp⟩, []⟩ := rfl

theorem big_prints_cons (s : SpaceDecider) (hd : 3 ≤ s.d) (b1 b2 : Bool) (bs : List Bool) :
    ∃ (l r : List Γ₅) (a : Γ₅),
      (bigOTM s).orun codeOracle2 (bigT s (b1 :: b2 :: bs).length)
        ((bigOTM s).oinit (b1 :: b2 :: bs)) =
        ⟨⟨Sum.inl gAsk, l, a, r⟩,
          codeQuery s (b1 :: b2 :: bs) ((b1 :: b2 :: bs).length ^ s.d + s.d)⟩ := by
  have hnlen : (b1 :: b2 :: bs).length = bs.length + 2 := rfl
  -- 守卫 2 步
  have hgu2 : (bigOTM s).orun codeOracle2 2 ((bigOTM s).oinit (b1 :: b2 :: bs)) =
      ⟨⟨embC s (odoChain s).start, [], (odoChain s).toTM.inp b1,
        (odoChain s).toTM.inp b2 :: bs.map (odoChain s).toTM.inp⟩, []⟩ := by
    show (bigOTM s).ostep codeOracle2
      ((bigOTM s).ostep codeOracle2 ((bigOTM s).oinit (b1 :: b2 :: bs))) = _
    rw [big_oinit_cons s b1 (b2 :: bs)]
    simp only [List.map_cons]
    rw [big_ostep_g0_nb s codeOracle2 ((odoChain s).toTM.inp b1) (odoChain_inp_val_ne s b1)
      ((odoChain s).toTM.inp b2 :: bs.map (odoChain s).toTM.inp) []]
    simp only [List.headD_cons, List.tail_cons]
    rw [big_ostep_g1_nb s codeOracle2 _ ((odoChain s).toTM.inp b2) (odoChain_inp_val_ne s b2) _
      [] (by simp)]
    simp
  -- `odo` 链跑固定步数（见 `odoTotalSteps`）
  obtain ⟨l', a', r', hodo⟩ := printer_exact_run s hd (x := b1 :: b2 :: bs) (by simp)
  have hpre : ∀ i < odoTotalSteps s.d (b1 :: b2 :: bs).length + 1 + (codeTail s).length,
      ¬ (odoChain s).halted
        ((odoChain s).orun codeOracle2 i ((odoChain s).oinit (b1 :: b2 :: bs))).cfg ∧
      ((odoChain s).orun codeOracle2 i ((odoChain s).oinit (b1 :: b2 :: bs))).cfg.state
        ≠ (odoChain s).ask :=
    orun_ask_no_early (odoChain s) codeOracle2 (odoChain_yes s) (odoChain_no s)
      (fun h' => odoChain_ask_ne_accept s h'.symm)
      (fun h' => odoChain_ask_ne_reject s h'.symm) (by rw [hodo])
  have hrun := run_embC s codeOracle2
    (odoTotalSteps s.d (b1 :: b2 :: bs).length + 1 + (codeTail s).length)
    ((odoChain s).oinit (b1 :: b2 :: bs)) hpre
  refine ⟨l', r', a', ?_⟩
  rw [hnlen, bigT_succ_succ]
  rw [show odoTotalSteps s.d (bs.length + 2) + (codeTail s).length + 4
      = (2 + (odoTotalSteps s.d (b1 :: b2 :: bs).length + 1 + (codeTail s).length)) + 1 from by
    rw [hnlen]; ring]
  rw [OTM.orun_add, OTM.orun_add, hgu2,
    show (⟨⟨embC s (odoChain s).start, [], (odoChain s).toTM.inp b1,
        (odoChain s).toTM.inp b2 :: bs.map (odoChain s).toTM.inp⟩, []⟩
      : OCfg (QB s) Γ₅) = embCoc s ((odoChain s).oinit (b1 :: b2 :: bs)) from
      (embCoc_odoChain_oinit s b1 (b2 :: bs)).symm,
    hrun, hodo]
  show (bigOTM s).ostep codeOracle2 (embCoc s ⟨⟨(odoChain s).ask, l', a', r'⟩,
      codeQuery s (b1 :: b2 :: bs) ((b1 :: b2 :: bs).length ^ s.d + s.d)⟩) = _
  rw [big_ostep_redirectC s codeOracle2 _ rfl]
  rfl

/-! ## §10 收口：`PrintsExactQueryAt` 与 `ExactGapBigD` -/

theorem printsExactQueryAt_big (s : SpaceDecider) (hd : 3 ≤ s.d) :
    PrintsExactQueryAt s (fun n => n ^ s.d + s.d) := by
  let e : QB s ≃ Fin (Fintype.card (QB s)) := Fintype.equivFin (QB s)
  have haa : ((bigOTM s).reindex e).ask ≠ ((bigOTM s).reindex e).accept :=
    fun h => big_ask_ne_accept s (e.injective h)
  have har : ((bigOTM s).reindex e).ask ≠ ((bigOTM s).reindex e).reject :=
    fun h => big_ask_ne_reject s (e.injective h)
  have hyes : ((bigOTM s).reindex e).yes = ((bigOTM s).reindex e).accept := rfl
  have hno : ((bigOTM s).reindex e).no = ((bigOTM s).reindex e).reject := rfl
  have hacc : ((bigOTM s).reindex e).accept ≠ ((bigOTM s).reindex e).reject :=
    fun h => big_accept_ne_reject s (e.injective h)
  refine ⟨Fintype.card (QB s), 5, (bigOTM s).reindex e, bigT s, bigT_poly s,
    haa, har, hyes, hno, hacc, fun x => ?_⟩
  cases x with
  | nil =>
    rw [OTMProof.reindex_oinit, OTMProof.reindex_orun,
      show bigT s ([] : List Bool).length = bigT s 0 from rfl,
      big_prints_nil s hd codeOracle2]
    exact ⟨rfl, rfl⟩
  | cons b bs =>
    cases bs with
    | nil =>
      rw [OTMProof.reindex_oinit, OTMProof.reindex_orun,
        show bigT s ([b] : List Bool).length = bigT s 1 from rfl,
        big_prints_one s hd b codeOracle2]
      exact ⟨rfl, rfl⟩
    | cons b2 bs' =>
      obtain ⟨l, r, a, hrun⟩ := big_prints_cons s hd b b2 bs'
      rw [OTMProof.reindex_oinit, OTMProof.reindex_orun, hrun]
      exact ⟨rfl, rfl⟩

/-- **主线：`ExactGapBigD` 不再依赖 `|x| ≥ 2`**。 -/
theorem ExactGapBigD_uncond : ExactGapBigD :=
  fun s hd => printsExactQueryAt_big s hd

/-- 同一条的无条件形式（直接给 `PrintsExactQuery`）。 -/
theorem PrintsExactQuery_of_big (s : SpaceDecider) (hd : 3 ≤ s.d) : PrintsExactQuery s :=
  printsExactQueryAt_big s hd

/-- **接线**：义务 B 已无条件成立 ⇒ 只剩义务 A（`s.d ∈ {0,2}`）一条。 -/
theorem pspace_subset_OracleP_of_smallD (hA : ExactGapSmallD) :
    PSPACE ⊆ OracleP codeOracle2 :=
  pspace_subset_OracleP_unconditional hA ExactGapBigD_uncond

end PvsNP

#print axioms PvsNP.orun_ask_no_early
#print axioms PvsNP.stay_run_retape
#print axioms PvsNP.run_embS
#print axioms PvsNP.run_embC
#print axioms PvsNP.bigT_poly
#print axioms PvsNP.big_prints_nil
#print axioms PvsNP.big_prints_one
#print axioms PvsNP.big_prints_cons
#print axioms PvsNP.printsExactQueryAt_big
#print axioms PvsNP.ExactGapBigD_uncond
#print axioms PvsNP.PrintsExactQuery_of_big
#print axioms PvsNP.pspace_subset_OracleP_of_smallD
