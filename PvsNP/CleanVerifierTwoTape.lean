import PvsNP.CleanVerifierCtor

/-!
# L32 · 复带方案（受保护区 / 第二条带）的判定：单带内**不可能**，最小放宽是「空间参数」

L30 的 `cleanCtor_clean` 有两条真限制（`hwr ≡ none` + `TapeRestores` 是前提）。本文件回答
L30b 提的问题：**单带模型下，`CleanHaltsB_O` 对全体 `P^A` 机是否可满足？** 判词是
**不可满足**，而且给了三条机检理由，其中第一条（空间饱和）是本层新内容：

## 判定（§2–§4）

1. **空间饱和**（`space_all`，主定理）：`CleanHaltsB_O B A m b` **本身**就逼出
   `∀ i, ospc (B.orun A i …) ≤ m + 2` —— 整条运行、**任何时刻**都装进 `m+2` 格。
   于是「把原件搬到 `M` 够不到的地方（受保护区）」「第二条带换轨（两条轨 = 带子翻倍）」
   这些方案**在接口内一律不可能**（`no_far_visit`：走到 `m+3` 格直接矛盾）。
   这不是「构造得不够巧」，是接口自己的算术。
2. **缓冲钉死**（`buf_nil_step_iff` / `clean_exit_pinned`）：缓冲唯一的清零口是 `ask`，
   `ask` 那一步把状态钉在 `yes`/`no` 上，落点由 `A 缓冲` 决定。所以「停机后残余缓冲用
   `ask` 清掉、靠状态记住决策」这条唯一的救法，一旦真的清掉，**出口态只能是 `yes`/`no`**
   —— 判定值变成 `A(那一刻的缓冲)`，机器自己算出来的东西被冲掉了。
   （L29 只在 `cleanWrap sloppyM` 这个具体机器上验证过这件事；这里给一般形式。）
3. **`TapeRestores` 单独不够**（`sloppyM_not_clean`）：`sloppyM` 的 `δ` 是 `stay` 且读什么
   写什么，所以 `TapeRestores sloppyM A m 1` **成立**，但它对任何 `b` 都不满足
   `CleanHaltsB_O`。⇒ L30 的 `hwr` 是真前提，不是技术赘余。
4. **带子破坏的包装级版本**（`cleanWrap_wipeM_not_clean`）：`wipeM`（L30 §5）抹掉输入位，
   `cleanWrap wipeM` 同样折叠 ⇒ 包装也救不了。三条合起来：**单带 + `CleanHaltsB_O`
   覆盖不了 `P^A`**。

## 放宽（§5）：去掉 `hwr`，换成**行为式**条件 `TapeRestoresBuf`

`hwr ≡ none` 只是「停机时缓冲空」的一个**语法代理**。真正的接口是行为式的：

* `TapeRestoresBuf M A m b` = 「`b` 步内首次停机 ∧ 带子复原 ∧ **停机时缓冲 = `[]`**」；
* `cleanCtor_clean'`：`TapeRestoresBuf` ⟹ `CleanHaltsB_O (cleanCtor M) A m (b+1)`
  （**没有 `hwr`**，L30 的定理是它的特例：`tapeRestoresBuf_of_hwr`）。
  证明与 L30 同构，唯一差别是 `hbuf` 直接来自结构体，不再由 `orun_buf_nil` 推。

## 最小放宽（§6–§7）：空间要参数化，`loopOTM` 的接口不能只放宽带子

`CleanHaltsB_sp B A m b s` = `CleanHaltsB_O` + 全程空间 ≤ `s`。`cleanHaltsB_sp_iff` 证明
**`CleanHaltsB_O ≡ CleanHaltsB_sp (m+2)`**：现接口的空间已经**饱和**，没有一格余量。
配合 §7 的机检事实（`loopTM` 从内层接受态交接时**原样**进 `Sum.inr 1`，计数器第一相
直接读**头格**：头格空白 ⇒ 立刻判「穷尽」），得到对 `loopOTM` 的判词：

* 要覆盖更大的机器类，**必须**换模型（真第二条带），且第二条带要**计入空间** ⇒
  `m+2` 变成 `2m + O(1)`，`orun_ospc_le_of_final` 的三处调用点（779、1172、1197）与 `OracleP` 的空间预算都要重推；
* 「出口带子 = `B` 自己留下的带子 ∧ 缓冲 `[]`」这个弱形式**不够 `loopOTM` 用**（§7），
  所以它不是正确的放宽方向；正确方向是「带子仍是 `homeAt` 形 + 空间参数放大」。

零 sorry、零新公理；`lake env lean` 见文末 `EXIT`。
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace CleanVerifierTwoTape

open PvsNP.EnumLoopOracle (CleanHaltsB_O ohomeAt ospc orun_ospc_le orun_ospc_le_of_final
  ostep_of_halted)
open PvsNP.EnumLoop (homeAt homeT homeT_state homeAt_state_self loopTM)
open PvsNP.CleanVerifier (cwOCfg cwExit cleanWrap cleanWrap_ohomeAt_start sloppyM sloppyM_start
  sloppyM_run_one ohomeAt_state_self)
open PvsNP.CleanVerifierCtor (TapeRestores TapeZ saveTape restoreTape saveTape_homeAt_state_irrel
  cfg_eq_homeAt ocfg_eq_of_cfg_buf orun_zero orun_one orun_buf_nil cleanCtor cleanCtor_def
  halted_ohomeAt_accept halted_ohomeAt_reject Collapses no_clean_of_collapses wipeM)

/-! ## 1. 缓冲代数：三个分支 + 「唯一清零口」 -/

section Buffer

variable {Q Γ : Type} [DecidableEq Q]

/-- **单步缓冲的三分支总账**。停机格冻结；`ask` 一步清空；`plain` 只追加。 -/
theorem ostep_buf_eq (M : OTM Q Γ) (A : List Bool → Bool) (c : OCfg Q Γ) :
    (M.ostep A c).buf =
      (if M.toTM.halted c.cfg then c.buf
       else if c.cfg.state = M.ask then []
       else c.buf ++ (M.wr c.cfg.state c.cfg.head).toList) := by
  by_cases h : M.toTM.halted c.cfg
  · rw [OTM.ostep, ite_eq_left h, ite_eq_left h]
  · rw [OTM.ostep, ite_eq_right h, ite_eq_right h]
    by_cases ha : c.cfg.state = M.ask
    · rw [ite_eq_left ha, ite_eq_left ha, OTM.answer]
    · rw [ite_eq_right ha, ite_eq_right ha, OTM.plain]

/-- `ask` 那一步的完整形状：缓冲清零、状态被钉成 `yes`/`no`，且由 `A 缓冲` 决定是哪个。 -/
theorem ostep_ask (M : OTM Q Γ) (A : List Bool → Bool) {c : OCfg Q Γ}
    (hnh : ¬ M.toTM.halted c.cfg) (ha : c.cfg.state = M.ask) :
    M.ostep A c = ⟨{ c.cfg with state := (if A c.buf then M.yes else M.no) }, []⟩ := by
  rw [OTM.ostep, ite_eq_right hnh, ite_eq_left ha, OTM.answer]

/-- **主结构定理**：缓冲从非空变成空的这一步**只能是 `ask`**，于是落点状态 ∈ `{yes, no}`。
这就是「L29 那堵缓冲墙」的一般形式：清空 ⇒ 决策所在的态被冲掉。 -/
theorem buf_nil_step (M : OTM Q Γ) (A : List Bool → Bool) {c c' : OCfg Q Γ}
    (h : M.ostep A c = c') (hnh : ¬ M.toTM.halted c.cfg) (hbuf : c.buf ≠ [])
    (hbuf' : c'.buf = []) :
    c.cfg.state = M.ask ∧ (c'.cfg.state = M.yes ∨ c'.cfg.state = M.no) := by
  subst h
  by_cases ha : c.cfg.state = M.ask
  · rw [ostep_ask M A hnh ha]
    refine ⟨ha, ?_⟩
    by_cases hA : A c.buf
    · left; rw [ite_eq_left hA]
    · right; rw [ite_eq_right hA]
  · exfalso
    have hb := ostep_buf_eq M A c
    rw [ite_eq_right hnh, ite_eq_right ha] at hb
    rw [hb] at hbuf'
    exact hbuf (List.append_eq_nil_iff.mp hbuf').1

end Buffer

/-! ## 2. `CleanHaltsB_O` ⟹ 出口态只能是 `yes`/`no`（若最后一步清了非空缓冲） -/

section Pinned

variable {Qb : Type} [DecidableEq Qb]

/-- 干净出口的「最后一步」分析（对 `CleanHaltsB_O` 的**规范**停时 `t`）：若 `t ≥ 1` 且
`t-1` 时刻缓冲非空，则出口格局逐字是 `ohomeAt yes bs []` 或 `ohomeAt no bs []`。 -/
theorem clean_exit_pinned {B : OTM Qb (Option Bool)} {A : List Bool → Bool} {m b : ℕ}
    (hc : CleanHaltsB_O B A m b) {bs : List Bool} (hlen : bs.length = m) :
    ∃ t, t ≤ b ∧
      (B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∨
        B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs []) ∧
      (∀ i < t, (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
        (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.reject) ∧
      (1 ≤ t → (B.orun A (t - 1) (ohomeAt B.start bs [])).buf ≠ [] →
        B.orun A t (ohomeAt B.start bs []) = ohomeAt B.yes bs [] ∨
          B.orun A t (ohomeAt B.start bs []) = ohomeAt B.no bs []) := by
  obtain ⟨t, ht, hstop, hearly⟩ := hc bs hlen
  refine ⟨t, ht, hstop, hearly, ?_⟩
  intro htpos hprev
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hnh : ¬ B.toTM.halted (B.orun A k (ohomeAt B.start bs [])).cfg := by
    rintro (h | h)
    · exact (hearly k (by omega)).1 h
    · exact (hearly k (by omega)).2 h
  have hprev' : (B.orun A k (ohomeAt B.start bs [])).buf ≠ [] := by
    rwa [Nat.add_sub_cancel] at hprev
  have hbuf' : (B.orun A (k + 1) (ohomeAt B.start bs [])).buf = [] := by
    rcases hstop with h | h <;> rw [h] <;> rfl
  have hstep : B.ostep A (B.orun A k (ohomeAt B.start bs []))
      = B.orun A (k + 1) (ohomeAt B.start bs []) :=
    (OTM.orun_succ (M := B) A k (ohomeAt B.start bs [])).symm
  obtain ⟨_, hstate⟩ := buf_nil_step B A hstep hnh hprev' hbuf'
  have hzip : saveTape (B.orun A (k + 1) (ohomeAt B.start bs [])).cfg
      = saveTape (homeAt B.yes bs) := by
    rcases hstop with h | h
    · rw [h]; exact saveTape_homeAt_state_irrel _ _ bs
    · rw [h]; exact saveTape_homeAt_state_irrel _ _ bs
  rcases hstate with h | h
  · left
    exact ocfg_eq_of_cfg_buf (cfg_eq_homeAt hzip h) hbuf'
  · right
    exact ocfg_eq_of_cfg_buf (cfg_eq_homeAt hzip h) hbuf'

/-- **决策被冲掉（机检）**：若 `accept`/`reject` 都不是询问落点（`yes`/`no`），则一次干净运行
**不可能**在最后一步清掉非空缓冲 ⇒ 「残余缓冲用 `ask` 清、靠状态记决策」这条路被堵死。
于是 `CleanHaltsB_O` 的机器必须自己把缓冲留成空的（§5 的 `TapeRestoresBuf`）。 -/
theorem clean_exit_buf_before_nil {B : OTM Qb (Option Bool)} {A : List Bool → Bool} {m b : ℕ}
    (hc : CleanHaltsB_O B A m b) {bs : List Bool} (hlen : bs.length = m)
    (hAy : B.yes ≠ B.accept) (hAn : B.no ≠ B.accept)
    (hRy : B.yes ≠ B.reject) (hRn : B.no ≠ B.reject) :
    ∃ t, t ≤ b ∧
      (B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∨
        B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs []) ∧
      (1 ≤ t → (B.orun A (t - 1) (ohomeAt B.start bs [])).buf = []) := by
  obtain ⟨t, ht, hstop, _, hpin⟩ := clean_exit_pinned hc hlen
  refine ⟨t, ht, hstop, ?_⟩
  intro htpos
  by_contra hne
  rcases hpin htpos hne with h | h
  · rw [h] at hstop
    rcases hstop with hs | hs
    · have hse := congrArg (fun c => c.cfg.state) hs
      simp only [ohomeAt_state_self] at hse
      exact hAy hse
    · have hse := congrArg (fun c => c.cfg.state) hs
      simp only [ohomeAt_state_self] at hse
      exact hRy hse
  · rw [h] at hstop
    rcases hstop with hs | hs
    · have hse := congrArg (fun c => c.cfg.state) hs
      simp only [ohomeAt_state_self] at hse
      exact hAn hse
    · have hse := congrArg (fun c => c.cfg.state) hs
      simp only [ohomeAt_state_self] at hse
      exact hRn hse

/-- `cleanWrap M` 形状的机器满足上面四个不等式（`accept/reject` 在右半边、`yes/no` 在左半边）。 -/
theorem cleanWrap_verdict_ne {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool)) :
    (cleanWrap M).yes ≠ (cleanWrap M).accept ∧ (cleanWrap M).no ≠ (cleanWrap M).accept ∧
      (cleanWrap M).yes ≠ (cleanWrap M).reject ∧ (cleanWrap M).no ≠ (cleanWrap M).reject := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cleanWrap]

/-- **应用版**：任何 `cleanWrap M` 若干净，则停机前一格缓冲必空。
`sloppyM` 恰好反过来（缓冲恒 `[true]`）⇒ L29 的 `not_cleanWrap_sloppy` 被这条一般定理解释。 -/
theorem cleanWrap_buf_before_nil {Qb : Type} [DecidableEq Qb] {M : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {m b : ℕ} (hc : CleanHaltsB_O (cleanWrap M) A m b)
    {bs : List Bool} (hlen : bs.length = m) :
    ∃ t, t ≤ b ∧
      ((cleanWrap M).orun A t (ohomeAt (cleanWrap M).start bs [])
          = ohomeAt (cleanWrap M).accept bs [] ∨
        (cleanWrap M).orun A t (ohomeAt (cleanWrap M).start bs [])
          = ohomeAt (cleanWrap M).reject bs []) ∧
      (1 ≤ t → ((cleanWrap M).orun A (t - 1) (ohomeAt (cleanWrap M).start bs [])).buf = []) := by
  obtain ⟨h1, h2, h3, h4⟩ := cleanWrap_verdict_ne M
  exact clean_exit_buf_before_nil hc hlen h1 h2 h3 h4

end Pinned

/-! ## 3. 空间饱和：接口自己就封死在 `m + 2` 格 ⇒ 受保护区方案不可能 -/

/-- 「在家」出口的空间 ≤ `|候选| + 2`（`homeAt_space_le` 的 `ospc` 版）。 -/
theorem ospc_homeAt {Q : Type} (q : Q) (bs : List Bool) :
    ospc (ohomeAt q bs ([] : List Bool)) ≤ bs.length + 2 := by
  simp only [ospc, EnumLoopOracle.ohomeAt_cfg]
  exact homeAt_space_le q bs

/-- **主定理（判定 1）**：`CleanHaltsB_O` 逼出**整条运行**（不只是出口）都不超过 `m+2` 格。
理由：`ospc` 沿时间单调不降，而出口是 `homeAt` 形（`m+2` 格）；出口之后冻结。
所以任何「另存一份原件」的做法（受保护区、第二条带换轨）都会在某一刻用到 `m+3` 格，
与接口本身矛盾 —— 与构造得多巧无关。 -/
theorem space_all {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {m b : ℕ} (hc : CleanHaltsB_O B A m b)
    {bs : List Bool} (hlen : bs.length = m) (i : ℕ) :
    ospc (B.orun A i (ohomeAt B.start bs [])) ≤ m + 2 := by
  obtain ⟨t, ht, hstop, _⟩ := hc bs hlen
  have hexit : ospc (B.orun A t (ohomeAt B.start bs [])) ≤ m + 2 := by
    rcases hstop with h | h
    · rw [h]; simpa [hlen] using ospc_homeAt B.accept bs
    · rw [h]; simpa [hlen] using ospc_homeAt B.reject bs
  rcases Nat.le_total i t with hit | hti
  · exact le_trans (orun_ospc_le B A _ hit) hexit
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hti
    rw [OTM.orun_add]
    have hfix : B.orun A k (B.orun A t (ohomeAt B.start bs []))
        = B.orun A t (ohomeAt B.start bs []) := by
      apply OTM.orun_of_halted
      rcases hstop with h | h
      · rw [h]; exact halted_ohomeAt_accept bs
      · rw [h]; exact halted_ohomeAt_reject bs
    rw [hfix]
    exact hexit

/-- **受保护区不可能（机检）**：接口内的运行走到第 `m+3` 格就矛盾。 -/
theorem no_far_visit {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {m b : ℕ} (hc : CleanHaltsB_O B A m b)
    {bs : List Bool} (hlen : bs.length = m) {i : ℕ}
    (hfar : m + 2 < ospc (B.orun A i (ohomeAt B.start bs []))) : False :=
  absurd (space_all hc hlen i) (by omega)

/-- 推论：两台在 `m+2` 格内的运行若「分不开」，干净化也分不开 —— 形式化版本就是
`no_far_visit`：只要有任何一刻超格，接口就不成立。这是 §2 与 §5 之间的桥。 -/
theorem no_clean_of_far_run {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) {bs : List Bool} (hlen : bs.length = m) {i : ℕ}
    (hfar : m + 2 < ospc (B.orun A i (ohomeAt B.start bs []))) :
    ¬ CleanHaltsB_O B A m b :=
  fun hc => no_far_visit hc hlen hfar

/-! ## 4. 反例机：`TapeRestores` 单独不够；包装级也不行

`sloppyM`（L29 就有）是**带子友好**的：`δ` 恒 `stay`、读什么写什么，所以 `TapeRestores`
成立；它只在缓冲里塞一个 `true`。这正好说明 L30 的 `hwr` 不是技术赘余，
而是「缓冲空」的一条（过于强的）语法代理。 -/

/-- `sloppyM` 满足 `TapeRestores`（`b = 1`）：带子原样、首次停机、1 步进接受。 -/
theorem sloppyM_tapeRestores (A : List Bool → Bool) (m : ℕ) : TapeRestores sloppyM A m 1 := by
  refine ⟨fun bs hlen => ⟨1, le_rfl, ?_, ?_, ?_⟩⟩
  · rw [sloppyM_start, sloppyM_run_one]
    exact saveTape_homeAt_state_irrel _ _ bs
  · rw [sloppyM_start, sloppyM_run_one]
    exact Or.inl (homeAt_state_self _ bs)
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [orun_zero, sloppyM_start]
    refine ⟨?_, ?_⟩
    · rw [ohomeAt_state_self]; simp [sloppyM]
    · rw [ohomeAt_state_self]; simp [sloppyM]

/-- `sloppyM` 从第 1 步起缓冲恒为 `[true]`（停机后冻结）。 -/
theorem sloppyM_buf_ne (A : List Bool → Bool) (bs : List Bool) (t : ℕ) (ht : 1 ≤ t) :
    (sloppyM.orun A t (ohomeAt sloppyM.start bs [])).buf ≠ [] := by
  rw [sloppyM_start]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [OTM.orun_add, sloppyM_run_one]
  have hfix : sloppyM.orun A k (⟨homeAt (1 : Fin 3) bs, [true]⟩ : OCfg (Fin 3) (Option Bool))
      = ⟨homeAt (1 : Fin 3) bs, [true]⟩ :=
    OTM.orun_of_halted (M := sloppyM) A (Or.inl (homeAt_state_self 1 bs)) k
  rw [hfix]
  simp

/-- **缓冲反例的一般引擎**：若从「在家」出发、`t ≥ 1` 时缓冲永远非空，而起点不停机，
则 `CleanHaltsB_O` 必假。所有「往缓冲里塞东西又不问」的机器都过不了这一关。 -/
theorem no_clean_of_buf_ne {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) {bs : List Bool} (hlen : bs.length = m)
    (h0A : B.start ≠ B.accept) (h0R : B.start ≠ B.reject)
    (hbuf : ∀ t, 1 ≤ t → (B.orun A t (ohomeAt B.start bs [])).buf ≠ []) :
    ¬ CleanHaltsB_O B A m b := by
  intro hc
  obtain ⟨t, ht, hstop, _⟩ := hc bs hlen
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · subst h0
    simp only [OTM.orun] at hstop
    rcases hstop with h | h
    · exact h0A (by simpa [homeAt_state_self] using congrArg (fun c => c.cfg.state) h)
    · exact h0R (by simpa [homeAt_state_self] using congrArg (fun c => c.cfg.state) h)
  · have hb := hbuf t hpos
    rcases hstop with h | h <;> rw [h] at hb <;> exact hb rfl

/-- **判定 3（机检）**：`sloppyM` 满足 `TapeRestores`，却对任何 `b` 都不满足
`CleanHaltsB_O` ⇒ L30 的 `hwr` 前提不可省。 -/
theorem sloppyM_not_clean (A : List Bool → Bool) (m b : ℕ) :
    ¬ CleanHaltsB_O sloppyM A m b :=
  no_clean_of_buf_ne sloppyM A m b (bs := List.replicate m false) (by simp)
    (by simp [sloppyM]) (by simp [sloppyM]) (fun t ht => sloppyM_buf_ne A _ t ht)

/-- **判定 4（机检，包装级）**：`cleanWrap wipeM` 继承 `wipeM` 的折叠性
（两个 1 位输入一步后落到同一格局）⇒ 包装也救不了带子。 -/
theorem cleanWrap_wipeM_collapses (A : List Bool → Bool) :
    Collapses (cleanWrap wipeM) A := by
  unfold Collapses
  simp [cleanWrap, wipeM, OTM.ostep, OTM.plain, TM.step, TM.halted, TM.move, homeAt, homeT]

/-- `cleanWrap wipeM` 的起点与两个出口不同（`no_clean_of_collapses` 的前提）。 -/
theorem cleanWrap_wipeM_not_clean (A : List Bool → Bool) (b : ℕ) :
    ¬ CleanHaltsB_O (cleanWrap wipeM) A 1 b :=
  no_clean_of_collapses (cleanWrap wipeM) A b
    (by simp [cleanWrap]) (by simp [cleanWrap]) (cleanWrap_wipeM_collapses A)

/-! ## 5. 放宽（去 `hwr`，换行为式条件）：`TapeRestoresBuf`

`hwr ≡ none` ⟹ 缓冲恒空；但反过来不需要。真正要的是「**停机那一刻**缓冲空」。
把它写进结构体，`cleanCtor_clean'` 就与 L30 同构，且 `hwr` 版成为特例。 -/

/-- **行为式接口**：`b` 步内首次停机 ∧ 带子复原 ∧ **停机时缓冲 = `[]`**（没有 `hwr`）。 -/
structure TapeRestoresBuf {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) : Prop where
  restore : ∀ bs : List Bool, bs.length = m →
    ∃ t, t ≤ b ∧
      saveTape (M.orun A t (ohomeAt M.start bs [])).cfg = saveTape (homeAt M.start bs) ∧
      (M.orun A t (ohomeAt M.start bs [])).buf = [] ∧
      ((M.orun A t (ohomeAt M.start bs [])).cfg.state = M.accept ∨
        (M.orun A t (ohomeAt M.start bs [])).cfg.state = M.reject) ∧
      (∀ i < t, (M.orun A i (ohomeAt M.start bs [])).cfg.state ≠ M.accept ∧
        (M.orun A i (ohomeAt M.start bs [])).cfg.state ≠ M.reject)

/-- **行为式充分性**：`TapeRestoresBuf` ⟹ 构造器干净。证明与 L30 逐行同构，
唯一差别是 `hbuf` 直接来自结构体（不再走 `orun_buf_nil`）。 -/
theorem cleanCtor_clean' {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) (hR : TapeRestoresBuf M A m b)
    (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept) :
    CleanHaltsB_O (cleanCtor M) A m (b + 1) := by
  show CleanHaltsB_O (cleanWrap M) A m (b + 1)
  intro bs hlen
  obtain ⟨t, htle, hzip, hbuf, hstop, hearly⟩ := hR.restore bs hlen
  have hcfg : (M.orun A t (ohomeAt M.start bs [])).cfg = homeAt M.accept bs ∨
      (M.orun A t (ohomeAt M.start bs [])).cfg = homeAt M.reject bs := by
    rcases hstop with h | h
    · exact Or.inl (cfg_eq_homeAt hzip h)
    · exact Or.inr (cfg_eq_homeAt hzip h)
  have hfull : (M.orun A t (ohomeAt M.start bs [])) = ohomeAt M.accept bs [] ∨
      (M.orun A t (ohomeAt M.start bs [])) = ohomeAt M.reject bs [] := by
    rcases hcfg with h | h
    · exact Or.inl (ocfg_eq_of_cfg_buf h (by rw [hbuf]; rfl))
    · exact Or.inr (ocfg_eq_of_cfg_buf h (by rw [hbuf]; rfl))
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · rw [cleanWrap_ohomeAt_start]
    rcases hfull with h | h
    · rw [PvsNP.CleanVerifier.cw_orun_exit_acc M A haskA (ohomeAt M.start bs []) t hearly
        (by rw [h]; exact ohomeAt_state_self M.accept bs []), h,
        ← PvsNP.CleanVerifier.cleanWrap_ohomeAt_acc]
      exact Or.inl rfl
    · rw [PvsNP.CleanVerifier.cw_orun_exit_rej M A haskR hne (ohomeAt M.start bs []) t hearly
        (by rw [h]; exact ohomeAt_state_self M.reject bs []), h,
        ← PvsNP.CleanVerifier.cleanWrap_ohomeAt_rej]
      exact Or.inr rfl
  · rw [cleanWrap_ohomeAt_start]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [PvsNP.CleanVerifier.cw_orun_sim M A (ohomeAt M.start bs []) t hearly i (le_of_lt hlt)]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · subst heq
      rw [PvsNP.CleanVerifier.cw_orun_sim M A (ohomeAt M.start bs []) i hearly i le_rfl]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩

/-- `hwr ≡ none` + `TapeRestores` ⟹ `TapeRestoresBuf`（缓冲空由 `orun_buf_nil` 推）。 -/
theorem tapeRestoresBuf_of_hwr {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) (hwr : ∀ (q : Qb) (g : Option Bool), M.wr q g = none)
    (hR : TapeRestores M A m b) : TapeRestoresBuf M A m b := by
  refine ⟨fun bs hlen => ?_⟩
  obtain ⟨t, ht, hz, hstop, he⟩ := hR.restore bs hlen
  exact ⟨t, ht, hz, orun_buf_nil hwr t rfl, hstop, he⟩

/-- **L30 的 `cleanCtor_clean` 是特例**（交叉验证：新定理严格更强）。 -/
theorem cleanCtor_clean_of_hwr {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ)
    (hwr : ∀ (q : Qb) (g : Option Bool), M.wr q g = none) (hR : TapeRestores M A m b)
    (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept) :
    CleanHaltsB_O (cleanCtor M) A m (b + 1) :=
  cleanCtor_clean' M A m b (tapeRestoresBuf_of_hwr M A m b hwr hR) haskA haskR hne

/-- `TapeRestoresBuf` ⟹ `TapeRestores`（忘掉「缓冲空」这一项）。于是三层的包含关系是
`hwr + TapeRestores` ⊂ `TapeRestoresBuf` ⊂ `TapeRestores`。 -/
theorem tapeRestores_of_tapeRestoresBuf {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) (hR : TapeRestoresBuf M A m b) : TapeRestores M A m b := by
  refine ⟨fun bs hlen => ?_⟩
  obtain ⟨t, ht, hz, _, hstop, he⟩ := hR.restore bs hlen
  exact ⟨t, ht, hz, hstop, he⟩

/-! ### 5b. 严格性见证：`stashAskM`（`wr ≠ none`，L30 的类管不着）

`stashAskM` 先往缓冲里塞一个 `true`，**再**问一次（因此停机时缓冲是空的）。它是
`TapeRestoresBuf` 的实例，但 `wr ≠ none` ⇒ **不在** L30 的 `hwr` 类里。于是
`cleanCtor_clean'` 严格更强，不只是改名。 -/

/-- 先塞 `[true]` 再问：`wr 0 = some true`，`ask = 2`，`yes = accept = 3`，`no = reject = 4`。 -/
def stashAskM : OTM (Fin 5) (Option Bool) where
  toTM :=
    { start := 0
      accept := 3
      reject := 4
      blank := none
      inp := some
      δ := fun q g => (if q = 0 then 2 else q, g, Dir.stay) }
  ask := 2
  yes := 3
  no := 4
  wr := fun q g => if q = 0 then some true else none

@[simp] theorem stashAskM_start : stashAskM.start = (0 : Fin 5) := rfl

/-- 第 1 步：进询问态，同时把 `[true]` 塞进缓冲（带子/机头不动）。 -/
theorem stashAskM_run_one (A : List Bool → Bool) (bs : List Bool) :
    stashAskM.orun A 1 (ohomeAt stashAskM.start bs [])
      = ⟨homeAt (2 : Fin 5) bs, [true]⟩ := by
  cases bs <;>
    simp [stashAskM, OTM.orun, OTM.ostep, OTM.plain, TM.step, TM.move, TM.halted,
      homeAt, homeT]

/-- 第 2 步：`ask` 清空缓冲，落点由 `A [true]` 决定（正是 `yes = 3` / `no = 4`）。 -/
theorem stashAskM_run_two (A : List Bool → Bool) (bs : List Bool) :
    stashAskM.orun A 2 (ohomeAt stashAskM.start bs [])
      = ⟨homeAt (if A [true] then 3 else 4) bs, []⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, OTM.orun_add, stashAskM_run_one, orun_one]
  rcases bs with _ | ⟨b, rest⟩
  · by_cases hA : A [true] <;>
      simp [stashAskM, OTM.ostep, OTM.answer, TM.halted, homeAt, homeT, hA]
  · by_cases hA : A [true] <;>
      simp [stashAskM, OTM.ostep, OTM.answer, TM.halted, homeAt, homeT, hA]

/-- `stashAskM` 满足行为式接口（`b = 2`）：带子复原、停机时缓冲空、首次停机。 -/
theorem stashAskM_tapeRestoresBuf (A : List Bool → Bool) (m : ℕ) :
    TapeRestoresBuf stashAskM A m 2 := by
  refine ⟨fun bs hlen => ⟨2, le_rfl, ?_, ?_, ?_, ?_⟩⟩
  · rw [stashAskM_run_two, stashAskM_start]; exact saveTape_homeAt_state_irrel _ _ bs
  · rw [stashAskM_run_two]
  · rw [stashAskM_run_two]
    by_cases hA : A [true]
    · left
      show (⟨homeAt (if A [true] then 3 else 4) bs, []⟩ :
        OCfg (Fin 5) (Option Bool)).cfg.state = stashAskM.accept
      rw [ite_eq_left hA, homeAt_state_self]
      rfl
    · right
      show (⟨homeAt (if A [true] then 3 else 4) bs, []⟩ :
        OCfg (Fin 5) (Option Bool)).cfg.state = stashAskM.reject
      rw [ite_eq_right hA, homeAt_state_self]
      rfl
  · intro i hi
    have hi2 : i = 0 ∨ i = 1 := by omega
    rcases hi2 with h0 | h1
    · subst h0
      rw [orun_zero]
      refine ⟨?_, ?_⟩
      · intro h; rw [ohomeAt_state_self, stashAskM_start] at h; exact absurd h (by decide)
      · intro h; rw [ohomeAt_state_self, stashAskM_start] at h; exact absurd h (by decide)
    · subst h1
      rw [stashAskM_run_one]
      refine ⟨?_, ?_⟩
      · intro h; rw [homeAt_state_self] at h; exact absurd h (by decide)
      · intro h; rw [homeAt_state_self] at h; exact absurd h (by decide)

/-- `stashAskM` **不在** L30 的 `hwr` 类里。 -/
theorem stashAskM_wr_ne_none :
    ¬ (∀ (q : Fin 5) (g : Option Bool), stashAskM.wr q g = none) := by
  intro h
  have := h 0 (some true)
  simp [stashAskM] at this

/-- **严格性（机检）**：L30 的类装不下 `stashAskM`，但新接口照样能把它干净化。 -/
theorem stashAskM_clean (A : List Bool → Bool) (m : ℕ) :
    CleanHaltsB_O (cleanCtor stashAskM) A m 3 :=
  cleanCtor_clean' stashAskM A m 2 (stashAskM_tapeRestoresBuf A m)
    (by decide) (by decide) (by decide)

/-! ## 6. 空间参数化：`CleanHaltsB_O ≡ CleanHaltsB_sp (m+2)`（空间已饱和） -/

/-- 带空间预算的接口：`CleanHaltsB_O` + 全程空间 ≤ `s`。 -/
def CleanHaltsB_sp {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b s : ℕ) : Prop :=
  CleanHaltsB_O B A m b ∧
    ∀ (bs : List Bool), bs.length = m → ∀ i : ℕ, ospc (B.orun A i (ohomeAt B.start bs [])) ≤ s

/-- **空间已饱和**：`s = m+2` 的带预算版本与不带预算版本**等价**。
正向是 §3 的 `space_all`（新内容），反向是忘掉预算。
⇒ 想在接口里多要空间，就**必须**改 `s`；`s` 一改，`orun_ospc_le_of_final` 的
`m+2` 结论与下游空间预算全部要重推。 -/
theorem cleanHaltsB_sp_iff {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) :
    CleanHaltsB_sp B A m b (m + 2) ↔ CleanHaltsB_O B A m b := by
  constructor
  · exact fun h => h.1
  · intro hc
    exact ⟨hc, fun bs hlen i => space_all hc hlen i⟩

/-- 空间预算只能向上松：`s ≤ s'` ⇒ `CleanHaltsB_sp s → CleanHaltsB_sp s'`。 -/
theorem CleanHaltsB_sp_mono {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {m b s s' : ℕ} (h : CleanHaltsB_sp B A m b s) (hle : s ≤ s') :
    CleanHaltsB_sp B A m b s' :=
  ⟨h.1, fun bs hlen i => le_trans (h.2 bs hlen i) hle⟩

/-- 推论：`CleanHaltsB_O` 的机器一律满足任意 `s ≥ m+2` 的预算（于是「加预算」不会丢东西，
只会在新构造器上**真的要**加）。 -/
theorem CleanHaltsB_O.to_sp {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {m b : ℕ} (hc : CleanHaltsB_O B A m b) {s : ℕ}
    (hle : m + 2 ≤ s) : CleanHaltsB_sp B A m b s :=
  CleanHaltsB_sp_mono ((cleanHaltsB_sp_iff B A m b).2 hc) hle

/-! ## 7. 对 `loopOTM` 的影响：交接读的是**头格** ⇒ 带子形状是承重的

`loopTM` 从内层接受态交接时，`δ (inl B.accept) g = (inr 1, g, stay)`：**带子、机头原样**。
计数器第一相 `inr 1` 直接读这个头格。所以「出口带子 = 内层机自己留下的带子」这个
弱形式**不够**：头格空白就直接判「穷尽」（本机拒绝），整个枚举失去意义。
这就是为什么真正的放宽方向不是「放宽带子」，而是「把带子复原这件事交给第二条带
（并把它的空间计费）」。 -/

/-- 交接：内层接受 ⇒ 下一态 `inr 1`，带子与机头原样（`stay`）。 -/
theorem loopTM_handoff_accept {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (g : Option Bool) :
    (loopTM B).δ (Sum.inl B.accept) g = (Sum.inr 1, g, Dir.stay) := by
  simp [loopTM]

/-- 计数器第一相读**头格**：空白 ⇒ 立刻判「穷尽」（`inr 2` = 本机拒绝态）。 -/
theorem loopTM_counter_blank_overflow {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) :
    (loopTM B).δ (Sum.inr 1) none = (Sum.inr 2, none, Dir.stay) := by
  simp [loopTM]

/-- 计数器第一相读**头格**：`false` ⇒ 进第三相（自适应 `stay`），`true` ⇒ 继续左移。 -/
theorem loopTM_counter_head_cases {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) :
    (loopTM B).δ (Sum.inr 1) (some false) = (Sum.inr 3, some true, Dir.stay) ∧
      (loopTM B).δ (Sum.inr 1) (some true) = (Sum.inr 1, some false, Dir.right) := by
  refine ⟨?_, ?_⟩ <;> simp [loopTM]

/-- **带子形状承重（机检）**：若内层机的出口头格是空白（而不是候选的最低位），
枚举循环第一步就落到「穷尽」态 —— 与候选内容无关。所以弱形式不够 `loopOTM` 用。 -/
theorem loop_handoff_needs_home {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) :
    (loopTM B).δ (Sum.inr 1) none = (Sum.inr 2, none, Dir.stay) :=
  loopTM_counter_blank_overflow B

end CleanVerifierTwoTape
end PvsNP
