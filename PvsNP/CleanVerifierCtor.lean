import PvsNP.CleanVerifier

/-!
# L30 · 造机侧干净：`wr ≡ none` + 带子可复原 ⟹ `CleanHaltsB_O`

（路线说明与「为什么不是 L29 证否的改名」见 `NOTES_L30_CLEANCTOR.md`；此处 doc 只记结论链。）

## 路线：把 L29 的两堵墙搬进接口，再证接口够用

L29 证否的是**包装路线**（`cleanWrap M` 逐字仿真 `M`、停机后多走一步进出口）。它撞两堵墙：

1. **缓冲残留**：`buf` 唯一清零口是 `ask`，`ask` 的落点只有全局 `yes`/`no`，所以
   「这次落点从哪个出口来」这一 bit 无处安放；`M` 可以不停问就把 bit 写进缓冲（`sloppyM`）。
2. **带子还原**：`CleanHaltsB_O` 要求出口带子与入口**逐字相等**，`ODecidesInTime` 不管这个。

本文件不重复包装，而是把这两条变成**接口条件**，然后证明接口充分：

* 根因 1 被 `hwr : ∀ q g, M.wr q g = none`（**静态**、逐机器可核）消掉：`wr ≡ none` ⟹
  缓冲恒为 `[]`（`orun_buf_nil`）——没有东西要清，也就不需要 `ask` 落点那一 bit。
* 根因 2 被 `TapeRestores M A m b` 承接：只要求 `M` 自己的运行**把带子放回原处**（缓冲不管）。

三段式（存带 → 跑 `M` → 复带 + 清缓冲）在接口成立时**退化**为
「0 步存带（带子留给人跑）→ 跑 `M`（≤ `b` 步）→ 1 步进出新出口」，
所以构造器就是 `cleanWrap M`，而**充分性是新内容**（L29 的 `cleanWrap_clean_of_clean`
要求内层机**已**满足 `CleanHaltsB_O`；这里只要「带子复原 + 缓冲天然空」）。
§5 用一台**一步抹掉输入位**的机器证明「带子复原」这条**不可省**（机检反例）。

## 单带模型下为什么不能自动存带（NOTES 展开）

`saveTape` / `restoreTape` 在拉链层是一对互逆函数：**规格上**存带就是把这三元组搬到
别处。但单带机器要把输入搬到 `M` 够不到的地方，位移必须 > `M` 的步数上界，于是要
(a) 机器自己在带上算出这个位移（多项式算术）、(b) `O(m·q)` 步搬运。§5 的 `m = 1` 反例说明：
只要第一步抹掉了输入那一位、状态又不携带它，任何确定机器都**不可能**事后复原带子
—— 所以复带只能由造机侧保证（或另加一条带）。
-/

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace CleanVerifierCtor

open PvsNP.EnumLoopOracle (CleanHaltsB_O ohomeAt)
open PvsNP.EnumLoop (homeAt homeT homeAt_state_self)
open PvsNP.CleanVerifier (cwOCfg cwExit cw_orun_sim cw_orun_exit_acc cw_orun_exit_rej
  cw_exit_frozen cleanWrap cleanWrap_ohomeAt_start cleanWrap_ohomeAt_acc cleanWrap_ohomeAt_rej
  cleanWrap_decides ohomeAt_state_self)

/-! ## 1. 存带 / 复带：拉链层的一对互逆函数 -/

/-- 带子的「拉链三元组」：`saveTape` 的像。 -/
def TapeZ (Γ : Type) := List Γ × Γ × List Γ

/-- **存带**：把当前带子整个记下来（状态除外）。 -/
def saveTape {Q Γ : Type} (c : Cfg Q Γ) : TapeZ Γ := (c.left, c.head, c.right)

/-- **复带**：把记下来的带子装回去，状态换成 `q`。 -/
def restoreTape {Q Γ : Type} (q : Q) (s : TapeZ Γ) : Cfg Q Γ := ⟨q, s.1, s.2.1, s.2.2⟩

@[simp] theorem saveTape_mk {Q Γ : Type} (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    saveTape (⟨q, l, a, r⟩ : Cfg Q Γ) = (l, a, r) := rfl

@[simp] theorem restoreTape_mk {Q Γ : Type} (q : Q) (l : List Γ) (a : Γ) (r : List Γ) :
    restoreTape q ((l, a, r) : TapeZ Γ) = ⟨q, l, a, r⟩ := rfl

/-- `orun` 的 0 步 / 1 步（都给后续证明当改写用）。 -/
theorem orun_zero {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) : M.orun O 0 c = c := rfl

theorem orun_one {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (c : OCfg Q Γ) : M.orun O 1 c = M.ostep O c := rfl

/-- **存带后再复带 = 原带子**（只换状态）。存带段与复带段的全部规格就是这一条。 -/
theorem restoreTape_saveTape {Q Γ : Type} (q : Q) (c : Cfg Q Γ) :
    restoreTape q (saveTape c) = ⟨q, c.left, c.head, c.right⟩ := by
  obtain ⟨q', l, a, r⟩ := c
  rfl

/-- 复带回原状态 = 原格局。 -/
theorem restoreTape_saveTape_self {Q Γ : Type} (c : Cfg Q Γ) :
    restoreTape c.state (saveTape c) = c := by
  obtain ⟨q', l, a, r⟩ := c
  rfl

/-- `saveTape` 只看带子、不看状态：「复带」只依赖带子，这正是它可被搬进「受保护区」的原因。 -/
theorem saveTape_homeAt_state_irrel {Q : Type} (q q' : Q) (bs : List Bool) :
    saveTape (homeAt q bs) = saveTape (homeAt q' bs) := by
  cases bs <;> rfl

/-! ## 2. 出口的刻画：`CleanHaltsB_O` = 状态 + 空缓冲 + **带子逐字复原** -/

section Exit

variable {Q : Type}

@[simp] theorem homeAt_left (q : Q) (bs : List Bool) : (homeAt q bs).left = [none] := by
  cases bs <;> rfl

@[simp] theorem homeAt_head_nil (q : Q) : (homeAt q ([] : List Bool)).head = none := rfl

@[simp] theorem homeAt_head_cons (q : Q) (b : Bool) (rest : List Bool) :
    (homeAt q (b :: rest)).head = some b := rfl

@[simp] theorem homeAt_right_nil (q : Q) : (homeAt q ([] : List Bool)).right = [] := rfl

@[simp] theorem homeAt_right_cons (q : Q) (b : Bool) (rest : List Bool) :
    (homeAt q (b :: rest)).right = PvsNP.Count.pack rest := rfl

/-- **主刻画**：格局等于出口 `ohomeAt q bs []` ⟺ 状态是 `q`、缓冲空、带子逐字是 `homeAt · bs`
的带子。于是 `CleanHaltsB_O` 的全部内容 = 出口状态 + **空缓冲** + **带子复原**。 -/
theorem ohomeAt_iff (c : OCfg Q (Option Bool)) (q : Q) (bs : List Bool) :
    (c = ohomeAt q bs []) ↔
      (c.cfg.state = q ∧ c.buf = [] ∧ saveTape c.cfg = saveTape (homeAt q bs)) := by
  constructor
  · rintro rfl
    exact ⟨ohomeAt_state_self q bs [], rfl, rfl⟩
  · rintro ⟨hq, hb, ht⟩
    obtain ⟨⟨s, l, a, r⟩, buf⟩ := c
    have hq' : s = q := hq
    have hb' : buf = [] := hb
    have ht' : (l, a, r) = ((homeAt q bs).left, (homeAt q bs).head, (homeAt q bs).right) := ht
    cases bs with
    | nil =>
      simp only [homeAt_left, homeAt_head_nil, homeAt_right_nil] at ht'
      obtain ⟨rfl, rfl, rfl⟩ := ht'
      subst hq'
      subst hb'
      rfl
    | cons b rest =>
      simp only [homeAt_left, homeAt_head_cons, homeAt_right_cons] at ht'
      obtain ⟨rfl, rfl, rfl⟩ := ht'
      subst hq'
      subst hb'
      rfl

/-- 带子（拉链三元组）与入口相同、状态指定 ⟹ 格局逐字等于「在家」格局。 -/
theorem cfg_eq_homeAt {c : Cfg Q (Option Bool)} {bs : List Bool} {q q₀ : Q}
    (h : saveTape c = saveTape (homeAt q₀ bs)) (hq : c.state = q) : c = homeAt q bs := by
  obtain ⟨s, l, a, r⟩ := c
  have hq' : s = q := hq
  have ht' : (l, a, r) = ((homeAt q₀ bs).left, (homeAt q₀ bs).head, (homeAt q₀ bs).right) := h
  cases bs with
  | nil =>
    simp only [homeAt_left, homeAt_head_nil, homeAt_right_nil] at ht'
    obtain ⟨rfl, rfl, rfl⟩ := ht'
    subst hq'
    rfl
  | cons b rest =>
    simp only [homeAt_left, homeAt_head_cons, homeAt_right_cons] at ht'
    obtain ⟨rfl, rfl, rfl⟩ := ht'
    subst hq'
    rfl

/-- 格局由（配置，缓冲）两半唯一确定（`OCfg` 的 eta）。 -/
theorem ocfg_eq_of_cfg_buf {Q Γ : Type} {c c' : OCfg Q Γ}
    (h1 : c.cfg = c'.cfg) (h2 : c.buf = c'.buf) : c = c' := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  simp_all

end Exit

/-- **`CleanHaltsB_O` 的必要条件解包**：干净运行必须做到（且只做到）
「带子逐字复原 + 缓冲空 + 停在出口 + 之前不停机」。 -/
theorem clean_unpack {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {m b : ℕ} (h : CleanHaltsB_O B A m b) {bs : List Bool}
    (hlen : bs.length = m) :
    ∃ t, t ≤ b ∧
      saveTape (B.orun A t (ohomeAt B.start bs [])).cfg = saveTape (homeAt B.start bs) ∧
      (B.orun A t (ohomeAt B.start bs [])).buf = [] ∧
      ((B.orun A t (ohomeAt B.start bs [])).cfg.state = B.accept ∨
        (B.orun A t (ohomeAt B.start bs [])).cfg.state = B.reject) ∧
      (∀ i < t, (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
        (B.orun A i (ohomeAt B.start bs [])).cfg.state ≠ B.reject) := by
  obtain ⟨t, ht, hstop, he⟩ := h bs hlen
  refine ⟨t, ht, ?_, ?_, ?_, he⟩
  · rcases hstop with h' | h' <;> rw [h'] <;> cases bs <;> rfl
  · rcases hstop with h' | h' <;> rw [h'] <;> rfl
  · rcases hstop with h' | h' <;> rw [h']
    · exact Or.inl (ohomeAt_state_self B.accept bs [])
    · exact Or.inr (ohomeAt_state_self B.reject bs [])

/-! ## 3. `wr ≡ none` ⟹ 缓冲天然为空 -/

section Buffer

variable {Qb : Type} [DecidableEq Qb]

/-- 单步不动缓冲（从空缓冲出发）：`wr ≡ none` 时 `plain` 追加 `[]`，`answer` 直接清零。 -/
theorem ostep_buf_nil {M : OTM Qb (Option Bool)} {A : List Bool → Bool}
    (hwr : ∀ (q : Qb) (g : Option Bool), M.wr q g = none) {c : OCfg Qb (Option Bool)}
    (hb : c.buf = []) : (M.ostep A c).buf = [] := by
  obtain ⟨⟨q, l, a, r⟩, buf⟩ := c
  have hb' : buf = [] := hb
  subst hb'
  by_cases h : M.toTM.halted (⟨q, l, a, r⟩ : Cfg Qb (Option Bool))
  · rw [OTM.ostep, if_pos h]
  · by_cases ha : (⟨q, l, a, r⟩ : Cfg Qb (Option Bool)).state = M.ask
    · rw [OTM.ostep, if_neg h, if_pos ha]
      rfl
    · rw [OTM.ostep, if_neg h, if_neg ha, OTM.plain, hwr]
      simp

/-- **整段不动缓冲**：`wr ≡ none` 且入口缓冲空 ⟹ 每一步缓冲都空。 -/
theorem orun_buf_nil {M : OTM Qb (Option Bool)} {A : List Bool → Bool}
    (hwr : ∀ (q : Qb) (g : Option Bool), M.wr q g = none) (n : ℕ) {c : OCfg Qb (Option Bool)}
    (hb : c.buf = []) : (M.orun A n c).buf = [] := by
  induction n generalizing c with
  | zero => exact hb
  | succ n ih =>
    rw [OTM.orun_succ]
    exact ostep_buf_nil hwr (ih hb)

end Buffer

/-! ## 4. 放松接口 + 三段式构造器 + 第 3/4 条 -/

/-- **放松后的接口**（严格弱于 `CleanHaltsB_O`：不管缓冲）：`M` 从每个长度 `m` 的候选的
「在家」出发，`b` 步内**首次**停在接受/拒绝，且带子**逐字回原位**。 -/
structure TapeRestores {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ) : Prop where
  restore : ∀ bs : List Bool, bs.length = m →
    ∃ t, t ≤ b ∧
      saveTape (M.orun A t (ohomeAt M.start bs [])).cfg = saveTape (homeAt M.start bs) ∧
      ((M.orun A t (ohomeAt M.start bs [])).cfg.state = M.accept ∨
        (M.orun A t (ohomeAt M.start bs [])).cfg.state = M.reject) ∧
      (∀ i < t, (M.orun A i (ohomeAt M.start bs [])).cfg.state ≠ M.accept ∧
        (M.orun A i (ohomeAt M.start bs [])).cfg.state ≠ M.reject)

/-- **三段式构造器**：存带段（0 步：带子留给人跑，`saveTape` 只给出规格）→ 跑 `M` →
复带 + 清缓冲段（由 `M` 复原带子、由 `wr ≡ none` 保证缓冲空，再 1 步进新出口）。
所以机器本体是 `cleanWrap M`，语义差只在那 1 步出口。 -/
def cleanCtor {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool)) :
    OTM (Qb ⊕ Fin 2) (Option Bool) :=
  cleanWrap M

@[simp] theorem cleanCtor_def {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool)) :
    cleanCtor M = cleanWrap M := rfl

/-- **第 3 条（语言不变）**：`M` 在 `p|x|` 步决定 `L` ⟹ 构造器在 `p|x| + 1` 步决定 `L`。
步数只多 **1**（出口那一步），与码长无关。 -/
theorem cleanCtor_decides {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (L : Language) (p : ℕ → ℕ)
    (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept)
    (h : ODecidesInTime M A L p) :
    ∀ x : List Bool,
      ((cleanCtor M).orun A (p x.length + 1) ((cleanCtor M).oinit x)).cfg.state
        = (cleanCtor M).accept ↔ x ∈ L :=
  cleanWrap_decides M A L p haskA haskR hne h

/-- **第 4 条（全部价值所在）**：`wr ≡ none` + 带子可复原 ⟹ 构造器干净。
分数：步数 `b + 1`；`b` 是 `M` 自己的复原步数上界（`p m` 加 0），`+1` 是出口那一步，
**与码长无关**。 -/
theorem cleanCtor_clean {Qb : Type} [DecidableEq Qb] (M : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m b : ℕ)
    (hwr : ∀ (q : Qb) (g : Option Bool), M.wr q g = none) (hR : TapeRestores M A m b)
    (haskA : M.ask ≠ M.accept) (haskR : M.ask ≠ M.reject) (hne : M.reject ≠ M.accept) :
    CleanHaltsB_O (cleanCtor M) A m (b + 1) := by
  show CleanHaltsB_O (cleanWrap M) A m (b + 1)
  intro bs hlen
  obtain ⟨t, htle, hzip, hstop, hearly⟩ := hR.restore bs hlen
  have hbuf : (M.orun A t (ohomeAt M.start bs [])).buf = [] :=
    orun_buf_nil hwr t (rfl : (ohomeAt M.start bs [] : OCfg Qb (Option Bool)).buf = [])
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
    · rw [cw_orun_exit_acc M A haskA (ohomeAt M.start bs []) t hearly
        (by rw [h]; exact ohomeAt_state_self M.accept bs []), h, ← cleanWrap_ohomeAt_acc]
      exact Or.inl rfl
    · rw [cw_orun_exit_rej M A haskR hne (ohomeAt M.start bs []) t hearly
        (by rw [h]; exact ohomeAt_state_self M.reject bs []), h, ← cleanWrap_ohomeAt_rej]
      exact Or.inr rfl
  · rw [cleanWrap_ohomeAt_start]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [cw_orun_sim M A (ohomeAt M.start bs []) t hearly i (le_of_lt hlt)]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
    · subst heq
      rw [cw_orun_sim M A (ohomeAt M.start bs []) i hearly i le_rfl]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩

/-! ## 5. 「带子复原」不可省：一步抹掉输入位 ⟹ 任何确定机器都复原不了（m = 1 反例） -/

section NoGo

variable {Q' : Type} [DecidableEq Q']

/-- 「第一步把输入位抹掉、且状态不依赖那一位」：两个 1 位输入的在家格局一步之后落到**同一个**格局。 -/
def Collapses (B : OTM Q' (Option Bool)) (A : List Bool → Bool) : Prop :=
  B.ostep A (ohomeAt B.start [false] []) = B.ostep A (ohomeAt B.start [true] [])

/-- 折叠 ⟹ 从第 1 步起两条运行完全一样（确定性：后一步只是对同一格局作用 `ostep`）。 -/
theorem orun_eq_of_collapses {B : OTM Q' (Option Bool)} {A : List Bool → Bool}
    (h : Collapses B A) :
    ∀ n, 1 ≤ n →
      B.orun A n (ohomeAt B.start [false] []) = B.orun A n (ohomeAt B.start [true] []) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- 形状先钉住：`orun (n+1)` 只在**左边**展开，中间等式单独 `have`，别让 `simp`/`rw` 自己找
  induction k with
  | zero =>
    calc B.orun A (0 + 1) (ohomeAt B.start [false] [])
        = B.ostep A (B.orun A 0 (ohomeAt B.start [false] [])) := OTM.orun_succ B A 0 _
      _ = B.ostep A (ohomeAt B.start [false] []) := by rw [orun_zero]
      _ = B.ostep A (ohomeAt B.start [true] []) := h
      _ = B.ostep A (B.orun A 0 (ohomeAt B.start [true] [])) := by rw [orun_zero]
      _ = B.orun A (0 + 1) (ohomeAt B.start [true] []) := (OTM.orun_succ B A 0 _).symm
  | succ k ih =>
    have hk : B.orun A (k + 1) (ohomeAt B.start [false] [])
        = B.orun A (k + 1) (ohomeAt B.start [true] []) := ih (by omega)
    calc B.orun A (k + 1 + 1) (ohomeAt B.start [false] [])
        = B.ostep A (B.orun A (k + 1) (ohomeAt B.start [false] [])) := OTM.orun_succ B A (k + 1) _
      _ = B.ostep A (B.orun A (k + 1) (ohomeAt B.start [true] [])) := by rw [hk]
      _ = B.orun A (k + 1 + 1) (ohomeAt B.start [true] []) := (OTM.orun_succ B A (k + 1) _).symm

/-- 停机后不动，可以朝后延（延到统一的 `T` 上比较）。 -/
theorem orun_extend_halted {B : OTM Q' (Option Bool)} {A : List Bool → Bool}
    {c e : OCfg Q' (Option Bool)} {s : ℕ} (hse : B.orun A s c = e)
    (hh : B.toTM.halted e.cfg) {T : ℕ} (hTs : s ≤ T) : B.orun A T c = e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTs
  rw [OTM.orun_add, hse, OTM.orun_of_halted B A hh]

/-- 「在家」出口是停机格局。 -/
theorem halted_ohomeAt_accept {B : OTM Q' (Option Bool)} (bs : List Bool) :
    B.toTM.halted (ohomeAt B.accept bs []).cfg :=
  Or.inl (ohomeAt_state_self B.accept bs [])

theorem halted_ohomeAt_reject {B : OTM Q' (Option Bool)} (bs : List Bool) :
    B.toTM.halted (ohomeAt B.reject bs []).cfg :=
  Or.inr (ohomeAt_state_self B.reject bs [])

/-- **「带子复原」不可省（机检版）**：若机器的第一步把输入那一位抹掉、且落到与那位无关的
状态（`Collapses`），则**任何** `b` 都不满足 `CleanHaltsB_O B A 1 b`。
所以 `ODecidesInTime` + 「忠实仿真」推不出干净：复带必须由造机侧（`TapeRestores`）
或另加一条带保证。 -/
theorem no_clean_of_collapses (B : OTM Q' (Option Bool)) (A : List Bool → Bool) (b : ℕ)
    (hneA : B.start ≠ B.accept) (hneR : B.start ≠ B.reject) (h : Collapses B A) :
    ¬ CleanHaltsB_O B A 1 b := by
  intro hc
  obtain ⟨t, ht, hstop, _⟩ := hc [false] (by simp)
  obtain ⟨t₁, ht₁, hstop₁, _⟩ := hc [true] (by simp)
  -- 两个停时都 ≥ 1（`t = 0` 会要求 `start = accept/reject`）
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · exfalso
      subst h0
      simp only [OTM.orun] at hstop
      rcases hstop with hh | hh
      · exact hneA (by simpa using congrArg (fun c => c.cfg.state) hh)
      · exact hneR (by simpa using congrArg (fun c => c.cfg.state) hh)
    · exact hpos
  have ht1 : 1 ≤ t₁ := by
    rcases Nat.eq_zero_or_pos t₁ with h0 | hpos
    · exfalso
      subst h0
      simp only [OTM.orun] at hstop₁
      rcases hstop₁ with hh | hh
      · exact hneA (by simpa using congrArg (fun c => c.cfg.state) hh)
      · exact hneR (by simpa using congrArg (fun c => c.cfg.state) hh)
    · exact hpos
  -- 统一到 `T = max t t₁` 上比较
  have hT : B.orun A (max t t₁) (ohomeAt B.start [false] [])
      = B.orun A (max t t₁) (ohomeAt B.start [true] []) :=
    orun_eq_of_collapses h (max t t₁) (le_trans ht0 (le_max_left t t₁))
  have e₁ : B.orun A (max t t₁) (ohomeAt B.start [false] []) = ohomeAt B.accept [false] [] ∨
      B.orun A (max t t₁) (ohomeAt B.start [false] []) = ohomeAt B.reject [false] [] := by
    rcases hstop with hh | hh
    · left
      exact orun_extend_halted hh (halted_ohomeAt_accept [false]) (le_max_left t t₁)
    · right
      exact orun_extend_halted hh (halted_ohomeAt_reject [false]) (le_max_left t t₁)
  have e₂ : B.orun A (max t t₁) (ohomeAt B.start [true] []) = ohomeAt B.accept [true] [] ∨
      B.orun A (max t t₁) (ohomeAt B.start [true] []) = ohomeAt B.reject [true] [] := by
    rcases hstop₁ with hh | hh
    · left
      exact orun_extend_halted hh (halted_ohomeAt_accept [true]) (le_max_right t t₁)
    · right
      exact orun_extend_halted hh (halted_ohomeAt_reject [true]) (le_max_right t t₁)
  -- 两边终点必须相同，于是「某 2 元组的首位为 `false` 与 `true`」矛盾
  have hcontra : (some false : Option Bool) = some true := by
    rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
    · have := congrArg (fun c => c.cfg.head) (by rw [← e₁, hT, e₂] :
        (ohomeAt B.accept [false] [] : OCfg Q' (Option Bool)) = ohomeAt B.accept [true] [])
      simpa [ohomeAt, homeAt, homeT, PvsNP.Count.pack] using this
    · have := congrArg (fun c => c.cfg.head) (by rw [← e₁, hT, e₂] :
        (ohomeAt B.accept [false] [] : OCfg Q' (Option Bool)) = ohomeAt B.reject [true] [])
      simpa [ohomeAt, homeAt, homeT, PvsNP.Count.pack] using this
    · have := congrArg (fun c => c.cfg.head) (by rw [← e₁, hT, e₂] :
        (ohomeAt B.reject [false] [] : OCfg Q' (Option Bool)) = ohomeAt B.accept [true] [])
      simpa [ohomeAt, homeAt, homeT, PvsNP.Count.pack] using this
    · have := congrArg (fun c => c.cfg.head) (by rw [← e₁, hT, e₂] :
        (ohomeAt B.reject [false] [] : OCfg Q' (Option Bool)) = ohomeAt B.reject [true] [])
      simpa [ohomeAt, homeAt, homeT, PvsNP.Count.pack] using this
  exact absurd hcontra (by simp)

/-- 反例机：一步进接受，**并在这步把输入那一格抹成空白**（`δ 0 g = (1, none, stay)`）。 -/
def wipeM : OTM (Fin 3) (Option Bool) where
  toTM :=
    { start := 0
      accept := 1
      reject := 2
      blank := none
      inp := some
      δ := fun q g => (if q = 0 then 1 else q, if q = 0 then none else g, Dir.stay) }
  ask := 2
  yes := 1
  no := 2
  wr := fun _ _ => none

/-- 反例机满足「折叠」：两个 1 位输入一步之后都落到 `⟨⟨1, [none], none, []⟩, []⟩`。 -/
theorem wipeM_collapses (A : List Bool → Bool) : Collapses wipeM A := by
  unfold Collapses
  rfl

/-- 反例机确实是「决定语言」的（1 步，全集）。 -/
theorem wipeM_accept : wipeM.accept = (1 : Fin 3) := rfl

theorem wipeM_decides (A : List Bool → Bool) :
    ODecidesInTime wipeM A Set.univ (fun _ => 1) := by
  intro x
  -- 具体机器：1 步 `δ 0 g = (1, none, stay)`，状态逐字是 `1`（`rfl` 够，别丢给 simp）
  have hst : (wipeM.orun A 1 (wipeM.oinit x)).cfg.state = (1 : Fin 3) := by
    cases x with
    | nil => rfl
    | cons b bs => rfl
  refine ⟨Or.inl hst, ?_⟩
  rw [hst]
  simp [wipeM_accept]

/-- **主反例**：`wipeM` 1 步决定全集，但它的任何「后面接什么都行」的干净化都不可能（任意 `b`）。 -/
theorem wipeM_not_clean (A : List Bool → Bool) (b : ℕ) :
    ¬ CleanHaltsB_O wipeM A 1 b :=
  no_clean_of_collapses wipeM A b (by decide) (by decide) (wipeM_collapses A)

end NoGo

/-! ## 6. 非空性：接口确实可满足（`nopM` 一步接受、带子不动） -/

/-- 见证机：一步进接受，`δ 0 g = (1, g, stay)`（**读什么写什么**，带子天然复原）。 -/
def nopM : OTM (Fin 4) (Option Bool) where
  toTM :=
    { start := 0
      accept := 1
      reject := 2
      blank := none
      inp := some
      δ := fun q g => (if q = 0 then 1 else q, g, Dir.stay) }
  ask := 3
  yes := 1
  no := 2
  wr := fun _ _ => none

/-- 见证机满足 `TapeRestores`（`b = 1`）。 -/
theorem nopM_accept : nopM.accept = (1 : Fin 4) := rfl

theorem nopM_step (A : List Bool → Bool) (bs : List Bool) :
    nopM.ostep A (ohomeAt nopM.start bs []) =
      (⟨homeAt nopM.accept bs, []⟩ : OCfg (Fin 4) (Option Bool)) := by
  cases bs <;> rfl

theorem nopM_tapeRestores (A : List Bool → Bool) (m : ℕ) : TapeRestores nopM A m 1 := by
  refine ⟨fun bs hlen => ⟨1, le_rfl, ?_, ?_, ?_⟩⟩
  · rw [orun_one, nopM_step]
    cases bs <;> rfl
  · rw [orun_one, nopM_step]
    exact Or.inl (homeAt_state_self nopM.accept bs)
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [orun_zero]
    refine ⟨?_, ?_⟩
    · simp [homeAt_state_self, nopM]
    · simp [homeAt_state_self, nopM]

/-- **接口非空 + 第 4 条落地**：`CleanHaltsB_O (cleanCtor nopM) A m 2`。 -/
theorem nopM_cleanCtor (A : List Bool → Bool) (m : ℕ) :
    CleanHaltsB_O (cleanCtor nopM) A m 2 :=
  cleanCtor_clean nopM A m 1 (fun _ _ => rfl) (nopM_tapeRestores A m)
    (by decide) (by decide) (by decide)

end CleanVerifierCtor
end PvsNP
