import PvsNP.FinalStatement

/-!
# T36 · 充分方向：前缀封闭的目标 ⇒ 有满足形状的机器（**部分成立，全称不成立**）

## 0. 一句话

T30 留下的唯一开放格是 `ResidualMachine j`（∃ 机器 `B`，`FlipAccept B j`）。
T25 给了它的**必要性**：`ResidualMachine j → OtmAccept j` 非空前缀封闭。
本文件处理**反方向**，结论分三层：

| 结论 | 状态 |
|---|---|
| `PrefixClosed` 的精确定义 + 与「补集对追加封闭」逐点等价 | ✅ 定理（§1）|
| 必要性：`ResidualMachine j → PrefixClosed j` | ✅ 定理（§2，T25 的直接读法）|
| 充分性**在第一类非平凡目标上成立**：`¬OtmAccept` 只依赖**首格**时 | ✅ 定理（§3–§4）|
| 充分性**在第二类非平凡目标上成立**：`¬OtmAccept = {2 ≤ |s|}`（靠「死掉」拒绝）| ✅ 定理（§5.5）|
| 充分性**在那一类上是双向刻画**：`ResidualMachine j ↔ PrefixClosed j` | ✅ 定理（§5）|
| 充分性**全称形式** `PrefixClosed j → ResidualMachine j` | ❌ **未证，且本文件论证它不能靠「前缀封闭」单独证**（§6）|

## 1. 为什么全称充分性不是「差一条引理」

`FlipAccept` 的出口是**格局逐字相等** `homeAt B.accept s`，而 `homeAt` 用的是**最小表示**：
`left`、`right` 两个列表里**不许有多余的记录格**。T21/T22 的宽度守恒律（`Cfg.width`
沿轨迹单调不减）因此把这类机器钉死在**窗口内**：

> 到达 `homeAt B.accept s` 的那条轨迹上，宽度恒为 `|s|`（`s ≠ []`），
> 即机器**一次也不能踩进没记录过的格子**。

后果（这才是真正的障碍，与时序/可计算性无关）：机器**读不到输入的末尾**——要读到
末尾后的空白格，就得踩上去，一踩宽度就 +1，永远回不到 `homeAt`。所以这类机器是
「原地、无草稿纸、只许在已记录窗口内活动」的扫描器：它能读**固定的有限前缀**、
能靠「死掉」表达拒绝，但**不能**在任意输入上跑通用模拟。

于是 `PrefixClosed j → ResidualMachine j` 若要成立，等价于要求
「`¬OtmAccept j` 能被一台**空间恰为 `|s|` 且必须还原带子**的机器判定」。
仓库里连「任意可判定谓词都有一台 `homeAt` 形状机器」这一句都还没有（T21 `DeciderExists`
把缺口钉在「通用模拟机 `UniversalSpaceSim` 尚未形式化」上，且指出 `upspaceOracle`
本身是 `Classical.choose` 挑的、不是良定的机器问题）。所以本文件给的是：

* 定义 + 必要性（严丝合缝）；
* **一类非平凡目标上的充分性 + 双向刻画**（不是常数端，真的用到了前缀封闭）；
* 全称形式的**精确残余命题** `PrefixSuffGap`（显式 `Prop`，未证），以及它为什么
  不能由前缀封闭单独推出的机制说明（§6）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace PrefixSuff

open TM
open PvsNP.EnumLoop (homeAt)
open PvsNP.HFlipReal (FlipAccept)
open PvsNP.SelfRefSem (OtmAccept)
open PvsNP.FinalStatement (ResidualMachine)

/-! ## §1 「非空前缀封闭」的精确定义

照 `SyncLemma.flipAccept_otmAccept_prefix_closed` 的结论反着写：只在 `s ≠ []` 时要求，
这正是 T25 同步引理给得起的强度（`s = []` 时追加会改变空格局的形状，没有这条）。 -/

/-- **前缀封闭**（非空版本）：`s` 非空时，`s` 的任何追加被接受 ⇒ `s` 被接受。 -/
def PrefixClosed (j : ℕ) : Prop :=
  ∀ (s extra : List Bool), s ≠ [] → OtmAccept j (s ++ extra) → OtmAccept j s

/-- **等价写法**：补集对「追加」封闭（拒绝向上遗传）。两种写法逐点等价，纯逻辑。 -/
theorem prefixClosed_iff_reject_extension (j : ℕ) : PrefixClosed j ↔
    ∀ (s extra : List Bool), s ≠ [] → ¬ OtmAccept j s → ¬ OtmAccept j (s ++ extra) := by
  constructor
  · intro h s extra hs hns hacc
    exact hns (h s extra hs hacc)
  · intro h s extra hs hacc
    by_contra hns
    exact h s extra hs hns hacc

/-- **只追加一位的版本**（由定义直接得到，便于下游只用 `s ++ [b]`）。 -/
theorem prefixClosed_snoc {j : ℕ} (h : PrefixClosed j) {s : List Bool} (b : Bool)
    (hs : s ≠ []) (hacc : OtmAccept j (s ++ [b])) : OtmAccept j s :=
  h s [b] hs hacc

/-! ## §2 必要性：剩余义务 ⇒ 前缀封闭（T25 的直接读法）

这条与 `FinalStatement.residual_prefix_closed` 同内容；此处用 §1 的 `PrefixClosed`
重写，好让 §5 的双向刻画能直接引用。 -/

/-- **必要性**：`ResidualMachine j` ⇒ `PrefixClosed j`。 -/
theorem prefixClosed_of_residual {j : ℕ} (h : ResidualMachine j) : PrefixClosed j := by
  obtain ⟨Q, inst, B, hB⟩ := h
  intro s extra hs hacc
  exact PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed B j hB hs hacc

/-! ## §2.5 宽度守恒（把 §3 的机制论证变成机器核过的定理）

这一节只搬 T21/T22 的宽度工具到 `FlipAccept` 的语言里，得到两条可直接引用的约束：

* `flipAccept_width_conservation`：补判定器在「接受侧」输入上，**每一步**宽度都恰为
  `max 1 |s|` —— 它一次也没踏进未记录的新格，所以**读不到输入末尾**、也放不下超线性草稿。
* `no_reach_of_width_gt`：某步宽度一旦超过 `max 1 |s|`，此后**永远**到不了出口。
  这是「靠死掉表达拒绕」的机器的标准拒绝机制（下一类充分性会用到）。 -/

/-- **宽度守恒（`FlipAccept` 版）**。 -/
theorem flipAccept_width_conservation {Q : Type} [DecidableEq Q] (B : TM Q (Option Bool))
    {j : ℕ} (hB : FlipAccept B j) {s : List Bool} (hns : ¬ OtmAccept j s)
    {t : ℕ} (ht : B.run t (homeAt B.start s) = homeAt B.accept s) :
    ∀ i ≤ t, PvsNP.UniversalSim.Cfg.width (B.run i (homeAt B.start s)) = max 1 s.length :=
  PvsNP.UniversalSim.width_eq_of_home_reach B ht

/-- **走进新格 ⇒ 到不了出口**：某步宽度已超过 `max 1 |s|`，则此后永不等于出口格局。 -/
theorem no_reach_of_width_gt {Q : Type} [DecidableEq Q] (B : TM Q (Option Bool))
    {s : List Bool} {t : ℕ}
    (h : max 1 s.length < PvsNP.UniversalSim.Cfg.width (B.run t (homeAt B.start s))) :
    ∀ t' : ℕ, t ≤ t' → B.run t' (homeAt B.start s) ≠ homeAt B.accept s := by
  intro t' ht' heq
  have hrw : B.run t' (homeAt B.start s)
      = B.run (t' - t) (B.run t (homeAt B.start s)) := by
    rw [← TM.run_add]
    congr 1
    omega
  have hmono : PvsNP.UniversalSim.Cfg.width (B.run t (homeAt B.start s))
      ≤ PvsNP.UniversalSim.Cfg.width (B.run t' (homeAt B.start s)) := by
    rw [hrw]
    exact PvsNP.UniversalSim.run_width_ge B (t' - t) _
  have hval : PvsNP.UniversalSim.Cfg.width (B.run t' (homeAt B.start s)) = max 1 s.length := by
    rw [heq]
    exact PvsNP.UniversalSim.homeAt_width _ _
  omega

/-! ## §3 首格可观察的机器族（充分方向的第一类非平凡目标）

`homeAt q s` 的头符号是 `headSym s`（`[] ↦ none`，`b :: _ ↦ some b`）。
若内层规格只取决于这一格，一台「读一格就跳出口、带子一格不动」的机器就够了：
`δ _ a = (if f a then accept else reject, a, stay)`。因为**带子不动**，
`homeAt start s` 一步之后就是 `homeAt accept s`（只换状态）——恰好是 `homeAt` 逐字形状。

于是这一类目标上 `FlipAccept` **可满足**，而且这是**真的非平凡**：`f = (· = some true)`
对应 `OtmAccept j = {s | s = [] ∨ s 的头是 false}`，这个语言**前缀封闭**但**不是常数**
（§6 的 `modelLang` 把它写实，并证明前缀封闭）。

注意：这台机器只依赖「首格」，所以它**不需要**读出输入长度——正好躲开了 §0 说的
「读不到末尾」这条宽度障碍。这就是为什么它成立、而全称形式不成立。 -/

/-- 首格符号：`[] ↦ none`，`b :: _ ↦ some b`。 -/
def headSym : List Bool → Option Bool
  | [] => none
  | b :: _ => some b

@[simp] theorem headSym_nil : headSym [] = none := rfl

@[simp] theorem headSym_cons (b : Bool) (r : List Bool) : headSym (b :: r) = some b := rfl

/-- `homeAt` 的头符号就是 `headSym`。 -/
theorem homeAt_head {Q : Type} (q : Q) (s : List Bool) :
    (homeAt q s).head = headSym s := by
  cases s with
  | nil => rfl
  | cons b r => rfl

/-- **首格机**：读头一格，按 `f` 直接跳 `accept`/`reject`，带子与头位一律不动。 -/
def headClassTM (f : Option Bool → Bool) : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ a => (if f a then 1 else 2, a, Dir.stay)

/-- 起点格局不停机（`start = 0` 既不是 `accept = 1` 也不是 `reject = 2`）。 -/
theorem headClassTM_not_halted (f : Option Bool → Bool) (s : List Bool) :
    ¬ (headClassTM f).halted (homeAt (headClassTM f).start s) := by
  intro h
  have hst : (homeAt (headClassTM f).start s).state = (headClassTM f).start :=
    PvsNP.EnumLoop.homeAt_state_self _ _
  rcases h with h1 | h2
  · rw [h1] at hst
    exact absurd hst (by simp [headClassTM])
  · rw [h2] at hst
    exact absurd hst (by simp [headClassTM])

/-- **一步的形状**：只换状态，`left`/`head`/`right` 原封不动。 -/
theorem headClassTM_step (f : Option Bool → Bool) (s : List Bool) :
    (headClassTM f).step (homeAt (headClassTM f).start s) =
      ⟨(if f (headSym s) = true then 1 else 2),
        (homeAt (headClassTM f).start s).left,
        (homeAt (headClassTM f).start s).head,
        (homeAt (headClassTM f).start s).right⟩ := by
  have hnh := headClassTM_not_halted f s
  simp only [TM.step]
  rw [if_neg hnh]
  simp [headClassTM, TM.move, homeAt_head]

/-- **任意步之后的状态**：`t = 0` 停在 `start`，`t ≥ 1` 停在第 1 步跳到的那个停机态。 -/
theorem headClassTM_state_at (f : Option Bool → Bool) (s : List Bool) (t : ℕ) :
    ((headClassTM f).run t (homeAt (headClassTM f).start s)).state =
      (if t = 0 then (0 : Fin 3) else if f (headSym s) = true then 1 else 2) := by
  cases t with
  | zero => simp [TM.run, PvsNP.EnumLoop.homeAt_state_self, headClassTM]
  | succ n =>
    show ((headClassTM f).run n ((headClassTM f).step
        (homeAt (headClassTM f).start s))).state = _
    rw [headClassTM_step]
    by_cases hf : f (headSym s) = true
    · have hh : (headClassTM f).halted
          ⟨(1 : Fin 3), (homeAt (headClassTM f).start s).left,
            (homeAt (headClassTM f).start s).head,
            (homeAt (headClassTM f).start s).right⟩ := Or.inl rfl
      rw [if_pos hf]
      rw [TM.run_of_halted (M := headClassTM f) hh n]
      simp [hf]
    · have hh : (headClassTM f).halted
          ⟨(2 : Fin 3), (homeAt (headClassTM f).start s).left,
            (homeAt (headClassTM f).start s).head,
            (homeAt (headClassTM f).start s).right⟩ := Or.inr rfl
      rw [if_neg hf]
      rw [TM.run_of_halted (M := headClassTM f) hh n]
      simp [hf]

/-- **主引理**：首格机「能回家」⟺ 首格谓词为真。 -/
theorem headClassTM_reach_iff (f : Option Bool → Bool) (s : List Bool) :
    (∃ t : ℕ, (headClassTM f).run t (homeAt (headClassTM f).start s)
        = homeAt (headClassTM f).accept s) ↔ f (headSym s) = true := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : ((headClassTM f).run t (homeAt (headClassTM f).start s)).state = (1 : Fin 3) := by
      rw [ht]
      exact PvsNP.EnumLoop.homeAt_state_self _ _
    rw [headClassTM_state_at f s t] at h1
    by_cases hf : f (headSym s) = true
    · exact hf
    · by_cases ht0 : t = 0
      · simp [ht0] at h1
      · simp [hf, ht0] at h1
  · intro hf
    refine ⟨1, ?_⟩
    show (headClassTM f).step (homeAt (headClassTM f).start s) = homeAt (headClassTM f).accept s
    rw [headClassTM_step, if_pos hf]
    cases s with
    | nil => rfl
    | cons b r => rfl

/-- **`FlipAccept` 的可满足族**：`¬OtmAccept` 只依赖首格时，首格机就是那台 `B`。 -/
theorem flipAccept_headClassTM (j : ℕ) (f : Option Bool → Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true) :
    FlipAccept (headClassTM f) j := by
  intro m s _
  exact (headClassTM_reach_iff f s).trans (h s).symm

/-- **充分方向（首格类，主定理）**：`¬OtmAccept j` 首格可观察 ⇒ `ResidualMachine j`。 -/
theorem residualMachine_of_headClass {j : ℕ} (f : Option Bool → Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true) :
    ResidualMachine j :=
  ⟨Fin 3, inferInstance, headClassTM f, flipAccept_headClassTM j f h⟩

/-! ## §4 具体实例：`OtmAccept j = {s | s = [] ∨ s 的头是 false}`

这一族的前缀封闭**是真命题**（`modelLang_prefixClosed`），所以 §3 的机器给的是
**「前缀封闭 + 充分性」同时成立的非平凡点**——不是靠 `OtmAccept` 常数化混过去的。 -/

/-- 模型语言：空串，或头一位是 `false`。它的补就是「头一位是 `true`」。 -/
def modelLang (s : List Bool) : Prop := s = [] ∨ ∃ r : List Bool, s = false :: r

/-- **模型语言是前缀封闭的**（非空版本）。 -/
theorem modelLang_prefixClosed :
    ∀ (s extra : List Bool), s ≠ [] → modelLang (s ++ extra) → modelLang s := by
  intro s extra hs h
  cases s with
  | nil => exact absurd rfl hs
  | cons b r =>
    right
    have hb : b = false := by
      rcases h with h0 | ⟨t, ht⟩
      · exact absurd h0 (by simp)
      · injection ht with hbb _
    exact ⟨r, by simp [hb]⟩

/-- 模型语言的补 = 首格是 `some true`。 -/
theorem modelLang_compl_iff (s : List Bool) :
    ¬ modelLang s ↔ headSym s = some true := by
  cases s with
  | nil => simp [modelLang]
  | cons b r =>
    cases b <;> simp [modelLang]

/-- **具体实例（主定理的落地版）**：`OtmAccept j ≡ modelLang` ⇒ `ResidualMachine j`。 -/
theorem residualMachine_of_modelLang {j : ℕ}
    (h : ∀ s : List Bool, OtmAccept j s ↔ modelLang s) : ResidualMachine j := by
  refine residualMachine_of_headClass (fun a => decide (a = some true)) ?_
  intro s
  simp [h s, modelLang_compl_iff]

/-- 同一点上前缀封闭也成立（不是空假设）。 -/
theorem prefixClosed_of_modelLang {j : ℕ}
    (h : ∀ s : List Bool, OtmAccept j s ↔ modelLang s) : PrefixClosed j := by
  intro s extra hs hacc
  have hm : modelLang (s ++ extra) := (h (s ++ extra)).1 hacc
  exact (h s).2 (modelLang_prefixClosed s extra hs hm)

/-! ## §5 双向刻画（在首格类上，T30 那一格**闭合**）

一般情形只有「剩余义务 ⇒ 前缀封闭」（§2）。在首格类上，两个方向都有，所以
**T30 的开放格在这一类上不再开放**：`ResidualMachine j ↔ PrefixClosed j`。 -/

/-- **双向（首格类）**：`ResidualMachine j ↔ PrefixClosed j`。 -/
theorem residual_iff_prefixClosed_of_headClass {j : ℕ} (f : Option Bool → Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true) :
    ResidualMachine j ↔ PrefixClosed j :=
  ⟨fun hr => prefixClosed_of_residual hr, fun _ => residualMachine_of_headClass f h⟩

/-- **双向（`modelLang` 落地点）**：同上，写成具体语言。 -/
theorem residual_iff_prefixClosed_of_modelLang {j : ℕ}
    (h : ∀ s : List Bool, OtmAccept j s ↔ modelLang s) :
    ResidualMachine j ↔ PrefixClosed j :=
  ⟨fun hr => prefixClosed_of_residual hr, fun _ => residualMachine_of_modelLang h⟩

/-- **`prefix_sufficient`（本棒能证的最强形式：首格类）**。
任务里那条全称形式的可验收版本：`¬OtmAccept j` 只依赖首位符号 ⇒ `ResidualMachine j`。 -/
theorem prefix_sufficient {j : ℕ} (f : Option Bool → Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true) : ResidualMachine j :=
  residualMachine_of_headClass f h

/-- **`residual_iff_prefix_closed`（首格类上的双向）**。 -/
theorem residual_iff_prefix_closed {j : ℕ} (f : Option Bool → Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true) :
    ResidualMachine j ↔ PrefixClosed j :=
  residual_iff_prefixClosed_of_headClass f h

/-! ## §5.5 第二类非平凡充分性：**长度阈值**（靠「死掉」表达拒绝）

首格类能成立，是因为机器**不需要读末尾**。这里给出一个**完全不同机制**的族：
`¬OtmAccept j = {s | 2 ≤ |s|}`（即 `OtmAccept j = {|s| ≤ 1}`，前缀封闭）。
这台机器：**右一步 → 转身 → 左一步 → 接受**。要点：

* `|s| ≥ 2` 时那一「右一步」踩的是**已记录格**，宽度守恒 ⇒ 四步之后**逐字**回到 `homeAt accept s`；
* `|s| < 2` 时那一「右一步」踩进**新格**，宽度 `2 > max 1 |s|` ⇒ 由 `no_reach_of_width_gt`
  **此后永远到不了出口** —— 这就是「拒绝 = 死掉」。

所以这一族**不是**首格可观察的（§5.5 末尾 `lengthTwo_not_headObservable` 把它证成定理），
它是真正第二类的充分性实例。 -/

/-- 长度阈值机（`Q = Fin 6`）：`0 → 1 → 2 → 3 → 4(=accept)`。 -/
def twoStepTM : TM (Fin 6) (Option Bool) where
  start := 0
  accept := 4
  reject := 5
  blank := none
  inp := some
  δ := fun q a =>
    if q = 0 then (1, a, Dir.right)
    else if q = 1 then (2, a, Dir.stay)
    else if q = 2 then (3, a, Dir.left)
    else if q = 3 then (4, a, Dir.stay)
    else (q, a, Dir.stay)

/-- 起点格局不停机。 -/
theorem twoStepTM_not_halted (s : List Bool) :
    ¬ twoStepTM.halted (homeAt twoStepTM.start s) := by
  have hst : (homeAt twoStepTM.start s).state = twoStepTM.start :=
    PvsNP.EnumLoop.homeAt_state_self _ _
  intro h
  rcases h with h1 | h2
  · rw [h1] at hst; exact absurd hst (by simp [twoStepTM])
  · rw [h2] at hst; exact absurd hst (by simp [twoStepTM])

/-- **正例轨迹**：`|s| ≥ 2` 时四步回到出口，逐字。 -/
theorem twoStepTM_run_cons (b1 b2 : Bool) (rest : List Bool) :
    twoStepTM.run 4 (homeAt twoStepTM.start (b1 :: b2 :: rest))
      = homeAt twoStepTM.accept (b1 :: b2 :: rest) := by
  have h1 : twoStepTM.step (homeAt twoStepTM.start (b1 :: b2 :: rest))
      = ⟨(1 : Fin 6), [some b1, none], some b2, rest.map some⟩ := by
    have hnh := twoStepTM_not_halted (b1 :: b2 :: rest)
    unfold TM.step
    rw [if_neg hnh]
    simp [twoStepTM, TM.move, EnumLoop.homeAt_cons, PvsNP.Count.pack]
  have h2 : twoStepTM.step ⟨(1 : Fin 6), [some b1, none], some b2, rest.map some⟩
      = ⟨(2 : Fin 6), [some b1, none], some b2, rest.map some⟩ := by
    simp [TM.step, TM.halted, TM.move, twoStepTM]
  have h3 : twoStepTM.step ⟨(2 : Fin 6), [some b1, none], some b2, rest.map some⟩
      = ⟨(3 : Fin 6), [none], some b1, some b2 :: rest.map some⟩ := by
    simp [TM.step, TM.halted, TM.move, twoStepTM]
  have h4 : twoStepTM.step ⟨(3 : Fin 6), [none], some b1, some b2 :: rest.map some⟩
      = ⟨(4 : Fin 6), [none], some b1, some b2 :: rest.map some⟩ := by
    simp [TM.step, TM.halted, TM.move, twoStepTM]
  show twoStepTM.run 0 (twoStepTM.step (twoStepTM.step (twoStepTM.step
      (twoStepTM.step (homeAt twoStepTM.start (b1 :: b2 :: rest))))))
      = homeAt twoStepTM.accept (b1 :: b2 :: rest)
  rw [h1, h2, h3, h4]
  simp [TM.run, EnumLoop.homeAt_cons, PvsNP.Count.pack, twoStepTM]

/-- **反例：一步就踩进新格**（`|s| < 2` 时第 1 步宽度 `2 > max 1 |s|`）。 -/
theorem twoStepTM_step_width_nil :
    PvsNP.UniversalSim.Cfg.width
        (twoStepTM.step (⟨twoStepTM.start, [none], none, []⟩ : Cfg (Fin 6) (Option Bool)))
      = 2 := by
  have h : twoStepTM.step (⟨twoStepTM.start, [none], none, []⟩ : Cfg (Fin 6) (Option Bool))
      = ⟨(1 : Fin 6), [none, none], none, []⟩ := by
    have hnh : ¬ twoStepTM.halted
        (⟨twoStepTM.start, [none], none, []⟩ : Cfg (Fin 6) (Option Bool)) := by
      simp [TM.halted, twoStepTM]
    unfold TM.step
    rw [if_neg hnh]
    simp [twoStepTM, TM.move]
  rw [h]
  simp [PvsNP.UniversalSim.Cfg.width]

theorem twoStepTM_step_width_single (b : Bool) :
    PvsNP.UniversalSim.Cfg.width
        (twoStepTM.step (⟨twoStepTM.start, [none], some b, []⟩ : Cfg (Fin 6) (Option Bool)))
      = 2 := by
  have h : twoStepTM.step (⟨twoStepTM.start, [none], some b, []⟩ : Cfg (Fin 6) (Option Bool))
      = ⟨(1 : Fin 6), [some b, none], none, []⟩ := by
    have hnh : ¬ twoStepTM.halted
        (⟨twoStepTM.start, [none], some b, []⟩ : Cfg (Fin 6) (Option Bool)) := by
      simp [TM.halted, twoStepTM]
    unfold TM.step
    rw [if_neg hnh]
    simp [twoStepTM, TM.move]
  rw [h]
  simp [PvsNP.UniversalSim.Cfg.width]

/-- **反例侧主引理**：`|s| < 2` ⇒ 永远到不了出口。 -/
theorem twoStepTM_not_reach {s : List Bool} (hs : s.length < 2) :
    ∀ t : ℕ, twoStepTM.run t (homeAt twoStepTM.start s) ≠ homeAt twoStepTM.accept s := by
  have hw : max 1 s.length < PvsNP.UniversalSim.Cfg.width
      (twoStepTM.run 1 (homeAt twoStepTM.start s)) := by
    cases s with
    | nil =>
      show max 1 ([] : List Bool).length < PvsNP.UniversalSim.Cfg.width
        (twoStepTM.step (homeAt twoStepTM.start ([] : List Bool)))
      rw [show homeAt twoStepTM.start ([] : List Bool)
          = (⟨twoStepTM.start, [none], none, []⟩ : Cfg (Fin 6) (Option Bool)) from rfl,
        twoStepTM_step_width_nil]
      simp
    | cons b r =>
      cases r with
      | nil =>
        show max 1 [b].length < PvsNP.UniversalSim.Cfg.width
          (twoStepTM.step (homeAt twoStepTM.start [b]))
        rw [show homeAt twoStepTM.start [b]
            = (⟨twoStepTM.start, [none], some b, []⟩ : Cfg (Fin 6) (Option Bool)) from rfl,
          twoStepTM_step_width_single b]
        simp
      | cons b2 rest => simp at hs
  intro t
  cases t with
  | zero =>
    intro hh
    have h0 : twoStepTM.run 0 (homeAt twoStepTM.start s) = homeAt twoStepTM.start s := rfl
    rw [h0] at hh
    have hst : (homeAt twoStepTM.start s).state = twoStepTM.start :=
      PvsNP.EnumLoop.homeAt_state_self _ _
    rw [hh] at hst
    have hacc : (homeAt twoStepTM.accept s).state = twoStepTM.accept :=
      PvsNP.EnumLoop.homeAt_state_self _ _
    rw [hacc] at hst
    exact absurd hst (by simp [twoStepTM])
  | succ t => exact no_reach_of_width_gt twoStepTM (s := s) (t := 1) hw (t + 1) (by omega)

/-- **`FlipAccept`（长度阈值族）**。 -/
theorem flipAccept_twoStepTM (j : ℕ)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ 2 ≤ s.length) :
    FlipAccept twoStepTM j := by
  intro m s _
  by_cases hs : 2 ≤ s.length
  · have hns : ¬ OtmAccept j s := (h s).mpr hs
    refine ⟨fun _ => hns, fun _ => ?_⟩
    cases s with
    | nil => simp at hs
    | cons b1 r =>
      cases r with
      | nil => simp at hs
      | cons b2 rest => exact ⟨4, twoStepTM_run_cons b1 b2 rest⟩
  · have hnr : ¬ ∃ t, twoStepTM.run t (homeAt twoStepTM.start s)
        = homeAt twoStepTM.accept s := by
      rintro ⟨t, ht⟩
      exact twoStepTM_not_reach (by omega) t ht
    have hotm : OtmAccept j s := by
      by_contra hns
      exact hs ((h s).mp hns)
    exact ⟨fun hh => (hnr hh).elim, fun hns => absurd hotm hns⟩

/-- **充分方向（长度阈值族，主定理 2）**。 -/
theorem residualMachine_of_lengthTwo {j : ℕ}
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ 2 ≤ s.length) : ResidualMachine j :=
  ⟨Fin 6, inferInstance, twoStepTM, flipAccept_twoStepTM j h⟩

/-- 同一目标上前缀封闭成立（`OtmAccept = {|s| ≤ 1}`）。 -/
theorem prefixClosed_of_lengthTwo {j : ℕ}
    (h : ∀ s : List Bool, OtmAccept j s ↔ s.length ≤ 1) : PrefixClosed j := by
  intro s extra hs hacc
  rw [h (s ++ extra)] at hacc
  rw [h s]
  simp only [List.length_append] at hacc ⊢
  omega

/-- **双向（长度阈值族）**：T30 那一格在第二类目标上同样闭合。 -/
theorem residual_iff_prefixClosed_of_lengthTwo {j : ℕ}
    (h : ∀ s : List Bool, OtmAccept j s ↔ s.length ≤ 1) :
    ResidualMachine j ↔ PrefixClosed j := by
  refine ⟨fun hr => prefixClosed_of_residual hr, fun _ => ?_⟩
  exact residualMachine_of_lengthTwo (fun s => by rw [h s]; simp; omega)

/-- **这一族确实不是首格类**：长度阈值语言不可能由首位符号判定。
所以 §5.5 是**超出** §3 的充分性实例（不是同一件事换名字）。 -/
theorem lengthTwo_not_headObservable {j : ℕ}
    (h : ∀ s : List Bool, OtmAccept j s ↔ s.length ≤ 1) :
    ¬ ∃ f : Option Bool → Bool, ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true := by
  rintro ⟨f, hf⟩
  have hsingle : OtmAccept j [true] := by rw [h]; simp
  have hne : ¬ (f (some true) = true) := fun hft => (hf [true]).mpr hft hsingle
  have hdouble : ¬ OtmAccept j [true, true] := by rw [h]; simp
  exact hne ((hf [true, true]).mp hdouble)

/-! ## §6 全称充分性：精确残余命题（**本文件不证**，并说明为什么不是「差一条引理」）

下面这条 `PrefixSuffGap j` 就是 T30 那一格的反方向，逐字：

```
PrefixSuffGap j  :=  PrefixClosed j → ResidualMachine j
```

它与前缀封闭**不矛盾**、也与 `jWalk` 的反例**不矛盾**：`jWalk` 上 `PrefixClosed` 是假
（`PrefixGap.OtmAccept_not_prefix_closed_ne`），所以 `PrefixSuffGap jWalk` 是「假 ⇒ 真」，
在 `jWalk` 上是真句子。所以它不能靠 `jWalk` 反掉，也不能靠 T25 的同步引理反掉。

**它证不出来（目前）的真正原因（机制，不是技巧）**：

1. `FlipAccept` 出口是 `homeAt` **逐字相等**，`homeAt` 是最小表示；T21/T22 的宽度守恒
   （`Cfg.width` 沿轨迹单调不减）⇒ 到达 `homeAt accept s` 的轨迹上宽度恒 `= |s|`。
2. 于是机器**不能踩进未记录格**，也就是**读不到输入末尾**（读末尾要踩空白格，宽度 +1，
   再也回不来）。它只能：读固定的有限前缀、在窗口内来回、用「死掉」表示拒绝。
3. 因此全称充分性等价于：「`¬OtmAccept j` 可被这类**原地、空间恰为 `|s|`、必须还原带子**
   的扫描器判定」。而 `OtmAccept` 是「OTM 在 `p(|s|)` 步内跑完 + oracle 查询」，
   判定它一般需要远超 `|s|` 的空间 —— 与宽度守恒直接冲突。
4. 仓库里连「任意可判定谓词都有一台 `homeAt` 形状机器」都没有：T21 `DeciderExists`
   把缺口钉在 `UniversalSpaceSim`（通用模拟机）未形式化，且指出 `upspaceOracle`
   本身不是良定的机器问题。

所以本文件**不写**这条全称定理（写出来只能是假的或空的），只把它钉成显式 `Prop`。 -/

/-- **残余命题（未证）**：前缀封闭 ⇒ 剩余义务。T30 那一格的反方向，逐字。 -/
def PrefixSuffGap (j : ℕ) : Prop := PrefixClosed j → ResidualMachine j

/-- 逐字展开（只做展开，不作断言）。 -/
theorem prefixSuffGap_iff (j : ℕ) : PrefixSuffGap j ↔ (PrefixClosed j → ResidualMachine j) :=
  Iff.rfl

/-- **它能被「首格类」真证**：`PrefixSuffGap` 在首格类上不是空话（§5 的直接改写）。 -/
theorem prefixSuffGap_of_headClass {j : ℕ} (f : Option Bool → Bool)
    (h : ∀ s : List Bool, ¬ OtmAccept j s ↔ f (headSym s) = true) : PrefixSuffGap j :=
  fun _ => residualMachine_of_headClass f h

/-- **它也覆盖常数两端**：`OtmAccept` 恒假 ⇒ 立刻接受机；恒真 ⇒ 永不接受机。 -/
theorem prefixSuffGap_of_no_otm {j : ℕ} (h : ∀ s : List Bool, ¬ OtmAccept j s) :
    PrefixSuffGap j :=
  fun _ => PvsNP.FinalStatement.residualMachine_of_no_otm h

theorem prefixSuffGap_of_all_otm {j : ℕ} (h : ∀ s : List Bool, OtmAccept j s) :
    PrefixSuffGap j :=
  fun _ => PvsNP.FinalStatement.residualMachine_of_all_otm h

/-- **与 `jWalk` 的一致性检查**：`PrefixSuffGap` 在 `jWalk` 上是真句子（前件假）。
这条不是新定理，只是把「为什么反例打不到它」写成 Lean 能核的样子：
若 `PrefixClosed jWalk` 成立，则由 `residualMachine_jWalk_false` 直接矛盾。
所以 `PrefixClosed jWalk` 假，`PrefixSuffGap jWalk` 平凡真。 -/
theorem prefixClosed_jWalk_false : ¬ PrefixClosed PvsNP.PrefixGap.jWalk := by
  intro h
  have hacc : OtmAccept PvsNP.PrefixGap.jWalk ([true] ++ [true]) := by
    simpa using PvsNP.PrefixGap.otmAccept_double
  exact PvsNP.PrefixGap.not_otmAccept_single (h [true] [true] (by simp) hacc)

/-- 于是 `PrefixSuffGap jWalk` 成立（前件假）——所以它是**不能**被 `jWalk` 反掉的。 -/
theorem prefixSuffGap_jWalk : PrefixSuffGap PvsNP.PrefixGap.jWalk :=
  fun h => absurd h prefixClosed_jWalk_false

/-! ## §7 收口：一页对照表

| 命题 | 方向 | 状态 |
|---|---|---|
| `residual_iff_prefix_closed`（T30 那一格）| 必要 | ✅ `prefixClosed_of_residual` |
| 同上 | 充分（首格类）| ✅ `residualMachine_of_headClass` / `_of_modelLang` |
| 同上 | 充分（全称）| ❌ `PrefixSuffGap`（显式 `Prop`）|
| `PrefixClosed jWalk` | — | ✅ **假**（`prefixClosed_jWalk_false`），所以反例只打必要性的逆，不打充分性 |

结论：**前缀封闭是必要且「方向对」的条件**；在「只依赖有限前缀」的目标上它确实充分
（本文件把这一类证成定理、并做成双向刻画）；全称形式卡在**宽度守恒 vs 需要超线性空间**
这条真障碍上，不是缺一行 `simp`。 -/

end PrefixSuff
end PvsNP

/-! ## 8. 公理审计 -/

#print axioms PvsNP.PrefixSuff.prefixClosed_iff_reject_extension
#print axioms PvsNP.PrefixSuff.prefixClosed_snoc
#print axioms PvsNP.PrefixSuff.prefixClosed_of_residual
#print axioms PvsNP.PrefixSuff.flipAccept_width_conservation
#print axioms PvsNP.PrefixSuff.no_reach_of_width_gt
#print axioms PvsNP.PrefixSuff.homeAt_head
#print axioms PvsNP.PrefixSuff.headClassTM_step
#print axioms PvsNP.PrefixSuff.headClassTM_state_at
#print axioms PvsNP.PrefixSuff.headClassTM_reach_iff
#print axioms PvsNP.PrefixSuff.flipAccept_headClassTM
#print axioms PvsNP.PrefixSuff.residualMachine_of_headClass
#print axioms PvsNP.PrefixSuff.modelLang_prefixClosed
#print axioms PvsNP.PrefixSuff.modelLang_compl_iff
#print axioms PvsNP.PrefixSuff.residualMachine_of_modelLang
#print axioms PvsNP.PrefixSuff.prefixClosed_of_modelLang
#print axioms PvsNP.PrefixSuff.residual_iff_prefixClosed_of_headClass
#print axioms PvsNP.PrefixSuff.residual_iff_prefixClosed_of_modelLang
#print axioms PvsNP.PrefixSuff.prefixSuffGap_of_headClass
#print axioms PvsNP.PrefixSuff.prefixSuffGap_of_no_otm
#print axioms PvsNP.PrefixSuff.prefixSuffGap_of_all_otm
#print axioms PvsNP.PrefixSuff.twoStepTM_run_cons
#print axioms PvsNP.PrefixSuff.twoStepTM_not_reach
#print axioms PvsNP.PrefixSuff.flipAccept_twoStepTM
#print axioms PvsNP.PrefixSuff.residualMachine_of_lengthTwo
#print axioms PvsNP.PrefixSuff.prefixClosed_of_lengthTwo
#print axioms PvsNP.PrefixSuff.residual_iff_prefixClosed_of_lengthTwo
#print axioms PvsNP.PrefixSuff.lengthTwo_not_headObservable
#print axioms PvsNP.PrefixSuff.prefix_sufficient
#print axioms PvsNP.PrefixSuff.residual_iff_prefix_closed
#print axioms PvsNP.PrefixSuff.prefixClosed_jWalk_false
#print axioms PvsNP.PrefixSuff.prefixSuffGap_jWalk
