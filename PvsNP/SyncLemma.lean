import PvsNP.UniversalSim
import PvsNP.HFlipReal
import PvsNP.FlipAcceptSat

/-!
# T25 · 同步引理：输入末尾追加 `extra` 不改变前 `t` 步（`sync_prefix`）

## 0. 一句话

T22 的 `width_eq_of_home_reach` 说：「从 `homeAt start s` 跑到 `homeAt accept s`」这条轨迹上
宽度恒为 `max 1 |s|`，即机器**一次也没走进新格**。本文件把这条守恒律升级成一条**同步引理**：

> `homeAt start (s ++ extra)` 与 `homeAt start s` 只差「右边多接了一段 `extra`」，
> 而轨迹上不走进新格 ⇒ 前 `t` 步**状态相同、左边相同、头符号相同、右边只差那段 `extra`**
> （`AheadBy (extra.map some)`）。

推论（**这是本棒真正的收获**）：

* `home_reach_extension`：`s ≠ []` 且 `s` 上「能回家」，则 `s ++ extra` 上**同一步数**也能回家。
* `flipAccept_not_otmAccept_extension`：`FlipAccept B j` ⇒
  `¬ OtmAccept j s → ¬ OtmAccept j (s ++ extra)`（`s ≠ []`）。
  等价写法 `flipAccept_otmAccept_prefix_closed`：`OtmAccept j (s ++ extra) → OtmAccept j s`。
* `flipAccept_attains_false / _true`：`hflip` 形状**两边都有具体机器**（`OtmAccept` 恒假时
  「立刻接受」机；恒真时「永不接受」机）⇒ **宽度 + 同步引理否不掉 `hflip` 形状**。

⚠️ **诚实标注（本棒最重要的判断）**：T22 `NOTES_T22_SIM.md` §4 拟证的
`flipAccept_ignores_extension : FlipAccept B j → ∀ s, OtmAccept j s` **是假命题方向**，
本文件用 `flipAccept_attains_true` 把它的反例侧（`OtmAccept` 恒真也有机器）机器化。
宽度守恒真正给的是上面第三条那个**单向**结论（`¬ OtmAccept` 对追加封闭），
它既不与 `hsem` 的意图矛盾、也不是「`hflip` 不可满足」。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace SyncLemma

open PvsNP.UniversalSim
open PvsNP.EnumLoop (homeAt)
open PvsNP.HFlipReal (FlipAccept)
open PvsNP.SelfRefSem (OtmAccept)

/-! ## §1 窗口读取工具（`Cfg.cellR` / `Cfg.cellL`）

「第 `i` 位在带上的内容」用两个单向 `Option`-读取表达：`cellR k = right.get? k`
（头右边第 `k` 格）、`cellL k = left.get? k`（头左边第 `k` 格，最近的在 `0`）。
两份记录都是**有界**的：`none` 表示「这一格没被记录过」。 -/

/-- 头右边第 `k` 格的内容（`none` ⇒ 未记录）。 -/
def Cfg.cellR {Q Γ : Type} (c : Cfg Q Γ) (k : ℕ) : Option Γ := c.right[k]?

/-- 头左边第 `k` 格的内容（`k = 0` 是紧贴头左边那格；`none` ⇒ 未记录）。 -/
def Cfg.cellL {Q Γ : Type} (c : Cfg Q Γ) (k : ℕ) : Option Γ := c.left[k]?

/-- 追加不会改变窗口内已记录位置的读数（右边）。 -/
theorem Cfg.cellR_append_of_lt {Q Γ : Type} (c : Cfg Q Γ) (γ : List Γ) {k : ℕ}
    (hk : k < c.right.length) : Cfg.cellR (⟨c.state, c.left, c.head, c.right ++ γ⟩ : Cfg Q Γ) k
      = Cfg.cellR c k := by
  unfold Cfg.cellR
  exact List.getElem?_append_left hk

/-- 追加之后的「新格」读数就是追加段本身。 -/
theorem Cfg.cellR_append_add {Q Γ : Type} (c : Cfg Q Γ) (γ : List Γ) (k : ℕ) :
    Cfg.cellR (⟨c.state, c.left, c.head, c.right ++ γ⟩ : Cfg Q Γ) (c.right.length + k)
      = γ[k]? := by
  unfold Cfg.cellR
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- 追加不影响左边读数。 -/
theorem Cfg.cellL_append {Q Γ : Type} (c : Cfg Q Γ) (γ : List Γ) (k : ℕ) :
    Cfg.cellL (⟨c.state, c.left, c.head, c.right ++ γ⟩ : Cfg Q Γ) k = Cfg.cellL c k := rfl

/-! ## §2 `AheadBy`：局部一致性关系

`AheadBy γ c c'`：`c'` 与 `c` **状态、左边、头符号逐字相同**，右边只多接一段 `γ`。
这正是「两段输入只在超出前一段的尾部不同」在格局层的形状。 -/

/-- 局部一致性（右带接 `γ`）。 -/
def AheadBy {Q Γ : Type} (γ : List Γ) (c c' : Cfg Q Γ) : Prop :=
  c'.state = c.state ∧ c'.left = c.left ∧ c'.head = c.head ∧ c'.right = c.right ++ γ

theorem AheadBy.state_eq {Q Γ : Type} {γ : List Γ} {c c' : Cfg Q Γ}
    (h : AheadBy γ c c') : c'.state = c.state := h.1

theorem AheadBy.left_eq {Q Γ : Type} {γ : List Γ} {c c' : Cfg Q Γ}
    (h : AheadBy γ c c') : c'.left = c.left := h.2.1

theorem AheadBy.head_eq {Q Γ : Type} {γ : List Γ} {c c' : Cfg Q Γ}
    (h : AheadBy γ c c') : c'.head = c.head := h.2.2.1

theorem AheadBy.right_eq {Q Γ : Type} {γ : List Γ} {c c' : Cfg Q Γ}
    (h : AheadBy γ c c') : c'.right = c.right ++ γ := h.2.2.2

/-- 自反：`γ = []` 时两格局相同。 -/
theorem ahead_refl {Q Γ : Type} (c : Cfg Q Γ) : AheadBy [] c c :=
  ⟨rfl, rfl, rfl, (List.append_nil _).symm⟩

/-- 停机状态只看状态那一格 ⇒ `AheadBy` 两边同时停机。 -/
theorem halted_congr {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {γ : List Γ}
    {c c' : Cfg Q Γ} (h : AheadBy γ c c') : M.halted c' ↔ M.halted c := by
  simp [TM.halted, h.state_eq]

/-! ## §3 一步同步：宽度不变时 `AheadBy` 保持

唯一会破的一格是「`right = []` 且向右走」——那一步宽度会 +1，正好被
`hw : Cfg.width (M.step c) = Cfg.width c` 排掉。 -/

theorem step_ahead {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {γ : List Γ}
    {c c' : Cfg Q Γ} (h : AheadBy γ c c')
    (hw : Cfg.width (M.step c) = Cfg.width c) :
    AheadBy γ (M.step c) (M.step c') := by
  obtain ⟨hst, hl, hhd, hr⟩ := h
  by_cases hh : M.halted c
  · have hh' : M.halted c' := (halted_congr M ⟨hst, hl, hhd, hr⟩).mpr hh
    rw [TM.step_of_halted M hh, TM.step_of_halted M hh']
    exact ⟨hst, hl, hhd, hr⟩
  · have hh' : ¬ M.halted c' := fun hc => hh ((halted_congr M ⟨hst, hl, hhd, hr⟩).mp hc)
    cases hδdef : M.δ c.state c.head with
    | mk s ad =>
      cases ad with
      | mk a d =>
        have hδ : M.δ c'.state c'.head = (s, a, d) := by rw [hst, hhd, hδdef]
        have hstep : M.step c = TM.move M s c.left a c.right d := by
          unfold TM.step
          rw [if_neg hh, hδdef]
        have hstep' : M.step c' = TM.move M s c'.left a c'.right d := by
          unfold TM.step
          rw [if_neg hh', hδ]
        have hw' : Cfg.width (TM.move M s c.left a c.right d) = Cfg.width c := by
          rw [← hstep]; exact hw
        rw [hstep, hstep', hl, hr]
        cases d with
        | stay => exact ⟨rfl, rfl, rfl, rfl⟩
        | left =>
          cases hl' : c.left with
          | nil => exact ⟨rfl, rfl, rfl, by simp [TM.move, hl']⟩
          | cons b l' => exact ⟨rfl, rfl, rfl, by simp [TM.move, hl']⟩
        | right =>
          cases hr' : c.right with
          | nil =>
            exfalso
            simp only [Cfg.width, TM.move, hr', List.length_nil, List.length_cons,
              List.append_nil] at hw'
            omega
          | cons b r' => exact ⟨rfl, rfl, rfl, by simp [TM.move, hr']⟩

/-! ## §4 同步引理（骨架版）：宽度恒定时，`t` 步后仍 `AheadBy` -/

theorem run_ahead {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) :
    ∀ (t : ℕ) (c c' : Cfg Q Γ) (γ : List Γ) (W : ℕ), AheadBy γ c c' →
      (∀ i ≤ t, Cfg.width (M.run i c) = W) → AheadBy γ (M.run t c) (M.run t c') := by
  intro t
  induction t with
  | zero => intro c c' γ W h _; exact h
  | succ t ih =>
    intro c c' γ W h hw
    have h0 : Cfg.width (M.step c) = Cfg.width c := by
      have h1 := hw 1 (Nat.succ_le_succ (Nat.zero_le t))
      have h0' := hw 0 (Nat.zero_le _)
      rw [show M.run 1 c = M.step c from rfl] at h1
      rw [show M.run 0 c = c from rfl] at h0'
      rw [h1, h0']
    have hstep : AheadBy γ (M.step c) (M.step c') := step_ahead M h h0
    refine ih (M.step c) (M.step c') γ W hstep ?_
    intro i hi
    have := hw (i + 1) (by omega)
    rwa [show M.run (i + 1) c = M.run i (M.step c) from rfl] at this

/-! ## §5 `sync_prefix`：`homeAt` 起点上的同步 -/

/-- `homeAt` 的追加展开：右边多一段 `extra`，其余逐字不变（`s ≠ []`）。 -/
theorem homeAt_append {Q : Type} (q : Q) {s : List Bool} (hs : s ≠ []) (extra : List Bool) :
    homeAt q (s ++ extra)
      = ⟨q, (homeAt q s).left, (homeAt q s).head, (homeAt q s).right ++ extra.map some⟩ := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b rest =>
    simp [EnumLoop.homeAt_cons, PvsNP.Count.pack, List.map_append]

/-- 起点一对格局的 `AheadBy`（要求 `s ≠ []`：`s = []` 时 `homeAt` 的头符号是 `none`）。 -/
theorem homeAt_ahead {Q : Type} (q : Q) {s extra : List Bool} (hs : s ≠ []) :
    AheadBy (extra.map some) (homeAt q s) (homeAt q (s ++ extra)) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons b rest =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp [EnumLoop.homeAt, EnumLoop.homeT, PvsNP.Count.pack, List.map_append]

/-- **同步引理**：`s ≠ []`，在 `s` 上「跑到出口」用 `t` 步；
则在 `s ++ extra` 上跑同样 `t` 步，每一步都与 `s` 上那一步 `AheadBy (extra.map some)`
（状态、左边、头符号相同，右边只多接 `extra`）。 -/
theorem sync_prefix {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) {s extra : List Bool}
    (hs : s ≠ []) {t : ℕ}
    (h : M.run t (homeAt M.start s) = homeAt M.accept s) :
    ∀ i ≤ t, AheadBy (extra.map some) (M.run i (homeAt M.start s))
      (M.run i (homeAt M.start (s ++ extra))) := by
  intro i hi
  have hinit : AheadBy (extra.map some) (homeAt M.start s) (homeAt M.start (s ++ extra)) :=
    homeAt_ahead M.start hs
  refine run_ahead M i _ _ (extra.map some) (max 1 s.length) hinit ?_
  intro j hj
  exact PvsNP.UniversalSim.width_eq_of_home_reach M h j (le_trans hj hi)

/-- 「到出口」的格局唯一性：`AheadBy` 到 `homeAt q s` 的格局**就是** `homeAt q (s ++ extra)`。 -/
theorem eq_homeAt_of_ahead {Q : Type} {q : Q} {s extra : List Bool} (hs : s ≠ [])
    {c : Cfg Q (Option Bool)} (h : AheadBy (extra.map some) (homeAt q s) c) :
    c = homeAt q (s ++ extra) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases c with
  | mk cst cl chd cr =>
    simp only [] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, homeAt_append q hs extra, EnumLoop.homeAt_state_self]

/-! ## §6 主推论：能回家 ⇒ 追加后同步数也能回家 -/

/-- **`home_reach_extension`**：`s ≠ []` 且 `s` 上能（`t` 步）回到 `homeAt accept s`，
则在 `s ++ extra` 上用**同一 `t` 步**也能回到 `homeAt accept (s ++ extra)`。 -/
theorem home_reach_extension {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {s extra : List Bool} (hs : s ≠ []) {t : ℕ}
    (h : M.run t (homeAt M.start s) = homeAt M.accept s) :
    M.run t (homeAt M.start (s ++ extra)) = homeAt M.accept (s ++ extra) := by
  have hrun := sync_prefix (extra := extra) M hs h t le_rfl
  rw [h] at hrun
  exact eq_homeAt_of_ahead hs hrun

/-! ## §7 对 `FlipAccept` 的后果

`FlipAccept B j` ⇔ 「能回家」恰好是 `¬ OtmAccept j`。配上 §6：

* `¬ OtmAccept j s` ⇒ `¬ OtmAccept j (s ++ extra)`（`s ≠ []`）——**真结论**；
* 等价的正面写法：`OtmAccept j (s ++ extra) → OtmAccept j s`（`OtmAccept` 前缀封闭）。 -/

section Flip
variable {Qb : Type} [DecidableEq Qb]

/-- **`flipAccept_not_otmAccept_extension`**：`FlipAccept` 迫使 `¬ OtmAccept` 对「追加」封闭。 -/
theorem flipAccept_not_otmAccept_extension (B : TM Qb (Option Bool)) (j : ℕ)
    (hflip : FlipAccept B j) {s extra : List Bool} (hs : s ≠ [])
    (h : ¬ OtmAccept j s) : ¬ OtmAccept j (s ++ extra) := by
  have hex : ∃ t : ℕ, B.run t (homeAt B.start s) = homeAt B.accept s :=
    (hflip s.length s rfl).mpr h
  obtain ⟨t, ht⟩ := hex
  have hex' : ∃ t : ℕ, B.run t (homeAt B.start (s ++ extra)) = homeAt B.accept (s ++ extra) :=
    ⟨t, home_reach_extension B hs ht⟩
  exact (hflip (s ++ extra).length (s ++ extra) rfl).mp hex'

/-- 正面写法：`FlipAccept` 迫使 `OtmAccept` **前缀封闭**（逆否）。 -/
theorem flipAccept_otmAccept_prefix_closed (B : TM Qb (Option Bool)) (j : ℕ)
    (hflip : FlipAccept B j) {s extra : List Bool} (hs : s ≠ [])
    (h : OtmAccept j (s ++ extra)) : OtmAccept j s := by
  by_contra hns
  exact flipAccept_not_otmAccept_extension B j hflip hs hns h

end Flip

/-! ## §8 结论：宽度 + 同步引理**否不掉** `hflip` 形状（两个方向的机器见证）

T22 §4 拟证 `FlipAccept B j → ∀ s, OtmAccept j s`。本节的第二个分支说明它是**假的**：
`OtmAccept j` 恒真时，一台「永不接受」的机也满足 `FlipAccept`。
（第一个分支是 `FlipAcceptSat.flipAccept_satisfiable`：恒假时「立刻接受」机。）
所以「`homeAt` 逐字返回」**不是**被宽度守恒排除的形状；它真正强制的只是上面那个
单向封闭性（§7）。要否掉 `hflip` 只能另找出路（如 `OtmAccept` 的非封闭性实例）。 -/

/-- 永不接受的机：状态恒 `0`（`start`），带子不动；`accept = 1`（永远到不了）。 -/
def neverTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ a => (0, a, Dir.stay)

/-- 一步不动（`neverTM` 在 `homeAt start` 上是驻点）。 -/
theorem neverTM_step (s : List Bool) :
    neverTM.step (homeAt neverTM.start s) = homeAt neverTM.start s := by
  have hnh : ¬ neverTM.halted (homeAt neverTM.start s) := by
    cases s <;> simp [TM.halted, neverTM, homeAt, EnumLoop.homeT, PvsNP.Count.pack]
  unfold TM.step
  rw [if_neg hnh]
  cases s <;> rfl

/-- `neverTM` 不动格局（`run` 的任何步都一样）。 -/
theorem neverTM_run (s : List Bool) : ∀ t : ℕ,
    neverTM.run t (homeAt neverTM.start s) = homeAt neverTM.start s := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show neverTM.run t (neverTM.step (homeAt neverTM.start s)) = homeAt neverTM.start s
    rw [neverTM_step s]
    exact ih

/-- `neverTM` 永远到不了 `accept` 状态。 -/
theorem neverTM_never_accept (s : List Bool) (t : ℕ) :
    neverTM.run t (homeAt neverTM.start s) ≠ homeAt neverTM.accept s := by
  rw [neverTM_run s t]
  intro h
  have h1 : (homeAt neverTM.start s).state = neverTM.start := by cases s <;> rfl
  have h2 : (homeAt neverTM.accept s).state = neverTM.accept := by cases s <;> rfl
  have := congrArg Cfg.state h
  rw [h1, h2] at this
  exact absurd this (by decide)

/-- 立刻接受的机：读第一格就跳 `accept`（写回同符号、不动头）。 -/
def eagerTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun _ a => (1, a, Dir.stay)

/-- `eagerTM` 一步就到出口。 -/
theorem eagerTM_reach (s : List Bool) :
    eagerTM.run 1 (homeAt eagerTM.start s) = homeAt eagerTM.accept s := by
  have hnh : ¬ eagerTM.halted (homeAt eagerTM.start s) := by
    cases s <;> simp [TM.halted, eagerTM, homeAt, EnumLoop.homeT, PvsNP.Count.pack]
  show eagerTM.step (homeAt eagerTM.start s) = homeAt eagerTM.accept s
  unfold TM.step
  rw [if_neg hnh]
  cases s <;> rfl

/-- `永不接受` 机满足 `FlipAccept`（只要 `OtmAccept j` 恒真）。 -/
theorem flipAccept_neverTM (j : ℕ) (h : ∀ s, OtmAccept j s) : FlipAccept neverTM j := by
  intro m s _
  have htr : OtmAccept j s := h s
  simp only [htr, not_true]
  rw [iff_false]
  rintro ⟨t, ht⟩
  exact neverTM_never_accept s t ht

/-- `立刻接受` 机满足 `FlipAccept`（只要 `OtmAccept j` 恒假）。 -/
theorem flipAccept_eagerTM (j : ℕ) (h : ∀ s, ¬ OtmAccept j s) : FlipAccept eagerTM j := by
  intro m s _
  have hfa : ¬ OtmAccept j s := h s
  simp only [hfa, not_false_eq_true]
  rw [iff_true]
  exact ⟨1, eagerTM_reach s⟩

/-- **`hflip` 形状在「`OtmAccept` 恒真」侧也满足**（`永不接受` 机）⇒ 拟证方向不成立。 -/
theorem flipAccept_attains_true (j : ℕ) (h : ∀ s, OtmAccept j s) :
    ∃ B : TM (Fin 3) (Option Bool), FlipAccept B j :=
  ⟨neverTM, flipAccept_neverTM j h⟩

/-- **`hflip` 形状在「`OtmAccept` 恒假」侧满足**（`立刻接受` 机）。 -/
theorem flipAccept_attains_false (j : ℕ) (h : ∀ s, ¬ OtmAccept j s) :
    ∃ B : TM (Fin 3) (Option Bool), FlipAccept B j :=
  ⟨eagerTM, flipAccept_eagerTM j h⟩

/-- **总结论**：`FlipAccept` 的 `homeAt` 形状在 `OtmAccept` 两端都有机器见证
（恒假：`立刻接受` 机；恒真：`永不接受` 机）⇒ 它不是被宽度/同步引理否掉的形状。 -/
theorem hflip_shape_not_refuted :
    (∀ j : ℕ, (∀ s, ¬ OtmAccept j s) → ∃ B : TM (Fin 3) (Option Bool), FlipAccept B j) ∧
      (∀ j : ℕ, (∀ s, OtmAccept j s) → ∃ B : TM (Fin 3) (Option Bool), FlipAccept B j) :=
  ⟨flipAccept_attains_false, flipAccept_attains_true⟩

/-! ## §9 直接把 T22 §4 的拟证**否掉**（用 T19 的真实编号 `jReject`）

`FlipAcceptSat.jReject` 是「一律拒绝」的编号（`OtmAccept jReject ≡ False`）。
取 `eagerTM`（读一格就进 accept）：它满足 `FlipAccept eagerTM jReject`，
而 `OtmAccept jReject []` 是假 ⇒ 拟证的 `FlipAccept B j → ∀ s, OtmAccept j s`
**在实际编号上假**。 -/

/-- **T22 §4 拟证方向为假**：`FlipAccept B jReject` 不强迫 `∀ s, OtmAccept jReject s`。 -/
theorem flipAccept_does_not_force_all :
    ¬ (∀ (Q : Type) (_ : DecidableEq Q) (B : TM Q (Option Bool)),
        FlipAccept B PvsNP.FlipAcceptSat.jReject →
          ∀ s : List Bool, OtmAccept PvsNP.FlipAcceptSat.jReject s) := by
  intro h
  have hall : ∀ s : List Bool, OtmAccept PvsNP.FlipAcceptSat.jReject s :=
    h (Fin 3) inferInstance eagerTM
      (flipAccept_eagerTM _ PvsNP.FlipAcceptSat.not_otmAccept_jReject)
  exact PvsNP.FlipAcceptSat.not_otmAccept_jReject [] (hall [])

end SyncLemma
end PvsNP

#print axioms PvsNP.SyncLemma.Cfg.cellR_append_of_lt
#print axioms PvsNP.SyncLemma.Cfg.cellR_append_add
#print axioms PvsNP.SyncLemma.halted_congr
#print axioms PvsNP.SyncLemma.step_ahead
#print axioms PvsNP.SyncLemma.run_ahead
#print axioms PvsNP.SyncLemma.homeAt_append
#print axioms PvsNP.SyncLemma.homeAt_ahead
#print axioms PvsNP.SyncLemma.sync_prefix
#print axioms PvsNP.SyncLemma.eq_homeAt_of_ahead
#print axioms PvsNP.SyncLemma.home_reach_extension
#print axioms PvsNP.SyncLemma.flipAccept_not_otmAccept_extension
#print axioms PvsNP.SyncLemma.flipAccept_otmAccept_prefix_closed
#print axioms PvsNP.SyncLemma.neverTM_step
#print axioms PvsNP.SyncLemma.neverTM_run
#print axioms PvsNP.SyncLemma.neverTM_never_accept
#print axioms PvsNP.SyncLemma.eagerTM_reach
#print axioms PvsNP.SyncLemma.flipAccept_eagerTM
#print axioms PvsNP.SyncLemma.flipAccept_neverTM
#print axioms PvsNP.SyncLemma.flipAccept_attains_false
#print axioms PvsNP.SyncLemma.flipAccept_attains_true
#print axioms PvsNP.SyncLemma.hflip_shape_not_refuted
#print axioms PvsNP.SyncLemma.flipAccept_does_not_force_all
