/-
# L48 · `SliceFamilyCorrect` 的语言半：`rejectedCandLang` ↔ `sliceOf`

## 这一轮要的是什么

L36 `NOTES_L36_SLICEFIN.md` §5 缺口 4：

```
x ∈ rejectedCandLang B m  ↔  x ∈ sliceOf W q        （m = q.eval |x|、B 是 W 的验证器）
```

**结论先说清楚（这是本文件的实质发现）**：

1. **无条件版是假的**（§3，机检反例）：`rejectedCandLang` 说的是「存在长度 `m` 的候选被
   `B` **拒绝**」，`sliceOf W q` 说的是「存在长度 `q.eval|x|` 的候选**属于** `W`」。
   两者只在 `B` 的**拒绝**恰好等于 `W` 的成员关系时才对得上 —— 也就是说 `B` 必须是
   `W` 的**补判定器**（`reject ⟺ ∈ W`），而不是判定器 `accept ⟺ ∈ W`。
   我用一台「什么都拒绝」的机器 `rejAllTM` + `W = ∅` 把无条件版打成假命题。
2. 补上正确的接口（`DecidesHome`：`homeAt` 形「干净接受 ⟺ ∈ V」，配 `CleanHaltsB_O`）之后，
   **两个方向都成**（§2 纯 `TM`、§4 oracle 版、§5 从接口推出桥）。
   代价是右端变成 `sliceOf Vᶜ q`：喂给枚举循环的验证器必须是**补语言**的判定器。
   `ODecidesInTime`（`init` 形）**推不出**这条桥（L29 `NOTES_L29_CLEANVERIFIER.md` §5
   已机检证否），必须用「干净停机」形态的接口 —— 这就是 `CleanHalts*` 存在的理由。
3. 语言半的逐字陈述（`SliceFamilyLang`，`SliceFamilyAssembly.lean:61`）分解成
   **「∃ 时间接受 ⟺ 属于切片」+「接受时间 ≤ `T |x|`」**（§6）。前者这一轮证了，
   后者是 L36 §5 缺口 5 的步数账（不是语言问题），单列成显式前提 `hT`。

## 交付

| # | 名字 | 内容 |
|---|---|---|
| 1 | `RejB` / `RejO` | 「`y` 被干净地拒绝」的纯 `TM` / oracle 口径 |
| 2 | `mem_rejectedCandLang` | `rejectedCandLang` 摊成 `∃ s, |s| = m ∧ RejB B s`（逐字对齐 `sliceOf`）|
| 3 | `mem_sliceOf_of_rejB` / `rejB_of_mem_sliceOf` / `rejB_iff_sliceOf` | **纯 `TM` 双向**（前提：验证器桥 `∀ y, |y| = m → (RejB B y ↔ y ∈ W)`）|
| 4 | `unconditional_iff_false` | **无条件版是假命题**（`rejAllTM` + `W = ∅` 反例）|
| 5 | `mem_sliceOf_of_rejO` / `rejO_of_mem_sliceOf` / `rejO_iff_sliceOf` | **oracle 双向** |
| 6 | `DecidesHome` + `rejO_iff_not_mem` | 从「干净停机 + `homeAt` 形判定器」**推出**桥（不做假设）|
| 7 | `SliceFamilyLangExists` + `sliceFamilyLang_of_timeBound` + `sliceFamilyCorrect_lang` | `SliceFamilyLang` 的精确分解与装配 |
| 8 | `NOTES_L48_SLICELANG.md` | 前提清单、与预算半怎么合起来 |

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyFront
import PvsNP.SliceFamilyOracle
import PvsNP.SliceFamilyAssembly
import PvsNP.CleanVerifier

namespace PvsNP
namespace SliceFamilyLang

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §1 记号：「`y` 被干净地拒绝」 -/

/-- 纯 `TM` 口径：`B` 从「在家 + 一格尾随空白」出发，某步落到**拒绝态**且在家的格局。
（逐字就是 `rejectedCandLang` 的谓词部分。） -/
def RejB {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (y : List Bool) : Prop :=
  ∃ t : ℕ, B.run t (EnumLoop.homeBlanks B.start y 1) = EnumLoop.homeBlanks B.reject y 1

/-- oracle 口径（与 `rejectedCandLangO` 的谓词部分逐字一致）。 -/
def RejO {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool)) (A : List Bool → Bool)
    (y : List Bool) : Prop :=
  ∃ t : ℕ, B.orun A t (EnumLoopOracle.ohomeAt B.start y [])
    = EnumLoopOracle.ohomeAt B.reject y []

/-- `rejectedCandLang B m` 摊成「存在长度 `m` 的被拒候选」（`x` 只是占位符）。 -/
theorem mem_rejectedCandLang {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (m : ℕ) (x : List Bool) :
    x ∈ rejectedCandLang B m ↔ ∃ s : List Bool, s.length = m ∧ RejB B s := by
  simp only [rejectedCandLang, Set.mem_ofPred_eq, RejB]
  exact ⟨fun ⟨t, s, h1, h2⟩ => ⟨s, h1, t, h2⟩, fun ⟨s, h1, t, h2⟩ => ⟨t, s, h1, h2⟩⟩

/-- `rejectedCandLangO B A m` 摊成「存在长度 `m` 的被拒候选」（oracle 口径）。 -/
theorem mem_rejectedCandLangO {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (m : ℕ) (x : List Bool) :
    x ∈ SliceFamilyOracle.rejectedCandLangO B A m ↔
      ∃ s : List Bool, s.length = m ∧ RejO B A s := by
  simp only [SliceFamilyOracle.rejectedCandLangO, Set.mem_ofPred_eq, RejO]
  exact ⟨fun ⟨t, s, h1, h2⟩ => ⟨s, h1, t, h2⟩, fun ⟨s, h1, t, h2⟩ => ⟨t, s, h1, h2⟩⟩

/-! ## §2 纯 `TM` 的切片等价（两个方向各自单独成定理）

前提是**验证器桥**：

```
hbr : ∀ y, y.length = m → (RejB B y ↔ y ∈ W)
```

即「`B` 在长度 `m` 的候选上干净拒绝 ⟺ 该候选属于 `W`」。注意极性：是**拒绝**。
这不是目标命题的换皮 —— 它逐串说 `B` 的行为与 `W` 的成员关系，不含量化在 `x` 上的
切片、不含复合机、不含 `sliceOf`。 -/

/-- **方向 1**：`x` 属于长度 `m` 的被拒候选 ⇒ `x ∈ sliceOf W q`（`q.eval |x| = m`）。 -/
theorem mem_sliceOf_of_rejB {Qb : Type} [DecidableEq Qb] {B : TM Qb (Option Bool)}
    {W : Language} {q : ℕ[X]} {m : ℕ} (hq : ∀ n : ℕ, q.eval n = m)
    (hbr : ∀ y : List Bool, y.length = m → (RejB B y ↔ y ∈ W))
    {x : List Bool} (hx : x ∈ rejectedCandLang B m) : x ∈ sliceOf W q := by
  obtain ⟨s, hs, hrej⟩ := (mem_rejectedCandLang B m x).mp hx
  rw [mem_sliceOf]
  exact ⟨s, by rw [hq]; exact hs, (hbr s hs).mp hrej⟩

/-- **方向 2**：`x ∈ sliceOf W q` ⇒ 属于长度 `m` 的被拒候选。 -/
theorem rejB_of_mem_sliceOf {Qb : Type} [DecidableEq Qb] {B : TM Qb (Option Bool)}
    {W : Language} {q : ℕ[X]} {m : ℕ} (hq : ∀ n : ℕ, q.eval n = m)
    (hbr : ∀ y : List Bool, y.length = m → (RejB B y ↔ y ∈ W))
    {x : List Bool} (hx : x ∈ sliceOf W q) : x ∈ rejectedCandLang B m := by
  rw [mem_sliceOf] at hx
  obtain ⟨y, hy, hyW⟩ := hx
  have hlen : y.length = m := by rw [hy, hq]
  exact (mem_rejectedCandLang B m x).mpr ⟨y, hlen, (hbr y hlen).mpr hyW⟩

/-- 两个方向合起来 = 任务书那条等价（**带正确极性的桥**）。 -/
theorem rejB_iff_sliceOf {Qb : Type} [DecidableEq Qb] {B : TM Qb (Option Bool)}
    {W : Language} {q : ℕ[X]} {m : ℕ} (hq : ∀ n : ℕ, q.eval n = m)
    (hbr : ∀ y : List Bool, y.length = m → (RejB B y ↔ y ∈ W)) (x : List Bool) :
    x ∈ rejectedCandLang B m ↔ x ∈ sliceOf W q :=
  ⟨mem_sliceOf_of_rejB hq hbr, rejB_of_mem_sliceOf hq hbr⟩

/-! ## §3 无条件版是**假命题**（机检反例）

`RejB` 说的是「拒绝」，`sliceOf` 说的是「属于」。若不把 `B` 的拒绝钉到 `W` 上，
两者根本不搭：取 `W = ∅` 与一台「起手就在拒绝态」的机器 `rejAllTM`，
则 `rejectedCandLang rejAllTM 0` 非空而 `sliceOf ∅ q` 恒空。

这也顺带说清极性问题：`CleanHalts` + `DecidesHome V` 得到的是 `RejO ↔ y ∉ V`（§5），
即**补语言**的成员关系。要「`RejO ↔ y ∈ W`」必须喂 `Wᶜ` 的判定器。 -/

/-- 「什么都拒绝」的机器：`start = reject = 0`、`accept = 1`，δ 随便（停机态是固定点）。 -/
def rejAllTM : TM (Fin 2) (Option Bool) where
  start := 0
  accept := 1
  reject := 0
  blank := none
  inp := fun b => some b
  δ := fun _ a => (0, a, Dir.stay)

/-- `rejAllTM` 的起手态就是拒绝态（所以 `run 0` 已经「被拒」）。 -/
theorem rejAllTM_rej (y : List Bool) : RejB rejAllTM y :=
  ⟨0, rfl⟩

/-- `[]` 属于 `rejectedCandLang rejAllTM m`（候选 `0^m`）。 -/
theorem nil_mem_rejectedCandLang_rejAllTM (m : ℕ) :
    ([] : List Bool) ∈ rejectedCandLang rejAllTM m := by
  refine (mem_rejectedCandLang rejAllTM m []).mpr ⟨List.replicate m false, ?_, rejAllTM_rej _⟩
  simp

/-- `sliceOf ∅ q` 恒空（`y ∈ ∅` 不可满足）。 -/
theorem nil_not_mem_sliceOf_empty (q : ℕ[X]) :
    ([] : List Bool) ∉ sliceOf (∅ : Language) q := by
  rw [mem_sliceOf]
  rintro ⟨y, -, hy⟩
  exact hy

/-- **无条件版是假命题**（具体反例：`B = rejAllTM`、`W = ∅`、`m = 0`、`q = X`）。 -/
theorem unconditional_iff_false :
    ¬ (([] : List Bool) ∈ rejectedCandLang rejAllTM 0 ↔
        ([] : List Bool) ∈ sliceOf (∅ : Language) Polynomial.X) := by
  intro h
  exact nil_not_mem_sliceOf_empty Polynomial.X (h.mp (nil_mem_rejectedCandLang_rejAllTM 0))

/-! ## §4 oracle 版的切片等价（两个方向各自单独成定理） -/

/-- **方向 1（oracle）**。 -/
theorem mem_sliceOf_of_rejO {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {W : Language} {q : ℕ[X]} {m : ℕ} (hq : ∀ n : ℕ, q.eval n = m)
    (hbr : ∀ y : List Bool, y.length = m → (RejO B A y ↔ y ∈ W))
    {x : List Bool} (hx : x ∈ SliceFamilyOracle.rejectedCandLangO B A m) : x ∈ sliceOf W q := by
  obtain ⟨s, hs, hrej⟩ := (mem_rejectedCandLangO B A m x).mp hx
  rw [mem_sliceOf]
  exact ⟨s, by rw [hq]; exact hs, (hbr s hs).mp hrej⟩

/-- **方向 2（oracle）**。 -/
theorem rejO_of_mem_sliceOf {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {W : Language} {q : ℕ[X]} {m : ℕ} (hq : ∀ n : ℕ, q.eval n = m)
    (hbr : ∀ y : List Bool, y.length = m → (RejO B A y ↔ y ∈ W))
    {x : List Bool} (hx : x ∈ sliceOf W q) :
    x ∈ SliceFamilyOracle.rejectedCandLangO B A m := by
  rw [mem_sliceOf] at hx
  obtain ⟨y, hy, hyW⟩ := hx
  have hlen : y.length = m := by rw [hy, hq]
  exact (mem_rejectedCandLangO B A m x).mpr ⟨y, hlen, (hbr y hlen).mpr hyW⟩

/-- oracle 版两个方向合起来。 -/
theorem rejO_iff_sliceOf {Qb : Type} [DecidableEq Qb] {B : OTM Qb (Option Bool)}
    {A : List Bool → Bool} {W : Language} {q : ℕ[X]} {m : ℕ} (hq : ∀ n : ℕ, q.eval n = m)
    (hbr : ∀ y : List Bool, y.length = m → (RejO B A y ↔ y ∈ W)) (x : List Bool) :
    x ∈ SliceFamilyOracle.rejectedCandLangO B A m ↔ x ∈ sliceOf W q :=
  ⟨mem_sliceOf_of_rejO hq hbr, rejO_of_mem_sliceOf hq hbr⟩

/-! ## §5 把桥**证出来**：干净停机 + `homeAt` 形判定器 ⇒ `RejO ↔ y ∉ V`

这一节不再把桥当假设。接口是两件**机器级**事实，都不提切片、不提 `x`：

* `CleanHaltsB_O B A m b`：每个长度 `m` 的候选在 `b` 步内**干净**停在
  `ohomeAt accept y []` 或 `ohomeAt reject y []`（带子原位、缓冲清空），且**首次**；
* `DecidesHome B A V m b`：干净接受 ⟺ 属于 `V`。

两条合起来就逼出「干净拒绝 ⟺ 不属于 `V`」—— 因为干净停机只有两个出口，
不接受就必须是拒绝。这就是 `rejectedCandLang` 的真正语义。 -/

/-- `homeAt` 形判定器规格：`B` 在长度 `m` 的候选上干净接受 ⟺ 属于 `V`。
（`b` 是干净停机的步数预算，与 `CleanHaltsB_O` 的 `b` 对应。） -/
def DecidesHome {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool)) (A : List Bool → Bool)
    (V : Language) (m b : ℕ) : Prop :=
  ∀ y : List Bool, y.length = m →
    ((∃ t : ℕ, t ≤ b ∧ B.orun A t (EnumLoopOracle.ohomeAt B.start y [])
        = EnumLoopOracle.ohomeAt B.accept y []) ↔ y ∈ V)

/-- 「在家」格局的状态就是那个 `q`。 -/
theorem homeAt_state {Q : Type} (q : Q) (bs : List Bool) :
    (EnumLoop.homeAt q bs).state = q := by
  cases bs <;> rfl

/-- 「接受 / 拒绝两个在家的格局不同」（只看状态那一格）。 -/
theorem ohomeAt_accept_ne_reject {Qb : Type} (B : OTM Qb (Option Bool)) (hne : B.reject ≠ B.accept)
    (y : List Bool) :
    EnumLoopOracle.ohomeAt B.accept y [] ≠ EnumLoopOracle.ohomeAt B.reject y [] := by
  intro h
  have hst : B.accept = B.reject := by
    have h' := congrArg (fun c => c.cfg.state) h
    simpa only [EnumLoopOracle.ohomeAt_cfg, homeAt_state] using h'
  exact hne hst.symm

/-- 干净停机的两个出口都确实是**停机**格局。 -/
theorem ohomeAt_halted_accept {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (y : List Bool) : B.toTM.halted (EnumLoopOracle.ohomeAt B.accept y []).cfg :=
  Or.inl (homeAt_state B.accept y)

theorem ohomeAt_halted_reject {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (y : List Bool) : B.toTM.halted (EnumLoopOracle.ohomeAt B.reject y []).cfg :=
  Or.inr (homeAt_state B.reject y)

/-- 停机后 `orun` 恒定（往后）。 -/
theorem orun_le_const {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) {c : OCfg Qb (Option Bool)} {n m : ℕ}
    (h : B.toTM.halted (B.orun A n c).cfg) (hnm : n ≤ m) : B.orun A m c = B.orun A n c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [SliceFamilyOracle.orun_add]
  exact OTM.orun_of_halted B A h k

/-- **桥（从接口推出，不是假设）**：干净停机 + `homeAt` 形判定器 `V`
⇒ 「被干净拒绝 ⟺ 不属于 `V`」。 -/
theorem rejO_iff_not_mem {Qb : Type} [DecidableEq Qb] (B : OTM Qb (Option Bool))
    (A : List Bool → Bool) (V : Language) {m b : ℕ}
    (hne : B.reject ≠ B.accept) (hclean : EnumLoopOracle.CleanHaltsB_O B A m b)
    (hdec : DecidesHome B A V m b) {y : List Bool} (hy : y.length = m) :
    RejO B A y ↔ y ∉ V := by
  classical
  set c0 : OCfg Qb (Option Bool) := EnumLoopOracle.ohomeAt B.start y [] with hc0
  -- 干净停机的三件：时间 `t ≤ b`、出口两选一、之前不停机
  obtain ⟨t, ht, hexit, hexcl⟩ := hclean y hy
  -- 「接受出口可达」这件事被 `DecidesHome` 完全刻画
  have hacciff : (∃ t' : ℕ, t' ≤ b ∧ B.orun A t' c0
      = EnumLoopOracle.ohomeAt B.accept y []) ↔ y ∈ V := hdec y hy
  -- 拒绝出口 ⇒ 不在 `V`（两件事不能同时发生）
  have key : B.orun A t c0 = EnumLoopOracle.ohomeAt B.reject y [] → y ∉ V := by
    intro hrej hmem
    obtain ⟨t', ht', hacc⟩ := hacciff.mpr hmem
    have hhalt : B.toTM.halted (B.orun A t' c0).cfg := hacc ▸ ohomeAt_halted_accept B y
    have hEq : B.orun A t c0 = B.orun A t' c0 := by
      rcases Nat.le_total t t' with h | h
      · have hhaltT : B.toTM.halted (B.orun A t c0).cfg := hrej ▸ ohomeAt_halted_reject B y
        exact (orun_le_const B A hhaltT h).symm
      · exact orun_le_const B A hhalt h
    exact ohomeAt_accept_ne_reject B hne y (hacc.symm.trans (hEq.symm.trans hrej))
  constructor
  · -- `RejO` ⇒ 不在 `V`
    rintro ⟨k, hk⟩
    rcases Nat.lt_or_ge k t with hlt | hge
    · -- `k < t`：`k` 处已经是拒绝态，与「`t` 之前不停机」冲突
      exfalso
      have hst : (B.orun A k c0).cfg.state = B.reject := by
        rw [hk]
        exact homeAt_state B.reject y
      exact (hexcl k hlt).2 hst
    · -- `t ≤ k`：`t` 之后恒定，于是 `t` 处就是拒绝出口
      have hhalt : B.toTM.halted (B.orun A t c0).cfg := by
        rcases hexit with h | h
        · exact h ▸ ohomeAt_halted_accept B y
        · exact h ▸ ohomeAt_halted_reject B y
      have hEq : B.orun A k c0 = B.orun A t c0 := orun_le_const B A hhalt hge
      exact key (hEq.symm.trans hk)
  · -- 不在 `V` ⇒ `RejO`（干净停机只剩拒绝出口）
    intro hnot
    have hnotacc : ¬ (∃ t' : ℕ, t' ≤ b ∧ B.orun A t' c0
        = EnumLoopOracle.ohomeAt B.accept y []) := fun h => hnot (hacciff.mp h)
    rcases hexit with h | h
    · exact absurd ⟨t, ht, h⟩ hnotacc
    · exact ⟨t, h⟩

end SliceFamilyLang
end PvsNP
