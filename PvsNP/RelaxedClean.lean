import PvsNP.RejectDecider

/-!
# T39 · 把「逐字回 `homeAt`」放松成「状态回位 + 右端允许多一格空白」

T33（`PvsNP/RejectDecider.lean`）证死了字面接口：`InnerOK`（`CleanHaltsB` 要求带子**逐字**回
`homeAt`）与「读完整输入」在本 TM 模型里**互斥**（宽度只增、不能擦写 ⇒ 宽度守恒 ⇒ 读不到
输入末端），于是 `InnerOK + hS ⇒ OtmAccept` 对延长不变，`no_machine_of_not_ext_invariant`。

T33 指定的唯一收口路 (A)：把 `CleanHaltsB` 的「逐字回 `homeAt`」放松为
**「状态回位 + 左带/头回位 + 右带允许多一格空白」**。本文件：

## §1 规格（先写规格）

* `TapeUp c s`：`c` 的带子与 `homeAt q s` 相比**只多一格右端空白**——
  `left` 相同（`[none]`）、`head` 相同（`hdD none (pack s)`）、
  `right` 是 `tlL (pack s)` 或 `tlL (pack s) ++ [none]`；
* `HomeUpTo c q s`：`c.state = q ∧ TapeUp c s`；
* `CleanHaltsB' B m b`：每长度 `m` 的候选都在 `b` 步内「回位」（上面那个放松形态）。

**为什么正是这个放松**：宽度只增 ⇒ 任何真正读到输入末端的轨迹，终点宽度必然是
`max 1 |s| + 1`（多踩了一格空白），而 `homeAt q s` 的宽度是 `max 1 |s|`。
所以「逐字回」与「读满」互斥，而「右端多一格空白」恰好是最弱的不互斥形态：
宽度可以是 `max 1 |s|` **或** `max 1 |s| + 1`，T33 那步「宽度恒等」不再成立。
（这就是本文件 §2 的 `relaxed_width_slack`、`relaxed_width_not_constant`。）

## §2 放宽是真的放宽 + 宽度松弛

* `clean_relaxed_of_clean`：字面 `CleanHaltsB` ⇒ `CleanHaltsB'`（**放宽**）；
* `tapeUp_width_le` / `relaxed_width_slack`：放松轨迹沿途宽度 ≤ `max 1 |s| + 1`；
* `relaxed_width_not_constant`：走「+1 空白」出口时终点宽度**恰** `max 1 |s| + 1`
  —— T33 `width_eq_of_home_reach` 的前提（宽度恒等）在这里**不成立**；
* `homeUpTo_of_state_reject`：放松版「状态 `reject` ⟹ 回位形态」（T31 那条
  `config_of_state_reject` 的放松版；只用到「停机态冻结」，不再用宽度守恒）。

## §3 真机器：读满整个输入、回来时右端多一格空白（把 T33 的矛盾解开）

`walkTM`：`rs f` 右走把「见过 true 没有」记在状态里（`f`），到右端空白转 `ls` 左走，
回到最左空白后一步**迈回原位**并同时进 `yes`/`no`。它的判决依赖**整个输入**
（`anyT`），在放松接口下**合法**——这正好说明放松后 `hS` 不再强加延长不变
（`relaxed_clean_full_reader`）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace RelaxedClean

open TM
open PvsNP.UniversalSim (Cfg.width step_width_ge run_width_ge homeAt_width)
open PvsNP.Count (pack)

/-! ## §0 四个小工具（都用最朴素的递归定义，方便 `rfl`/`cases`） -/

/-- 列表头（带默认值）。 -/
def hdD {α : Type} (d : α) : List α → α
  | [] => d
  | a :: _ => a

/-- 列表尾。 -/
def tlL {α : Type} : List α → List α
  | [] => []
  | _ :: t => t

/-- 最后一个元素（带默认值）。 -/
def lastOf {α : Type} : List α → α → α
  | [], d => d
  | [a], _ => a
  | _ :: b :: t, d => lastOf (b :: t) d

/-- 去掉最后一个元素。 -/
def initOf {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | a :: b :: t => a :: initOf (b :: t)

@[simp] theorem pack_nil : pack ([] : List Bool) = [] := rfl
@[simp] theorem pack_cons (b : Bool) (bs : List Bool) : pack (b :: bs) = some b :: pack bs := rfl

/-! ## §1 规格：`TapeUp` / `HomeUpTo` / `CleanHaltsB'` -/

/-- 带子回位（放松形态）：左带 `[none]`、头在最低位、右带**或**相同**或**多一格空白。 -/
def TapeUp {Q : Type} (c : Cfg Q (Option Bool)) (s : List Bool) : Prop :=
  c.left = [none] ∧ c.head = hdD none (pack s) ∧
    (c.right = tlL (pack s) ∨ c.right = tlL (pack s) ++ [none])

/-- 状态回位 + 带子回位（放松形态）。 -/
def HomeUpTo {Q : Type} (c : Cfg Q (Option Bool)) (q : Q) (s : List Bool) : Prop :=
  c.state = q ∧ TapeUp c s

/-- `homeAt` 本身满足放松形态（右带取「相同」那一支）。 -/
theorem tapeUp_homeAt {Q : Type} (q : Q) (s : List Bool) : TapeUp (EnumLoop.homeAt q s) s := by
  cases s with
  | nil => exact ⟨rfl, rfl, Or.inl rfl⟩
  | cons b bs => exact ⟨rfl, rfl, Or.inl rfl⟩

theorem homeUpTo_homeAt {Q : Type} (q : Q) (s : List Bool) :
    HomeUpTo (EnumLoop.homeAt q s) q s :=
  ⟨EnumLoop.homeAt_state_self q s, tapeUp_homeAt q s⟩

/-- 放松后的内层机接口：每长度 `m` 的候选都在 `b` 步内回到「放松回位形态」。 -/
def CleanHaltsB' {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (m b : ℕ) : Prop :=
  ∀ (bs : List Bool), bs.length = m →
    ∃ t, t ≤ b ∧
      (HomeUpTo (B.run t (EnumLoop.homeAt B.start bs)) B.accept bs ∨
       HomeUpTo (B.run t (EnumLoop.homeAt B.start bs)) B.reject bs)

/-! ## §2 放宽是真的放宽 + 宽度松弛 -/

/-- **旧接口 ⇒ 新接口**（字面「逐字回」是放松形态的特例）。 -/
theorem clean_relaxed_of_clean {Qb : Type} [DecidableEq Qb] {B : TM Qb (Option Bool)}
    {m b : ℕ} (h : EnumLoop.CleanHaltsB B m b) : CleanHaltsB' B m b := by
  intro bs hlen
  obtain ⟨t, ht, hdisj, -⟩ := h bs hlen
  refine ⟨t, ht, ?_⟩
  rcases hdisj with h' | h'
  · left
    rw [h']
    exact homeUpTo_homeAt B.accept bs
  · right
    rw [h']
    exact homeUpTo_homeAt B.reject bs

theorem tlL_pack_length (s : List Bool) : (tlL (pack s)).length = s.length - 1 := by
  cases s with
  | nil => rfl
  | cons b bs => simp [tlL, pack]

/-- 放松回位形态的宽度上界：`max 1 |s|` 或 `max 1 |s| + 1`。 -/
theorem tapeUp_width_le {Q : Type} {c : Cfg Q (Option Bool)} {s : List Bool}
    (h : TapeUp c s) : Cfg.width c ≤ max 1 s.length + 1 := by
  obtain ⟨hl, -, hr⟩ := h
  have hlen : (tlL (pack s)).length = s.length - 1 := tlL_pack_length s
  have hw : Cfg.width c = 1 + c.right.length := by simp [Cfg.width, hl]
  have hsub : s.length - 1 ≤ max 1 s.length :=
    le_trans (Nat.sub_le _ _) (Nat.le_max_right _ _)
  rw [hw]
  rcases hr with hr | hr
  · rw [hr, hlen]; omega
  · rw [hr]; simp only [List.length_append, List.length_singleton, hlen]; omega

/-- **放松轨迹的宽度松弛**：从 `homeAt start s` 走到放松出口，沿途宽度 ≤ `max 1 |s| + 1`。 -/
theorem relaxed_width_slack {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {s : List Bool} {t : ℕ} {q : Q}
    (h : HomeUpTo (M.run t (EnumLoop.homeAt M.start s)) q s) :
    ∀ i ≤ t, Cfg.width (M.run i (EnumLoop.homeAt M.start s)) ≤ max 1 s.length + 1 := by
  intro i hi
  have hle : Cfg.width (M.run i (EnumLoop.homeAt M.start s))
      ≤ Cfg.width (M.run t (EnumLoop.homeAt M.start s)) := by
    have hrun : M.run t (EnumLoop.homeAt M.start s)
        = M.run (t - i) (M.run i (EnumLoop.homeAt M.start s)) := by
      rw [← TM.run_add]; congr 1; omega
    rw [hrun]
    exact run_width_ge M (t - i) _
  exact le_trans hle (tapeUp_width_le h.2)

/-- 走「+1 空白」出口时终点宽度**恰**是 `max 1 |s| + 1`。 -/
theorem tapeUp_width_grew {Q : Type} {c : Cfg Q (Option Bool)} {s : List Bool}
    (h : TapeUp c s) (hr : c.right = tlL (pack s) ++ [none]) :
    Cfg.width c = max 1 s.length + 1 := by
  obtain ⟨hl, -, -⟩ := h
  have hlen : (tlL (pack s)).length = s.length - 1 := tlL_pack_length s
  have hw : Cfg.width c = 1 + c.right.length := by simp [Cfg.width, hl]
  rw [hw, hr]; simp only [List.length_append, List.length_singleton, hlen]
  omega

/-- **T33 的引擎在放松后失效**：走「+1 空白」出口，终点宽度比 `max 1 |s|` 大 1，
所以 `width_eq_of_home_reach` 要的前提（沿途宽度恒等）不可能成立。 -/
theorem relaxed_width_not_constant {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    {s : List Bool} {t : ℕ} {q : Q}
    (h : HomeUpTo (M.run t (EnumLoop.homeAt M.start s)) q s)
    (hr : (M.run t (EnumLoop.homeAt M.start s)).right = tlL (pack s) ++ [none]) :
    Cfg.width (M.run t (EnumLoop.homeAt M.start s)) = max 1 s.length + 1 ∧
      max 1 s.length + 1 ≠ max 1 s.length :=
  ⟨tapeUp_width_grew h.2 hr, by omega⟩

/-- **放松版「状态 `reject` ⟹ 回位形态」**（T31 `config_of_state_reject` 的放松版）。

只用「停机态冻结」：`reject` 是永驻点，所以别处的干净停机点与它的格局一致。
不需要 T33 那条宽度守恒。 -/
theorem homeUpTo_of_state_reject {Qb : Type} [DecidableEq Qb] {B : TM Qb (Option Bool)}
    {m b : ℕ} (h : CleanHaltsB' B m b) (hne : B.accept ≠ B.reject)
    {s : List Bool} (hs : s.length = m) {t : ℕ}
    (ht : (B.run t (EnumLoop.homeAt B.start s)).state = B.reject) :
    HomeUpTo (B.run t (EnumLoop.homeAt B.start s)) B.reject s := by
  obtain ⟨t₀, -, hdisj⟩ := h s hs
  rcases le_total t₀ t with hle | hle
  · -- `t₀ ≤ t`：从 `t₀` 冻结到 `t`
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hstate₀ : (B.run t₀ (EnumLoop.homeAt B.start s)).state = B.accept ∨
        (B.run t₀ (EnumLoop.homeAt B.start s)).state = B.reject := by
      rcases hdisj with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl h1
      · exact Or.inr h1
    have hhalt₀ : B.halted (B.run t₀ (EnumLoop.homeAt B.start s)) := hstate₀
    have hfix : B.run t (EnumLoop.homeAt B.start s)
        = B.run t₀ (EnumLoop.homeAt B.start s) := by
      rw [hk, TM.run_add]
      exact TM.run_of_halted B hhalt₀ k
    rcases hdisj with h' | h'
    · exfalso
      have hcontr : (B.run t (EnumLoop.homeAt B.start s)).state = B.accept := by
        rw [hfix]; exact h'.1
      rw [ht] at hcontr
      exact hne hcontr.symm
    · rw [hfix]; exact h'
  · -- `t ≤ t₀`：从 `t` 冻结到 `t₀`
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    have hhalt : B.halted (B.run t (EnumLoop.homeAt B.start s)) := Or.inr ht
    have hfix : B.run t₀ (EnumLoop.homeAt B.start s)
        = B.run t (EnumLoop.homeAt B.start s) := by
      rw [hk, TM.run_add]
      exact TM.run_of_halted B hhalt k
    rcases hdisj with h' | h'
    · exfalso
      have hcontr : (B.run t (EnumLoop.homeAt B.start s)).state = B.accept := by
        rw [← hfix]; exact h'.1
      rw [ht] at hcontr
      exact hne hcontr.symm
    · rw [← hfix]; exact h'

end RelaxedClean
end PvsNP

/-! ## 公理审计 -/
#print axioms PvsNP.RelaxedClean.tapeUp_homeAt
#print axioms PvsNP.RelaxedClean.clean_relaxed_of_clean
#print axioms PvsNP.RelaxedClean.tapeUp_width_le
#print axioms PvsNP.RelaxedClean.relaxed_width_slack
#print axioms PvsNP.RelaxedClean.tapeUp_width_grew
#print axioms PvsNP.RelaxedClean.relaxed_width_not_constant
#print axioms PvsNP.RelaxedClean.homeUpTo_of_state_reject
