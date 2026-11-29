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

/-! ## §3 真机器 `walkTM`：读满整个输入，回来时右端多一格空白

状态：`rs f`（右走，`f` = 「见过 `true` 没有」）、`ls f`（左走）、`yes`/`no`（停机）。
轨迹（`s = [b₀,…,b_{n-1}]`，`n ≥ 1`）：

1. 右走 `n` 步，停在右端空白（带子内容不变，只多踩一格空白）；
2. 左走回到最左空白（`n+1` 步），再一步**迈回最低位**并进 `yes`/`no`。

终点格局 = `⟨verdict, [none], some b₀, pack rest ++ [none]⟩` —— 正是放松回位形态
（右端**恰**多一格空白）。判决 `verdict` 依赖整个输入（`anyT s`），所以它对「延长」
**不**不变：T33 的矛盾在放松接口下解开。 -/

/-- 机器状态。 -/
inductive WSt
  | rs (f : Bool)
  | ls (f : Bool)
  | yes
  | no
deriving DecidableEq, Repr

/-- 「见过 `true` 没有」。 -/
def anyT : List Bool → Bool
  | [] => false
  | b :: t => b || anyT t

/-- 单步（状态里带「见过 true」的标记）。 -/
def wDelta (q : WSt) (a : Option Bool) : WSt × Option Bool × Dir :=
  match q, a with
  | WSt.rs f, some b => (WSt.rs (f || b), some b, Dir.right)
  | WSt.rs f, none => (WSt.ls f, none, Dir.left)
  | WSt.ls f, some b => (WSt.ls f, some b, Dir.left)
  | WSt.ls f, none => (if f then WSt.yes else WSt.no, none, Dir.right)
  | WSt.yes, a => (WSt.yes, a, Dir.stay)
  | WSt.no, a => (WSt.no, a, Dir.stay)

/-- **`walkTM`**：读满输入 → 走回最左 → 迈回原位并出答案。 -/
def walkTM : TM WSt (Option Bool) where
  start := WSt.rs false
  accept := WSt.yes
  reject := WSt.no
  blank := none
  inp := some
  δ := wDelta

theorem walkTM_start : walkTM.start = WSt.rs false := rfl

/-! ### §3.1 未停机态 + 单步 -/

theorem not_halted_rs (f : Bool) (L : List (Option Bool)) (a : Option Bool)
    (R : List (Option Bool)) : ¬ walkTM.halted ⟨WSt.rs f, L, a, R⟩ := by
  rintro (h | h) <;> cases h

theorem not_halted_ls (f : Bool) (L : List (Option Bool)) (a : Option Bool)
    (R : List (Option Bool)) : ¬ walkTM.halted ⟨WSt.ls f, L, a, R⟩ := by
  rintro (h | h) <;> cases h

/-- 右走一格（右带非空）。 -/
theorem step_rs_some_cons (f b : Bool) (c : Option Bool) (L R : List (Option Bool)) :
    walkTM.step ⟨WSt.rs f, L, some b, c :: R⟩ = ⟨WSt.rs (f || b), some b :: L, c, R⟩ := by
  have h : ¬ walkTM.halted (⟨WSt.rs f, L, some b, c :: R⟩ : Cfg WSt (Option Bool)) :=
    not_halted_rs f L (some b) (c :: R)
  unfold TM.step
  rw [if_neg h]
  simp [walkTM, wDelta, TM.move]

/-- 右走一格（右带空 ⇒ 走进新空白格）。 -/
theorem step_rs_some_nil (f b : Bool) (L : List (Option Bool)) :
    walkTM.step ⟨WSt.rs f, L, some b, []⟩ = ⟨WSt.rs (f || b), some b :: L, none, []⟩ := by
  have h : ¬ walkTM.halted (⟨WSt.rs f, L, some b, []⟩ : Cfg WSt (Option Bool)) :=
    not_halted_rs f L (some b) []
  unfold TM.step
  rw [if_neg h]
  simp [walkTM, wDelta, TM.move]

/-- 右走遇到空白 ⇒ 转左走（且立刻左移一格）。 -/
theorem step_rs_none (f : Bool) (c : Option Bool) (L R : List (Option Bool)) :
    walkTM.step ⟨WSt.rs f, c :: L, none, R⟩ = ⟨WSt.ls f, L, c, none :: R⟩ := by
  have h : ¬ walkTM.halted (⟨WSt.rs f, c :: L, none, R⟩ : Cfg WSt (Option Bool)) :=
    not_halted_rs f (c :: L) none R
  unfold TM.step
  rw [if_neg h]
  simp [walkTM, wDelta, TM.move]

/-- 左走一格（左带有内容）。 -/
theorem step_ls_some_cons (f b : Bool) (c : Option Bool) (L R : List (Option Bool)) :
    walkTM.step ⟨WSt.ls f, c :: L, some b, R⟩ = ⟨WSt.ls f, L, c, some b :: R⟩ := by
  have h : ¬ walkTM.halted (⟨WSt.ls f, c :: L, some b, R⟩ : Cfg WSt (Option Bool)) :=
    not_halted_ls f (c :: L) (some b) R
  unfold TM.step
  rw [if_neg h]
  simp [walkTM, wDelta, TM.move]

/-- 左走越界（左带空）⇒ 头落新空白。 -/
theorem step_ls_some_nil (f b : Bool) (R : List (Option Bool)) :
    walkTM.step ⟨WSt.ls f, [], some b, R⟩ = ⟨WSt.ls f, [], none, some b :: R⟩ := by
  have h : ¬ walkTM.halted (⟨WSt.ls f, [], some b, R⟩ : Cfg WSt (Option Bool)) :=
    not_halted_ls f [] (some b) R
  unfold TM.step
  rw [if_neg h]
  simp [walkTM, wDelta, TM.move]

/-- 左走遇到空白（= 最左空白）⇒ 迈回一格并出答案。 -/
theorem step_ls_none (f : Bool) (L R : List (Option Bool)) :
    walkTM.step ⟨WSt.ls f, L, none, R⟩
      = (if f then ⟨WSt.yes, none :: L, hdD none R, tlL R⟩
         else ⟨WSt.no, none :: L, hdD none R, tlL R⟩) := by
  have h : ¬ walkTM.halted (⟨WSt.ls f, L, none, R⟩ : Cfg WSt (Option Bool)) :=
    not_halted_ls f L none R
  unfold TM.step
  rw [if_neg h]
  cases R with
  | nil => cases f <;> simp [walkTM, wDelta, TM.move, hdD, tlL]
  | cons c cs => cases f <;> simp [walkTM, wDelta, TM.move, hdD, tlL]

/-! ### §3.2 「在第 `R` 个格子上」的格局助手 -/

def cellAt {Q : Type} (q : Q) (L : List (Option Bool)) (R : List (Option Bool)) : Cfg Q (Option Bool) :=
  ⟨q, L, hdD none R, tlL R⟩

theorem cellAt_nil {Q : Type} (q : Q) (L : List (Option Bool)) :
    cellAt q L [] = ⟨q, L, none, []⟩ := rfl

theorem cellAt_cons {Q : Type} (q : Q) (L : List (Option Bool)) (c : Option Bool)
    (R : List (Option Bool)) : cellAt q L (c :: R) = ⟨q, L, c, R⟩ := rfl

/-- 右走一格（统一形态）。 -/
theorem step_rs_some (f b : Bool) (L R : List (Option Bool)) :
    walkTM.step ⟨WSt.rs f, L, some b, R⟩ = cellAt (WSt.rs (f || b)) (some b :: L) R := by
  cases R with
  | nil => rw [cellAt_nil, step_rs_some_nil]
  | cons c cs => rw [cellAt_cons, step_rs_some_cons]

/-! ### §3.3 两个走阶段 -/

/-- **右走阶段**：`|xs|` 步后停在右端空白，左带累积 `(pack xs).reverse ++ L`。 -/
theorem run_rs (f : Bool) (L : List (Option Bool)) (xs : List Bool) :
    walkTM.run xs.length (cellAt (WSt.rs f) L (pack xs))
      = cellAt (WSt.rs (f || anyT xs)) ((pack xs).reverse ++ L) [] := by
  induction xs generalizing f L with
  | nil => simp [anyT, cellAt, hdD, tlL, TM.run]
  | cons x xs ih =>
    rw [pack_cons, cellAt_cons]
    show walkTM.run (xs.length + 1) (⟨WSt.rs f, L, some x, pack xs⟩ : Cfg WSt (Option Bool)) = _
    rw [show walkTM.run (xs.length + 1) ⟨WSt.rs f, L, some x, pack xs⟩
          = walkTM.run xs.length (walkTM.step ⟨WSt.rs f, L, some x, pack xs⟩) from rfl]
    rw [step_rs_some, ih]
    rw [cellAt_nil]
    simp [anyT, pack, cellAt, hdD, tlL, Bool.or_assoc, List.reverse_cons, List.append_assoc]

/-- 小件：`hdD` 与末尾追加。 -/
theorem hdD_append_single {α : Type} (d x : α) (L : List α) :
    hdD d (L ++ [x]) = hdD x L := by
  cases L with
  | nil => rfl
  | cons a as => rfl

/-- 小件：`tlL` 与两格末尾追加。 -/
theorem tlL_snoc_two {α : Type} (L : List α) (x y : α) :
    tlL (L ++ [x, y]) = tlL (L ++ [x]) ++ [y] := by
  cases L with
  | nil => rfl
  | cons a as => simp [tlL, List.append_assoc]

/-- 小件：`tlL` 与「左结合的两格末尾追加」。 -/
theorem tlL_snoc_two' {α : Type} (L : List α) (x y : α) :
    tlL ((L ++ [x]) ++ [y]) = tlL (L ++ [x]) ++ [y] := by
  cases L with
  | nil => rfl
  | cons a as => simp [tlL, List.append_assoc]

/-- 小件：非空 `L` 的 `tlL` 与末尾追加。 -/
theorem tlL_append_single {α : Type} (L : List α) (x : α) (h : L ≠ []) :
    tlL (L ++ [x]) = tlL L ++ [x] := by
  cases L with
  | nil => exact absurd rfl h
  | cons a as => rfl

/-- **左走阶段**：`⟨ls f, M ++ [none], some b, R⟩` 走 `|M|+2` 步后迈回原位并出答案。 -/
theorem run_ls1 (M : List (Option Bool)) : (∀ c ∈ M, c ≠ none) →
    ∀ (f : Bool) (b : Bool) (R : List (Option Bool)),
      walkTM.run (M.length + 2) ⟨WSt.ls f, M ++ [none], some b, R⟩
        = ⟨(if f then WSt.yes else WSt.no), [none], hdD (some b) M.reverse,
            tlL (M.reverse ++ [some b]) ++ R⟩ := by
  induction M with
  | nil =>
    intro _ f b R
    show walkTM.run 2 (⟨WSt.ls f, [none], some b, R⟩ : Cfg WSt (Option Bool)) = _
    rw [show walkTM.run 2 ⟨WSt.ls f, [none], some b, R⟩
          = walkTM.step (walkTM.step ⟨WSt.ls f, [none], some b, R⟩) from rfl]
    rw [step_ls_some_cons, step_ls_none]
    cases f <;> rfl
  | cons c t ih =>
    intro hM f b R
    cases c with
    | none => exact absurd (hM none List.mem_cons_self) (by simp)
    | some c0 =>
      have hMt : ∀ d ∈ t, d ≠ none := fun d hd => hM d (List.mem_cons_of_mem (some c0) hd)
      show walkTM.run ((t.length + 1) + 2) ⟨WSt.ls f, (some c0 :: t) ++ [none], some b, R⟩ = _
      rw [show (some c0 :: t) ++ [none] = some c0 :: (t ++ [none]) from rfl]
      rw [show walkTM.run ((t.length + 1) + 2) ⟨WSt.ls f, some c0 :: (t ++ [none]), some b, R⟩
            = walkTM.run ((t.length + 1) + 1)
                (walkTM.step ⟨WSt.ls f, some c0 :: (t ++ [none]), some b, R⟩) from rfl]
      rw [step_ls_some_cons, ih hMt f c0 (some b :: R)]
      rw [List.reverse_cons]
      rw [hdD_append_single (some b) (some c0) t.reverse]
      rw [tlL_snoc_two' t.reverse (some c0) (some b)]
      simp [List.append_assoc]

/-- **右端空白 → 迈回原位**（含「转左走」那一步）。 -/
theorem run_ls2 (f : Bool) (M : List (Option Bool)) (hM : ∀ c ∈ M, c ≠ none) (hne : M ≠ [])
    (R : List (Option Bool)) :
    walkTM.run (M.length + 2) ⟨WSt.rs f, M ++ [none], none, R⟩
      = ⟨(if f then WSt.yes else WSt.no), [none], hdD none M.reverse,
          tlL (M.reverse ++ [none]) ++ R⟩ := by
  cases M with
  | nil => exact absurd rfl hne
  | cons c t =>
    have hMt : ∀ d ∈ t, d ≠ none := fun d hd => hM d (List.mem_cons_of_mem c hd)
    cases c with
    | none => exact absurd (hM none List.mem_cons_self) (by simp)
    | some c0 =>
      show walkTM.run ((t.length + 1) + 2) ⟨WSt.rs f, (some c0 :: t) ++ [none], none, R⟩ = _
      rw [show (some c0 :: t) ++ [none] = some c0 :: (t ++ [none]) from rfl]
      rw [show walkTM.run ((t.length + 1) + 2) ⟨WSt.rs f, some c0 :: (t ++ [none]), none, R⟩
            = walkTM.run ((t.length + 1) + 1)
                (walkTM.step ⟨WSt.rs f, some c0 :: (t ++ [none]), none, R⟩) from rfl]
      rw [step_rs_none, run_ls1 t hMt f c0 (none :: R)]
      rw [List.reverse_cons]
      rw [hdD_append_single none (some c0) t.reverse]
      rw [tlL_snoc_two' t.reverse (some c0) none]
      simp [List.append_assoc]

/-! ### §3.4 终点格局 -/

theorem allSome_pack_rev (ys : List Bool) : ∀ c ∈ (pack ys).reverse, c ≠ none := by
  intro c hc
  have hc' : c ∈ pack ys := List.mem_reverse.mp hc
  rw [pack] at hc'
  obtain ⟨b, -, hb⟩ := List.mem_map.mp hc'
  rw [← hb]
  simp

theorem pack_rev_ne_nil {s : List Bool} (hs : s ≠ []) : (pack s).reverse ≠ [] := by
  intro h
  have h1 : (pack s).reverse.length = 0 := by rw [h]; rfl
  rw [List.length_reverse] at h1
  cases s with
  | nil => exact absurd rfl hs
  | cons b bs => simp [pack] at h1

/-- **终点格局**（`s` 非空）：`2|s|+2` 步后停在「`homeAt` 形态 + 右端一格空白」。 -/
theorem walkTM_run_home_nonempty (b0 : Bool) (rest : List Bool) :
    walkTM.run (2 * (b0 :: rest).length + 2) (EnumLoop.homeAt walkTM.start (b0 :: rest))
      = ⟨(if anyT (b0 :: rest) then WSt.yes else WSt.no), [none], hdD none (pack (b0 :: rest)),
          tlL (pack (b0 :: rest)) ++ [none]⟩ := by
  show walkTM.run (2 * (b0 :: rest).length + 2) (cellAt (WSt.rs false) [none] (pack (b0 :: rest))) = _
  rw [show 2 * (b0 :: rest).length + 2 = (b0 :: rest).length + ((b0 :: rest).length + 2) from by omega]
  rw [TM.run_add, run_rs]
  have hlen : (pack (b0 :: rest)).reverse.length = (b0 :: rest).length := by
    rw [List.length_reverse]; simp [pack]
  rw [← hlen]
  rw [show cellAt (WSt.rs (false || anyT (b0 :: rest))) ((pack (b0 :: rest)).reverse ++ [none]) []
        = ⟨WSt.rs (anyT (b0 :: rest)), (pack (b0 :: rest)).reverse ++ [none], none, []⟩ from by
    rw [show (false || anyT (b0 :: rest)) = anyT (b0 :: rest) from by simp]
    rfl]
  rw [run_ls2 (anyT (b0 :: rest)) ((pack (b0 :: rest)).reverse)
    (allSome_pack_rev (b0 :: rest)) (pack_rev_ne_nil (by simp)) []]
  rw [List.reverse_reverse]
  rw [tlL_append_single (pack (b0 :: rest)) none (by simp [pack])]
  simp

/-- 空输入：3 步（右走看到的就是空白）到 `no`，带子逐字回 `homeAt`。 -/
theorem walkTM_run_home_nil :
    walkTM.run 2 (EnumLoop.homeAt walkTM.start ([] : List Bool))
      = ⟨WSt.no, [none], none, []⟩ := by
  show walkTM.run 2 (⟨WSt.rs false, [none], none, []⟩ : Cfg WSt (Option Bool)) = _
  rw [show walkTM.run 2 ⟨WSt.rs false, [none], none, []⟩
        = walkTM.step (walkTM.step ⟨WSt.rs false, [none], none, []⟩) from rfl]
  rw [show (⟨WSt.rs false, [none], none, ([] : List (Option Bool))⟩ : Cfg WSt (Option Bool))
        = ⟨WSt.rs false, none :: [], none, []⟩ from rfl]
  rw [step_rs_none, step_ls_none]
  rfl

/-- **`walkTM` 满足放松接口**（所有长度 `m`，界 `2m+4`）。 -/
theorem walkTM_clean (m : ℕ) : CleanHaltsB' walkTM m (2 * m + 4) := by
  intro bs hlen
  subst hlen
  cases bs with
  | nil =>
    refine ⟨2, by omega, ?_⟩
    rw [walkTM_run_home_nil]
    exact Or.inr ⟨rfl, rfl, rfl, Or.inl rfl⟩
  | cons b0 rest =>
    refine ⟨2 * (b0 :: rest).length + 2, by omega, ?_⟩
    rw [walkTM_run_home_nonempty b0 rest]
    cases hAny : anyT (b0 :: rest) with
    | true => exact Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩
    | false => exact Or.inr ⟨rfl, rfl, rfl, Or.inr rfl⟩

/-! ### §3.5 判决依赖整个输入 ⇒ 放松后 `hS` 不再强加延长不变 -/

/-- **`∃t` 停在 `reject` ⟺ `anyT s = false`**（放松接口下的 `hS` 形状）。 -/
theorem walkTM_reject_iff (s : List Bool) :
    (∃ t : ℕ, (walkTM.run t (EnumLoop.homeAt walkTM.start s)).state = walkTM.reject)
      ↔ anyT s = false := by
  constructor
  · rintro ⟨t, ht⟩
    cases s with
    | nil => rfl
    | cons b0 rest =>
      have hT := walkTM_run_home_nonempty b0 rest
      have hhalt : walkTM.halted (walkTM.run (2 * (b0 :: rest).length + 2)
          (EnumLoop.homeAt walkTM.start (b0 :: rest))) := by
        rw [hT]
        cases anyT (b0 :: rest)
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases le_total t (2 * (b0 :: rest).length + 2) with hle | hle
      · -- `t ≤ T`：从 `t` 冻结到 `T`
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        have hfix : walkTM.run (2 * (b0 :: rest).length + 2)
            (EnumLoop.homeAt walkTM.start (b0 :: rest))
            = walkTM.run t (EnumLoop.homeAt walkTM.start (b0 :: rest)) := by
          rw [hk, TM.run_add]
          exact TM.run_of_halted walkTM (Or.inr ht) k
        have hstate : (walkTM.run t (EnumLoop.homeAt walkTM.start (b0 :: rest))).state
            = (if anyT (b0 :: rest) then WSt.yes else WSt.no) :=
          congrArg Cfg.state (hfix.symm.trans hT)
        rw [ht] at hstate
        cases hAny : anyT (b0 :: rest) with
        | false => rfl
        | true =>
          rw [hAny] at hstate
          exact absurd hstate (fun h => by cases h)
      · -- `T ≤ t`：从 `T` 冻结到 `t`
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
        have hfix : walkTM.run t (EnumLoop.homeAt walkTM.start (b0 :: rest))
            = walkTM.run (2 * (b0 :: rest).length + 2)
                (EnumLoop.homeAt walkTM.start (b0 :: rest)) := by
          rw [hk, TM.run_add]
          exact TM.run_of_halted walkTM hhalt k
        have hstate : (walkTM.run t (EnumLoop.homeAt walkTM.start (b0 :: rest))).state
            = (if anyT (b0 :: rest) then WSt.yes else WSt.no) :=
          congrArg Cfg.state (hfix.trans hT)
        rw [ht] at hstate
        cases hAny : anyT (b0 :: rest) with
        | false => rfl
        | true =>
          rw [hAny] at hstate
          exact absurd hstate (fun h => by cases h)
  · intro hany
    cases s with
    | nil => exact ⟨2, by rw [walkTM_run_home_nil]; rfl⟩
    | cons b0 rest =>
      refine ⟨2 * (b0 :: rest).length + 2, ?_⟩
      rw [walkTM_run_home_nonempty b0 rest, hany]
      rfl

/-- **放松后不再强加延长不变**：`walkTM` 满足放松接口，`hS` 形状成立，
但判决 `anyT` 对延长**不**不变（`[false]` 与 `[false,true]` 判决不同）。
T33 `hS_forces_ext_invariance` 在放松接口下的对照。 -/
theorem relaxed_clean_full_reader :
    (∀ m : ℕ, CleanHaltsB' walkTM m (2 * m + 4)) ∧
    (∀ s : List Bool,
      ((∃ t : ℕ, (walkTM.run t (EnumLoop.homeAt walkTM.start s)).state = walkTM.reject)
        ↔ anyT s = false)) ∧
    ¬ (∀ (s : List Bool), s ≠ [] → ∀ e : List Bool, (anyT s = false ↔ anyT (s ++ e) = false)) := by
  refine ⟨walkTM_clean, walkTM_reject_iff, ?_⟩
  intro h
  have hw := h [false] (by simp) [true]
  simp [anyT] at hw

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
#print axioms PvsNP.RelaxedClean.run_rs
#print axioms PvsNP.RelaxedClean.run_ls1
#print axioms PvsNP.RelaxedClean.run_ls2
#print axioms PvsNP.RelaxedClean.walkTM_run_home_nonempty
#print axioms PvsNP.RelaxedClean.walkTM_clean
#print axioms PvsNP.RelaxedClean.walkTM_reject_iff
#print axioms PvsNP.RelaxedClean.relaxed_clean_full_reader
