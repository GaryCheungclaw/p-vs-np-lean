import PvsNP.SliceFamilyFront
import PvsNP.SpaceSim

/-!
# L56 · `CT` 站的真机：`1^m ↦ entryTape B l m`

`SliceFamilyFront` 把切片链的最后一段留成 `Station` 契约：
`CT : oneEntry m ↦ entryTape B l m`（计数器 `0^m` + 表段 + 归位）。
本文件把它做成一台**真机**（`Option Bool` 字母表、状态数只依赖 `l` 的码）。

## 目标形状

`entryTape B l m` 的内容（`tap` 意义下）是

```
1^m  0  tab  0^m          tab = l.flatMap CodeBits.unary
头在第一个符号上（左文 []）。
```

输入是 `oneEntry m = ⟨[], some false, 1^m ++ [none]⟩`（头在标记 `0`、一元块在右）。

## 机器（三段）

记 `L = |tab| > 0`、带子（`1^k` = `replicate k (some true)`、`0^j` = `replicate j (some false)`）：

1. **相 0**（`ps`, `ph i`, `hq`）：右行过一元块 `1^m` 到远端空白，
   写占位块 `0^L`，再左行回左端、右移一格停在标记 `0` 上（状态 `rw`）。
   此时带子 = `1^m 0 0^L`。
2. **主循环**（第 `k` 轮，`k < m`，带子 = `1^k 0 1^{m-k} 0^L 0^k`，头在标记上）：
   ① `rw`/`ck` 测试标记右邻是否 `1`（否则进末相）；
   ② `rw2` 右行到远端空白、写一个 `0`（第 `k+1` 个计数格）；
   ③ `l0`/`l1` 左行过 `0` 段与 `1` 段回到标记；
   ④ `l1`/`gl` 把标记右挪一格（`0 1 → 1 0`）。
3. **末相**（`fl i`, `hk`）：用 `tab` 逐格覆盖占位块，左行归位到左端、右移一格，
   停机在**接受态**、头在内容第一个符号上。带子 = `1^m 0 tab 0^m`。

步数：`2m² + 2mL + 7m + 4L + 6`（`L = |tab|`）= 相0 `2m+2L+3` + `m` 轮 `2m+2L+4` + 末相 `m+2L+3`；状态数 `2L + 11`（只依赖 `tab`，与 `m` 无关）。
空间：`≤ |out| + 2`（`|out| = 2m + L + 1`）。

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace SliceFamilyCT

open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape entryTape)
open PvsNP.SliceFamilyFront (Station oneEntry)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 0. 记号和带子内容 -/

/-- 表段：码上的固定字 `l.flatMap unary`。 -/
def tabOf (l : List ℕ) : List Bool := l.flatMap PvsNP.CodeBits.unary

/-- 内容：`1^m ++ [0] ++ tab ++ 0^m`（`Bool` 版）。 -/
def ctContent (l : List ℕ) (m : ℕ) : List Bool :=
  List.replicate m true ++ [false] ++ tabOf l ++ List.replicate m false

/-- `n` 个 `1`（`Option Bool`）。 -/
abbrev Ones (n : ℕ) : List (Option Bool) := List.replicate n (some true)

/-- `n` 个 `0`（`Option Bool`）。 -/
abbrev Zeros (n : ℕ) : List (Option Bool) := List.replicate n (some false)

theorem ones_ne_none (n : ℕ) : ∀ x ∈ Ones n, x ≠ none := by
  intro x hx
  obtain ⟨-, rfl⟩ := by simpa [Ones] using hx
  simp

theorem zeros_ne_none (n : ℕ) : ∀ x ∈ Zeros n, x ≠ none := by
  intro x hx
  obtain ⟨-, rfl⟩ := by simpa [Zeros] using hx
  simp

/-- `Bool` 列表 → `Option Bool` 列表（`some` 映射）。 -/
abbrev up : List Bool → List (Option Bool) := List.map some

theorem up_append (a b : List Bool) : up (a ++ b) = up a ++ up b := List.map_append

theorem up_replicate_true (n : ℕ) : up (List.replicate n true) = Ones n := by
  simp [up, Ones]

theorem up_replicate_false (n : ℕ) : up (List.replicate n false) = Zeros n := by
  simp [up, Zeros]

/-- `entryTape` 的内容逐字：`up (ctContent l m)`。 -/
theorem entryTape_content {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    entryTape B l m =
      tap ((PvsNP.EnumChain.chainTM B l.length).init (ctContent l m)) := by
  unfold entryTape ctContent tabOf PvsNP.EnumLoop.encInput
  rfl

/-! ## 1. 状态集（`2L + 11` 个：11 个单态 + `ph`/`fl` 各 `L` 个） -/

/-- `CT` 机的状态。`L = |tab|` 只出现在 `ph`/`fl` 的指标里。 -/
inductive CtSt (L : ℕ) where
  | ps                    -- 相 0：右行过一元块
  | ph (i : Fin L)        -- 相 0：写占位块第 `i` 格
  | hq                    -- 相 0：左行到左端空白
  | rw                    -- 主循环：标记上的测试入口
  | ck                    -- 主循环：看标记右邻（`1` 续，`0` 收）
  | rw2                   -- 主循环：右行到远端空白、写计数格
  | l0                    -- 主循环：左行过 `0` 段
  | l1                    -- 主循环：左行过 `1` 段 / 遇标记后挪第一笔
  | gl                    -- 主循环：标记右挪第二笔
  | fl (i : Fin L)        -- 末相：用 `tab[i]` 覆盖占位
  | hk                    -- 末相：左行到左端空白
  | acc
  | rej
  deriving DecidableEq

/-! ### 状态编码 -/

/-- 状态码 `CtSt L ↪ Fin (2L+11)`（用的正好是 `0..2L+10` 全部）。 -/
def ctToFin {L : ℕ} : CtSt L → Fin (2 * L + 11)
  | .ps => ⟨0, by omega⟩
  | .ph i => ⟨1 + i.val, by have := i.isLt; omega⟩
  | .hq => ⟨1 + L, by omega⟩
  | .rw => ⟨2 + L, by omega⟩
  | .ck => ⟨3 + L, by omega⟩
  | .rw2 => ⟨4 + L, by omega⟩
  | .l0 => ⟨5 + L, by omega⟩
  | .l1 => ⟨6 + L, by omega⟩
  | .gl => ⟨7 + L, by omega⟩
  | .fl i => ⟨8 + L + i.val, by have := i.isLt; omega⟩
  | .hk => ⟨8 + 2 * L, by omega⟩
  | .acc => ⟨9 + 2 * L, by omega⟩
  | .rej => ⟨10 + 2 * L, by omega⟩

/-- 换状态集的机器搬运。 -/
def mapEquivTM {Q Q' Γ : Type} (e : Q ≃ Q') (M : TM Q Γ) : TM Q' Γ where
  start := e M.start
  accept := e M.accept
  reject := e M.reject
  blank := M.blank
  inp := M.inp
  δ q g := let r := M.δ (e.symm q) g; (e r.1, r.2.1, r.2.2)

/-- 格局的状态经 `e` 搬运（带子不动）。 -/
def mapCfg {Q Q' Γ : Type} (e : Q ≃ Q') (c : Cfg Q Γ) : Cfg Q' Γ :=
  ⟨e c.state, c.left, c.head, c.right⟩

/-- `move` 与状态搬运交换。 -/
theorem mapEquivTM_move {Q Q' Γ : Type} (e : Q ≃ Q') (M : TM Q Γ) (s : Q) (l : List Γ)
    (a : Γ) (r : List Γ) (d : Dir) :
    mapCfg e (M.move s l a r d) = (mapEquivTM e M).move (e s) l a r d := by
  cases d with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- **一步交换**：搬家机的 `step` = 原机 `step` 再搬状态（停机判定经 `e` 保持）。 -/
theorem mapEquivTM_step {Q Q' Γ : Type} [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q')
    (M : TM Q Γ) (c : Cfg Q Γ) :
    (mapEquivTM e M).step (mapCfg e c) = mapCfg e (M.step c) := by
  rw [TM.step, TM.step]
  by_cases h : M.halted c
  · have h' : (mapEquivTM e M).halted (mapCfg e c) := by
      simp only [TM.halted] at h ⊢
      exact h.imp (congrArg e) (congrArg e)
    rw [if_pos h, if_pos h']
  · have h' : ¬ (mapEquivTM e M).halted (mapCfg e c) := by
      simp only [TM.halted] at h ⊢
      rintro (hh | hh)
      · exact h (Or.inl (e.injective hh))
      · exact h (Or.inr (e.injective hh))
    rw [if_neg h, if_neg h']
    simp only [mapCfg, mapEquivTM, e.symm_apply_apply]
    exact (mapEquivTM_move e M _ _ _ _ _).symm

/-- **整段搬运**：搬家机从「搬过的格局」跑 `n` 步 = 原机跑 `n` 步再搬状态。 -/
theorem mapEquivTM_run {Q Q' Γ : Type} [DecidableEq Q] [DecidableEq Q'] (e : Q ≃ Q')
    (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    (mapEquivTM e M).run n (mapCfg e c) = mapCfg e (M.run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [TM.run, TM.run, mapEquivTM_step, ih]

/-! ## 2. 机器本体 -/

/-- `CT` 机（`tab` 是表段、`hL : 0 < |tab|`）。 -/
def ctStTM (tab : List Bool) (hL : 0 < tab.length) : TM (CtSt tab.length) (Option Bool) where
  start := .ps
  accept := .acc
  reject := .rej
  blank := none
  inp := some
  δ := fun q g =>
    match q with
    | .ps => match g with
      | none => (.ph ⟨0, hL⟩, none, Dir.stay)
      | some _ => (.ps, g, Dir.right)
    | .ph i =>
      if h : i.val + 1 < tab.length then (.ph ⟨i.val + 1, h⟩, some false, Dir.right)
      else (.hq, some false, Dir.left)
    | .hq => match g with
      | none => (.rw, none, Dir.right)
      | some _ => (.hq, g, Dir.left)
    | .rw => (.ck, some false, Dir.right)
    | .ck => match g with
      | some true => (.rw2, some true, Dir.right)
      | _ => (.fl ⟨0, hL⟩, some false, Dir.stay)
    | .rw2 => match g with
      | none => (.l0, some false, Dir.left)
      | some _ => (.rw2, g, Dir.right)
    | .l0 => match g with
      | some true => (.l1, some true, Dir.left)
      | some false => (.l0, some false, Dir.left)
      | none => (.rej, g, Dir.stay)
    | .l1 => match g with
      | some true => (.l1, some true, Dir.left)
      | some false => (.gl, some true, Dir.right)
      | none => (.rej, g, Dir.stay)
    | .gl => (.rw, some false, Dir.stay)
    | .fl i =>
      if h : i.val + 1 < tab.length then (.fl ⟨i.val + 1, h⟩, some (tab.get i), Dir.right)
      else (.hk, some (tab.get i), Dir.left)
    | .hk => match g with
      | none => (.acc, none, Dir.right)
      | some _ => (.hk, g, Dir.left)
    | .acc => (q, g, Dir.stay)
    | .rej => (q, g, Dir.stay)

/-! ## 3. 状态编码是双射，机器搬到 `Fin (2L+11)` -/

/-- `ctToFin` 单射（12×12 分支，`Fin` 算术）。 -/
theorem ctToFin_injective {L : ℕ} : Function.Injective (ctToFin (L := L)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [ctToFin, Fin.ext_iff, CtSt.ph.injEq, CtSt.fl.injEq] at h ⊢ <;>
    omega

/-- `ctToFin` 满射（按码值分区间，`omega` 收每段）。 -/
theorem ctToFin_surjective {L : ℕ} : Function.Surjective (ctToFin (L := L)) := by
  intro k
  by_cases h0 : k.val = 0
  · exact ⟨.ps, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h1 : k.val ≤ L
  · refine ⟨.ph ⟨k.val - 1, by omega⟩, ?_⟩
    simp only [ctToFin, Fin.ext_iff]; omega
  by_cases h2 : k.val = L + 1
  · exact ⟨.hq, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h3 : k.val = L + 2
  · exact ⟨.rw, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h4 : k.val = L + 3
  · exact ⟨.ck, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h5 : k.val = L + 4
  · exact ⟨.rw2, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h6 : k.val = L + 5
  · exact ⟨.l0, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h7 : k.val = L + 6
  · exact ⟨.l1, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h8 : k.val = L + 7
  · exact ⟨.gl, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h9 : k.val < L + 8 + L
  · refine ⟨.fl ⟨k.val - (L + 8), by omega⟩, ?_⟩
    simp only [ctToFin, Fin.ext_iff]; omega
  by_cases h10 : k.val = 8 + 2 * L
  · exact ⟨.hk, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  by_cases h11 : k.val = 9 + 2 * L
  · exact ⟨.acc, by simp only [ctToFin, Fin.ext_iff]; omega⟩
  · exact ⟨.rej, by simp only [ctToFin, Fin.ext_iff]; omega⟩

/-- 状态集等同 `Fin (2L+11)`。 -/
noncomputable def ctEquiv (L : ℕ) : CtSt L ≃ Fin (2 * L + 11) :=
  Equiv.ofBijective (ctToFin (L := L)) ⟨ctToFin_injective, ctToFin_surjective⟩

/-- 状态数（只依赖 `tab`，与 `m` 无关）。 -/
def KCT (l : List ℕ) : ℕ := 2 * (tabOf l).length + 11

/-- **`CT` 站的真机（`Fin (2L+11)` 形态）**：`ctStTM` 经状态双射搬运。 -/
noncomputable def ctTM (tab : List Bool) (hL : 0 < tab.length) :
    TM (Fin (2 * tab.length + 11)) (Option Bool) :=
  mapEquivTM (ctEquiv tab.length) (ctStTM tab hL)

/-- `ctTM` 与 `ctStTM` 的轨迹同步（带子不动、状态搬）。 -/
theorem ctTM_run_map (tab : List Bool) (hL : 0 < tab.length) (n : ℕ)
    (c : Cfg (CtSt tab.length) (Option Bool)) :
    (ctTM tab hL).run n (mapCfg (ctEquiv tab.length) c)
      = mapCfg (ctEquiv tab.length) ((ctStTM tab hL).run n c) :=
  mapEquivTM_run (ctEquiv tab.length) (ctStTM tab hL) n c

/-! ## 4. 步数闭式 -/

/-- 步数：`2m² + 2mL + 7m + 4L + 6`（`L = |tab|`）。 -/
def ctSteps (L m : ℕ) : ℕ := 2 * m * m + 2 * m * L + 7 * m + 4 * L + 6

/-- 出口内容（`Bool` 版）：`1^m ++ [0] ++ tab ++ 0^m`。 -/
def contentOf (tab : List Bool) (m : ℕ) : List Bool :=
  List.replicate m true ++ [false] ++ tab ++ List.replicate m false

/-- 出口三元组：头在内容第一个符号上、左文空。 -/
def outOf (tab : List Bool) (m : ℕ) : Triple :=
  ⟨[], (contentOf tab m).head!, (contentOf tab m).tail.map some⟩

/-- 入口格局。 -/
def startCfg (tab : List Bool) (hL : 0 < tab.length) (m : ℕ) :
    Cfg (CtSt tab.length) (Option Bool) :=
  ⟨.ps, [], some false, Ones m ++ [none]⟩

/-! ## 5. 逐段轨迹：走带引理 -/

section Trace

variable {tab : List Bool} {hL : 0 < tab.length}

/-- `ctStTM` 的空白符号。 -/
theorem blank_none : (ctStTM tab hL).blank = none := rfl

/-- 非停机态的 `step` 展开。 -/
theorem step_of (c : Cfg (CtSt tab.length) (Option Bool)) (h1 : c.state ≠ .acc)
    (h2 : c.state ≠ .rej) :
    (ctStTM tab hL).step c =
      (ctStTM tab hL).move ((ctStTM tab hL).δ c.state c.head).1 c.left
        ((ctStTM tab hL).δ c.state c.head).2.1 c.right ((ctStTM tab hL).δ c.state c.head).2.2 := by
  have hh : ¬ (ctStTM tab hL).halted c := by
    rintro (h | h)
    · exact h1 h
    · exact h2 h
  simp [TM.step, hh]

/-! ### 转移函数的逐条形式 -/

theorem δ_ps_none : (ctStTM tab hL).δ .ps none = (.ph ⟨0, hL⟩, none, Dir.stay) := rfl
theorem δ_ps_some (b : Bool) : (ctStTM tab hL).δ .ps (some b) = (.ps, some b, Dir.right) := rfl
theorem δ_ph_lt (i : Fin tab.length) (hi : i.val + 1 < tab.length) (g : Option Bool) :
    (ctStTM tab hL).δ (.ph i) g = (.ph ⟨i.val + 1, hi⟩, some false, Dir.right) := by
  simp only [ctStTM]
  rw [dif_pos hi]
theorem δ_ph_last (i : Fin tab.length) (hi : ¬ i.val + 1 < tab.length) (g : Option Bool) :
    (ctStTM tab hL).δ (.ph i) g = (.hq, some false, Dir.left) := by
  simp only [ctStTM]
  rw [dif_neg hi]
theorem δ_hq_none : (ctStTM tab hL).δ .hq none = (.rw, none, Dir.right) := rfl
theorem δ_hq_some (b : Bool) : (ctStTM tab hL).δ .hq (some b) = (.hq, some b, Dir.left) := rfl
theorem δ_rw (g : Option Bool) : (ctStTM tab hL).δ .rw g = (.ck, some false, Dir.right) := rfl
theorem δ_ck_true : (ctStTM tab hL).δ .ck (some true) = (.rw2, some true, Dir.right) := rfl
theorem δ_ck_false : (ctStTM tab hL).δ .ck (some false) = (.fl ⟨0, hL⟩, some false, Dir.stay) := rfl
theorem δ_ck_none : (ctStTM tab hL).δ .ck none = (.fl ⟨0, hL⟩, some false, Dir.stay) := rfl
theorem δ_rw2_none : (ctStTM tab hL).δ .rw2 none = (.l0, some false, Dir.left) := rfl
theorem δ_rw2_some (b : Bool) : (ctStTM tab hL).δ .rw2 (some b) = (.rw2, some b, Dir.right) := rfl
theorem δ_l0_true : (ctStTM tab hL).δ .l0 (some true) = (.l1, some true, Dir.left) := rfl
theorem δ_l0_false : (ctStTM tab hL).δ .l0 (some false) = (.l0, some false, Dir.left) := rfl
theorem δ_l0_none : (ctStTM tab hL).δ .l0 none = (.rej, none, Dir.stay) := rfl
theorem δ_l1_true : (ctStTM tab hL).δ .l1 (some true) = (.l1, some true, Dir.left) := rfl
theorem δ_l1_false : (ctStTM tab hL).δ .l1 (some false) = (.gl, some true, Dir.right) := rfl
theorem δ_l1_none : (ctStTM tab hL).δ .l1 none = (.rej, none, Dir.stay) := rfl
theorem δ_gl (g : Option Bool) : (ctStTM tab hL).δ .gl g = (.rw, some false, Dir.stay) := rfl
theorem δ_fl_lt (i : Fin tab.length) (hi : i.val + 1 < tab.length) (g : Option Bool) :
    (ctStTM tab hL).δ (.fl i) g = (.fl ⟨i.val + 1, hi⟩, some (tab.get i), Dir.right) := by
  simp only [ctStTM]
  rw [dif_pos hi]
theorem δ_fl_last (i : Fin tab.length) (hi : ¬ i.val + 1 < tab.length) (g : Option Bool) :
    (ctStTM tab hL).δ (.fl i) g = (.hk, some (tab.get i), Dir.left) := by
  simp only [ctStTM]
  rw [dif_neg hi]
theorem δ_hk_none : (ctStTM tab hL).δ .hk none = (.acc, none, Dir.right) := rfl
theorem δ_hk_some (b : Bool) : (ctStTM tab hL).δ .hk (some b) = (.hk, some b, Dir.left) := rfl

/-- `0^n` 前缀里再塞一个 `0`（列表合并版）。 -/
theorem Zeros_cons_append (n : ℕ) (l : List (Option Bool)) :
    Zeros n ++ some false :: l = Zeros (n + 1) ++ l := by
  simp only [Zeros]
  rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

/-- 同上，`1^n` 版。 -/
theorem Ones_cons_append (n : ℕ) (l : List (Option Bool)) :
    Ones n ++ some true :: l = Ones (n + 1) ++ l := by
  simp only [Ones]
  rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']

/-! ### 三段通用走带引理 -/

/-- 右行（任意非空白符号；状态不变），走完 `a :: r` 后停在新建的空白上。 -/
theorem walk_right {s : CtSt tab.length} (hacc : s ≠ .acc) (hrej : s ≠ .rej)
    (hδ : ∀ g : Option Bool, g ≠ none → (ctStTM tab hL).δ s g = (s, g, Dir.right)) :
    ∀ (r : List (Option Bool)) (l : List (Option Bool)) (a : Option Bool),
      (∀ x ∈ a :: r, x ≠ none) →
      (ctStTM tab hL).run (r.length + 1) ⟨s, l, a, r⟩
        = ⟨s, r.reverse ++ a :: l, none, []⟩
  | [], l, a, hne => by
    have ha : a ≠ none := hne a (by simp)
    have hstep : (ctStTM tab hL).step ⟨s, l, a, []⟩ = ⟨s, a :: l, none, []⟩ := by
      rw [step_of _ hacc hrej, hδ a ha]
      simp [TM.move, blank_none]
    show (ctStTM tab hL).run 1 ⟨s, l, a, []⟩ = ⟨s, a :: l, none, []⟩
    rw [show (ctStTM tab hL).run 1 ⟨s, l, a, []⟩
        = (ctStTM tab hL).step ⟨s, l, a, []⟩ from rfl, hstep]
  | b :: r, l, a, hne => by
    have ha : a ≠ none := hne a (by simp)
    have hne' : ∀ x ∈ b :: r, x ≠ none := fun x hx => hne x (by simp at hx ⊢; tauto)
    have hstep : (ctStTM tab hL).step ⟨s, l, a, b :: r⟩ = ⟨s, a :: l, b, r⟩ := by
      rw [step_of _ hacc hrej, hδ a ha]
      simp [TM.move, blank_none]
    show (ctStTM tab hL).run (r.length + 1) ((ctStTM tab hL).step ⟨s, l, a, b :: r⟩)
        = ⟨s, (b :: r).reverse ++ a :: l, none, []⟩
    rw [hstep, walk_right hacc hrej hδ r (a :: l) b hne']
    simp

/-- 右行版本：右侧显式带一格远端空白（`r ++ [none]`），走完 `r` 后头正好落在它上面。 -/
theorem walk_right_nil {s : CtSt tab.length} (hacc : s ≠ .acc) (hrej : s ≠ .rej)
    (hδ : ∀ g : Option Bool, g ≠ none → (ctStTM tab hL).δ s g = (s, g, Dir.right)) :
    ∀ (r : List (Option Bool)) (l : List (Option Bool)) (a : Option Bool),
      (∀ x ∈ a :: r, x ≠ none) →
      (ctStTM tab hL).run (r.length + 1) ⟨s, l, a, r ++ [none]⟩
        = ⟨s, r.reverse ++ a :: l, none, []⟩
  | [], l, a, hne => by
    have ha : a ≠ none := hne a (by simp)
    have hstep : (ctStTM tab hL).step ⟨s, l, a, [none]⟩ = ⟨s, a :: l, none, []⟩ := by
      rw [step_of _ hacc hrej, hδ a ha]
      simp [TM.move, blank_none]
    show (ctStTM tab hL).run 1 ⟨s, l, a, [none]⟩ = ⟨s, a :: l, none, []⟩
    rw [show (ctStTM tab hL).run 1 ⟨s, l, a, [none]⟩
        = (ctStTM tab hL).step ⟨s, l, a, [none]⟩ from rfl, hstep]
  | b :: r, l, a, hne => by
    have ha : a ≠ none := hne a (by simp)
    have hne' : ∀ x ∈ b :: r, x ≠ none := fun x hx => hne x (by simp at hx ⊢; tauto)
    have hstep : (ctStTM tab hL).step ⟨s, l, a, b :: (r ++ [none])⟩
        = ⟨s, a :: l, b, r ++ [none]⟩ := by
      rw [step_of _ hacc hrej, hδ a ha]
      simp [TM.move, blank_none]
    show (ctStTM tab hL).run (r.length + 1) ((ctStTM tab hL).step ⟨s, l, a, b :: (r ++ [none])⟩)
        = ⟨s, (b :: r).reverse ++ a :: l, none, []⟩
    rw [hstep, walk_right_nil hacc hrej hδ r (a :: l) b hne']
    simp

/-- 左行（任意非空白符号；状态不变），走完 `l` 后停在左侧空白上。 -/
theorem walk_left {s : CtSt tab.length} (hacc : s ≠ .acc) (hrej : s ≠ .rej)
    (hδ : ∀ g : Option Bool, g ≠ none → (ctStTM tab hL).δ s g = (s, g, Dir.left)) :
    ∀ (l : List (Option Bool)) (a : Option Bool) (r : List (Option Bool)),
      (∀ x ∈ a :: l, x ≠ none) →
      (ctStTM tab hL).run (l.length + 1) ⟨s, l, a, r⟩
        = ⟨s, [], none, l.reverse ++ a :: r⟩
  | [], a, r, hne => by
    have ha : a ≠ none := hne a (by simp)
    have hstep : (ctStTM tab hL).step ⟨s, [], a, r⟩ = ⟨s, [], none, a :: r⟩ := by
      rw [step_of _ hacc hrej, hδ a ha]
      simp [TM.move, blank_none]
    show (ctStTM tab hL).run 1 ⟨s, [], a, r⟩ = ⟨s, [], none, a :: r⟩
    rw [show (ctStTM tab hL).run 1 ⟨s, [], a, r⟩
        = (ctStTM tab hL).step ⟨s, [], a, r⟩ from rfl, hstep]
  | b :: l, a, r, hne => by
    have ha : a ≠ none := hne a (by simp)
    have hne' : ∀ x ∈ b :: l, x ≠ none := fun x hx => hne x (by simp at hx ⊢; tauto)
    have hstep : (ctStTM tab hL).step ⟨s, b :: l, a, r⟩ = ⟨s, l, b, a :: r⟩ := by
      rw [step_of _ hacc hrej, hδ a ha]
      simp [TM.move, blank_none]
    show (ctStTM tab hL).run (l.length + 1) ((ctStTM tab hL).step ⟨s, b :: l, a, r⟩)
        = ⟨s, [], none, (b :: l).reverse ++ a :: r⟩
    rw [hstep, walk_left hacc hrej hδ l b (a :: r) hne']
    simp

/-! ### 相 0：`ps` 右行、`ph` 写 `0^L` -/

theorem ps_phase (m : ℕ) :
    (ctStTM tab hL).run (m + 2) (startCfg tab hL m) =
      ⟨.ph ⟨0, hL⟩, Ones m ++ [some false], none, []⟩ := by
  show (ctStTM tab hL).run (m + 2) ⟨.ps, [], some false, Ones m ++ [none]⟩ = _
  have hδ : ∀ g : Option Bool, g ≠ none → (ctStTM tab hL).δ .ps g = (.ps, g, Dir.right) := by
    intro g hg
    cases g with
    | none => exact absurd rfl hg
    | some b => exact δ_ps_some b
  have hne : ∀ x ∈ some false :: Ones m, x ≠ none := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact ones_ne_none m x hx
  have h1 := walk_right_nil (hL := hL) (s := .ps) (by rintro h; cases h) (by rintro h; cases h) hδ
    (Ones m) [] (some false) hne
  rw [show m + 2 = ((Ones m).length + 1) + 1 by simp [Ones], TM.run_add, h1]
  have h2 : (ctStTM tab hL).step ⟨.ps, (Ones m).reverse ++ [some false], none, []⟩
      = ⟨.ph ⟨0, hL⟩, Ones m ++ [some false], none, []⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_ps_none]
    simp [TM.move, Ones, List.reverse_replicate]
  rw [show (ctStTM tab hL).run 1 ⟨.ps, (Ones m).reverse ++ [some false], none, []⟩
      = (ctStTM tab hL).step ⟨.ps, (Ones m).reverse ++ [some false], none, []⟩ from rfl, h2]

/-- 相 0 第二段：`ph` 从第一个空白起右行写 `0^L` 占位块；`j` 步后到 `ph (L-1-j)`。 -/
theorem ph_walk :
    ∀ (j : ℕ) (hj : j ≤ tab.length - 1) (l : List (Option Bool)),
      (ctStTM tab hL).run j ⟨.ph ⟨tab.length - 1 - j, by omega⟩, l, none, []⟩
        = ⟨.ph ⟨tab.length - 1, by omega⟩, Zeros j ++ l, none, []⟩ := by
  intro j
  induction j with
  | zero =>
    intro hj l
    show (ctStTM tab hL).run 0 ⟨.ph ⟨tab.length - 1 - 0, by omega⟩, l, none, []⟩ = _
    simp [Zeros]
  | succ j ih =>
    intro hj l
    have hj' : j ≤ tab.length - 1 := by omega
    have hlt : (⟨tab.length - 1 - (j + 1), by omega⟩ : Fin tab.length).val + 1 < tab.length := by
      simp only [Fin.val_mk]; omega
    have hfin : (⟨(⟨tab.length - 1 - (j + 1), by omega⟩ : Fin tab.length).val + 1, hlt⟩ :
        Fin tab.length) = ⟨tab.length - 1 - j, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    have hstep : (ctStTM tab hL).step
        ⟨(.ph ⟨tab.length - 1 - (j + 1), by omega⟩ : CtSt tab.length), l, none, []⟩
        = ⟨.ph ⟨tab.length - 1 - j, by omega⟩, some false :: l, none, []⟩ := by
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h),
        δ_ph_lt ⟨tab.length - 1 - (j + 1), by omega⟩ hlt none]
      simp [TM.move, blank_none, hfin]
    show (ctStTM tab hL).run j ((ctStTM tab hL).step
        ⟨.ph ⟨tab.length - 1 - (j + 1), by omega⟩, l, none, []⟩) = _
    rw [hstep, ih hj' (some false :: l)]
    rw [Zeros_cons_append]

/-- 相 0 第二段收尾：`ph (L-1)` 写最后一格 `0` 并左移进 `hq`。 -/
theorem ph_last (b : Option Bool) (l' : List (Option Bool)) :
    (ctStTM tab hL).step ⟨(.ph ⟨tab.length - 1, by omega⟩ : CtSt tab.length),
        b :: l', none, []⟩
      = ⟨.hq, l', b, [some false]⟩ := by
  have hlast : ¬ (⟨tab.length - 1, by omega⟩ : Fin tab.length).val + 1 < tab.length := by
    simp only [Fin.val_mk]; omega
  rw [step_of _ (by rintro h; cases h) (by rintro h; cases h),
    δ_ph_last ⟨tab.length - 1, by omega⟩ hlast none]
  simp [TM.move, blank_none]

end Trace

/-! ### 相 0 收尾：`hq` 左行归位到最左空白、右移一格停在标记上 -/

section Trace2

variable {tab : List Bool} {hL : 0 < tab.length}

/-- `hq` 从「非空白区任意位置」左行到最左空白，再右移一格停在内容首符号（标记 `0`）。 -/
theorem hq_phase (m : ℕ) (b : Option Bool) (l' : List (Option Bool))
    (hcont : l'.reverse ++ b :: [some false] = some false :: Ones m ++ Zeros tab.length) :
    (ctStTM tab hL).run (l'.length + 2) ⟨.hq, l', b, [some false]⟩
      = ⟨.rw, [none], some false, Ones m ++ Zeros tab.length⟩ := by
  have hne : ∀ x ∈ b :: l', x ≠ none := by
    intro x hx
    have hx' : x ∈ l'.reverse ++ b :: [some false] := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_left _ (List.mem_reverse.mpr hx)
    rw [hcont] at hx'
    rcases List.mem_cons.mp hx' with rfl | h
    · simp
    rcases List.mem_append.mp h with h1 | h2
    · exact ones_ne_none m x h1
    · exact zeros_ne_none _ x h2
  have hδ : ∀ g : Option Bool, g ≠ none → (ctStTM tab hL).δ .hq g = (.hq, g, Dir.left) := by
    intro g hg
    cases g with
    | none => exact absurd rfl hg
    | some b' => exact δ_hq_some b'
  have hwalk := walk_left (hL := hL) (s := .hq) (by rintro h; cases h) (by rintro h; cases h) hδ
    l' b [some false] hne
  have hstep : (ctStTM tab hL).step ⟨.hq, [], none, some false :: Ones m ++ Zeros tab.length⟩
      = ⟨.rw, [none], some false, Ones m ++ Zeros tab.length⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hq_none]
    simp [TM.move, blank_none]
  rw [show l'.length + 2 = (l'.length + 1) + 1 by omega, TM.run_add, hwalk, hcont]
  rw [show (ctStTM tab hL).run 1 ⟨.hq, [], none, some false :: Ones m ++ Zeros tab.length⟩
      = (ctStTM tab hL).step ⟨.hq, [], none, some false :: Ones m ++ Zeros tab.length⟩ from rfl, hstep]

/-- **相 0 整段**：从 `oneEntry m` 的带子跑 `2m + 2L + 3` 步到主循环入口（标记在 `0` 上）。 -/
theorem phase0 (m : ℕ) :
    (ctStTM tab hL).run (2 * m + 2 * tab.length + 3) (startCfg tab hL m)
      = ⟨.rw, [none], some false, Ones m ++ Zeros tab.length⟩ := by
  have hps := ps_phase (tab := tab) (hL := hL) m
  have hfin0 : (⟨tab.length - 1 - (tab.length - 1), by omega⟩ : Fin tab.length) = ⟨0, hL⟩ :=
    Fin.ext (by simp only [Fin.val_mk]; omega)
  have hph := ph_walk (tab := tab) (hL := hL) (tab.length - 1) (by omega)
    (Ones m ++ [some false])
  rw [hfin0] at hph
  -- 拆出 `ph (L-1)` 的左文 `b :: l'`
  have hnil : Zeros (tab.length - 1) ++ (Ones m ++ [some false]) ≠ [] := by
    intro h
    have h2 := congrArg List.length h
    rw [List.length_append, List.length_append, Zeros, Ones, List.length_replicate,
      List.length_replicate, List.length_singleton, List.length_nil] at h2
    omega
  obtain ⟨b, l', hl⟩ := List.exists_cons_of_ne_nil hnil
  have hlen' : l'.length = tab.length + m - 1 := by
    have := congrArg List.length hl
    simp [Zeros, Ones] at this
    omega
  have hrev : l'.reverse ++ [b] = some false :: Ones m ++ Zeros (tab.length - 1) := by
    have hh := congrArg List.reverse hl
    rw [List.reverse_cons, List.reverse_append, List.reverse_append] at hh
    simpa [Zeros, Ones, List.reverse_replicate] using hh.symm
  have hZ : Zeros (tab.length - 1) ++ [some false] = Zeros tab.length := by
    conv_rhs => rw [show tab.length = (tab.length - 1) + 1 by omega, Zeros, List.replicate_succ']
  have hcont : l'.reverse ++ b :: [some false] = some false :: Ones m ++ Zeros tab.length := by
    calc l'.reverse ++ b :: [some false]
        = (l'.reverse ++ [b]) ++ [some false] := by simp
      _ = (some false :: Ones m ++ Zeros (tab.length - 1)) ++ [some false] := by rw [hrev]
      _ = some false :: Ones m ++ (Zeros (tab.length - 1) ++ [some false]) := by rw [List.append_assoc]
      _ = some false :: Ones m ++ Zeros tab.length := by rw [hZ]
  have hhq := hq_phase (tab := tab) (hL := hL) m b l' hcont
  have hlast := ph_last (tab := tab) (hL := hL) b l'
  rw [show 2 * m + 2 * tab.length + 3
      = (m + 2) + ((tab.length - 1) + (1 + (l'.length + 2))) by omega]
  rw [TM.run_add, hps]
  rw [TM.run_add, hph, hl]
  rw [TM.run_add]
  rw [show (ctStTM tab hL).run 1
        ⟨(.ph ⟨tab.length - 1, by omega⟩ : CtSt tab.length), b :: l', none, []⟩
      = (ctStTM tab hL).step
        ⟨(.ph ⟨tab.length - 1, by omega⟩ : CtSt tab.length), b :: l', none, []⟩ from rfl]
  rw [hlast]
  exact hhq

end Trace2




/-! ## 6. 主循环：`cfgLoop` 与每轮 `2m + 2L + 4` 步 -/

section Loop

variable {tab : List Bool} {hL : 0 < tab.length}

/-- 主循环第 `k` 轮的入口格局：标记 `0` 在第 `k` 格，左文 `1^k ␣`，右文 `1^{m-k} 0^L 0^k`。 -/
def cfgLoop (tab : List Bool) (m k : ℕ) : Cfg (CtSt tab.length) (Option Bool) :=
  ⟨.rw, Ones k ++ [none], some false,
    Ones (m - k) ++ Zeros tab.length ++ Zeros k⟩

/-- `(1^n ++ 1 :: Z).tail = 1^n ++ Z`。 -/
theorem tail_Ones_cons (n : ℕ) (Z : List (Option Bool)) :
    (Ones n ++ some true :: Z).tail = Ones n ++ Z := by
  have h : Ones n ++ some true :: Z = Ones (n + 1) ++ Z := Ones_cons_append n Z
  rw [h]
  cases n with
  | zero => rfl
  | succ n =>
    rw [show Ones (n + 2) = some true :: Ones (n + 1) by
      show List.replicate (n + 2) (some true) = some true :: List.replicate (n + 1) (some true)
      rw [show n + 2 = (n + 1) + 1 by omega, List.replicate_succ]]
    rw [List.cons_append, List.tail_cons]

/-- `(A ++ 1^n) ++ (1 :: Y) = (A ++ 1^{n+1}) ++ Y`。 -/
theorem append_Ones_succ (A : List (Option Bool)) (n : ℕ) (Y : List (Option Bool)) :
    (A ++ Ones n) ++ (some true :: Y) = (A ++ Ones (n + 1)) ++ Y := by
  simp only [List.append_assoc]
  rw [Ones_cons_append]

/-- `0^n` 的 cons 形式（`n ≥ 1`）。 -/
theorem Zeros_cons (n : ℕ) (h : 1 ≤ n) : Zeros n = some false :: Zeros (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega, Zeros, List.replicate_succ]

/-- `1^n` 的 cons 形式（`n ≥ 1`）。 -/
theorem Ones_cons (n : ℕ) (h : 1 ≤ n) : Ones n = some true :: Ones (n - 1) := by
  conv_lhs => rw [show n = (n - 1) + 1 by omega, Ones, List.replicate_succ]

/-- `(1^{m-k-1} ++ 0^L ++ 0^k).reverse = 0^{k+L} ++ 1^{m-k-1}`。 -/
theorem rest_rev (m k : ℕ) :
    (Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k).reverse
      = Zeros (k + tab.length) ++ Ones (m - k - 1) := by
  simp only [Ones, Zeros, List.reverse_append, List.reverse_replicate]
  rw [← List.append_assoc, ← List.replicate_add]

/-- `run 1 = step`。 -/
theorem run_one (c : Cfg (CtSt tab.length) (Option Bool)) :
    (ctStTM tab hL).run 1 c = (ctStTM tab hL).step c := rfl

/-- **一段（`rw` + `ck` + `rw2`）**：从 `cfgLoop m k`（`k < m`）跑到「远端写计数格、左移进 `l0`」。 -/
theorem rw2_phase (m k : ℕ) (hk : k < m) :
    (ctStTM tab hL).run (2 + (m + tab.length)) (cfgLoop tab m k) =
      ⟨.l0, Zeros (k + tab.length - 1) ++ (Ones (m - k) ++ (some false :: (Ones k ++ [none]))),
        some false, [some false]⟩ := by
  have hne : Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k ≠ [] := by
    intro h
    have h2 := congrArg List.length h
    simp only [List.length_append, List.length_replicate, Ones, Zeros, List.length_nil] at h2
    omega
  obtain ⟨X, XS, hX⟩ := List.exists_cons_of_ne_nil hne
  have hlen : XS.length + 2 = m + tab.length := by
    have h2 := congrArg List.length hX
    simp only [List.length_cons, List.length_append, List.length_replicate, Ones, Zeros] at h2
    omega
  have h1 : (ctStTM tab hL).step (cfgLoop tab m k) =
      ⟨.ck, some false :: (Ones k ++ [none]), some true,
        Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k⟩ := by
    have hmk : Ones (m - k) ++ Zeros tab.length ++ Zeros k
        = some true :: (Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k) := by
      rw [Ones_cons (m - k) (by omega)]
      simp only [List.cons_append]
    show (ctStTM tab hL).step
        ⟨.rw, Ones k ++ [none], some false, Ones (m - k) ++ Zeros tab.length ++ Zeros k⟩ = _
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_rw, hmk]
    simp only [TM.move, blank_none, List.cons_append]
  have h2 : (ctStTM tab hL).step
      ⟨.ck, some false :: (Ones k ++ [none]), some true,
        Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k⟩ =
      ⟨.rw2, some true :: (some false :: (Ones k ++ [none])), X, XS⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_ck_true, hX]
    simp only [TM.move, blank_none, List.cons_append, List.append_assoc]
  have h3 := walk_right (hL := hL) (s := .rw2) (by rintro h; cases h) (by rintro h; cases h)
    (fun g hg => by
      cases g with
      | none => exact absurd rfl hg
      | some b => exact δ_rw2_some b)
    XS (some true :: (some false :: (Ones k ++ [none]))) X
    (by
      intro y hy
      rw [← hX] at hy
      rcases List.mem_append.mp hy with hA | hA
      · rcases List.mem_append.mp hA with hB | hB
        · exact ones_ne_none _ y hB
        · exact zeros_ne_none _ y hB
      · exact zeros_ne_none _ y hA)
  have hleft : XS.reverse ++ (X :: (some true :: (some false :: (Ones k ++ [none]))))
      = Zeros (k + tab.length) ++ (Ones (m - k) ++ (some false :: (Ones k ++ [none]))) := by
    rw [show X :: (some true :: (some false :: (Ones k ++ [none])))
        = [X] ++ (some true :: (some false :: (Ones k ++ [none]))) from
      (List.singleton_append (x := X) (l := some true :: (some false :: (Ones k ++ [none])))).symm]
    rw [← List.append_assoc,
      show XS.reverse ++ [X] = (X :: XS).reverse from (List.reverse_cons (a := X) (as := XS)).symm,
      ← hX, rest_rev]
    simp only [List.append_assoc]
    rw [Ones_cons_append, show (m - k - 1) + 1 = m - k by omega]
  have h4 : (ctStTM tab hL).step
      ⟨.rw2, XS.reverse ++ (X :: (some true :: (some false :: (Ones k ++ [none])))), none, []⟩ =
      ⟨.l0, Zeros (k + tab.length - 1) ++ (Ones (m - k) ++ (some false :: (Ones k ++ [none]))),
        some false, [some false]⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_rw2_none, hleft]
    rw [show Zeros (k + tab.length) = some false :: Zeros (k + tab.length - 1) by
      rw [Zeros_cons (k + tab.length) (by omega)]]
    simp only [List.cons_append, List.append_assoc, TM.move, blank_none]
  have h1r : (ctStTM tab hL).run 1 (cfgLoop tab m k)
      = ⟨.ck, some false :: (Ones k ++ [none]), some true,
          Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k⟩ :=
    (run_one (tab := tab) (hL := hL) (c := cfgLoop tab m k)).trans h1
  have h2r : (ctStTM tab hL).run 1
      ⟨.ck, some false :: (Ones k ++ [none]), some true,
        Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k⟩
      = ⟨.rw2, some true :: (some false :: (Ones k ++ [none])), X, XS⟩ :=
    (run_one (tab := tab) (hL := hL)
      (c := ⟨.ck, some false :: (Ones k ++ [none]), some true,
        Ones (m - k - 1) ++ Zeros tab.length ++ Zeros k⟩)).trans h2
  have h4r : (ctStTM tab hL).run 1
      ⟨.rw2, XS.reverse ++ (X :: (some true :: (some false :: (Ones k ++ [none])))), none, []⟩
      = ⟨.l0, Zeros (k + tab.length - 1) ++ (Ones (m - k) ++ (some false :: (Ones k ++ [none]))),
          some false, [some false]⟩ :=
    (run_one (tab := tab) (hL := hL)
      (c := ⟨.rw2, XS.reverse ++ (X :: (some true :: (some false :: (Ones k ++ [none])))), none, []⟩)).trans h4
  rw [show 2 + (m + tab.length) = 1 + (1 + (XS.length + 2)) by omega]
  rw [TM.run_add, h1r, TM.run_add, h2r,
    show XS.length + 2 = (XS.length + 1) + 1 by omega, TM.run_add, h3, h4r]

/-- **`l0` 回程第一段**：从假符号起左行过 `N` 个 `0`，停在 `1` 上。 -/
theorem l0_phase (N : ℕ) (l : List (Option Bool)) (r : List (Option Bool)) :
    (ctStTM tab hL).run (N + 1) ⟨.l0, Zeros N ++ some true :: l, some false, r⟩
      = ⟨.l0, l, some true, Zeros (N + 1) ++ r⟩ := by
  induction N generalizing l r with
  | zero =>
    have hstep : (ctStTM tab hL).step ⟨.l0, some true :: l, some false, r⟩
        = ⟨.l0, l, some true, some false :: r⟩ := by
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l0_false]
      simp only [TM.move, blank_none]
    show (ctStTM tab hL).run 1 ⟨.l0, some true :: l, some false, r⟩ = _
    rw [run_one, hstep]
    simp [Zeros]
  | succ N ih =>
    have hZc : Zeros (N + 1) = some false :: Zeros N := by
      rw [Zeros_cons (N + 1) (by omega), show N + 1 - 1 = N by omega]
    have hstep : (ctStTM tab hL).step ⟨.l0, Zeros (N + 1) ++ some true :: l, some false, r⟩
        = ⟨.l0, Zeros N ++ some true :: l, some false, some false :: r⟩ := by
      rw [hZc]
      simp only [List.cons_append]
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l0_false]
      simp only [TM.move, blank_none]
    show (ctStTM tab hL).run (N + 1) ((ctStTM tab hL).step
        ⟨.l0, Zeros (N + 1) ++ some true :: l, some false, r⟩) = _
    rw [hstep, ih l (some false :: r), Zeros_cons_append]

/-- **回程第二段**：从 `1^M` 上方（头在 `1` 上、左邻 `1^M`）左行过 `1^M`，撞标记换位。 -/
theorem l1_phase (M : ℕ) (l : List (Option Bool)) (r : List (Option Bool)) :
    (ctStTM tab hL).run (M + 2) ⟨.l1, Ones M ++ some false :: l, some true, r⟩
      = ⟨.gl, some true :: l, some true, Ones M ++ r⟩ := by
  induction M generalizing r with
  | zero =>
    have hstep : (ctStTM tab hL).step ⟨.l1, some false :: l, some true, r⟩
        = ⟨.l1, l, some false, some true :: r⟩ := by
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l1_true]
      simp only [TM.move, blank_none]
    have hstep2 : (ctStTM tab hL).step ⟨.l1, l, some false, some true :: r⟩
        = ⟨.gl, some true :: l, some true, r⟩ := by
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l1_false]
      simp only [TM.move, blank_none]
    show (ctStTM tab hL).run 2 ⟨.l1, some false :: l, some true, r⟩ = _
    rw [show (ctStTM tab hL).run 2 ⟨.l1, some false :: l, some true, r⟩
        = (ctStTM tab hL).step ((ctStTM tab hL).step ⟨.l1, some false :: l, some true, r⟩) from rfl,
      hstep, hstep2]
    simp [Ones]
  | succ M ih =>
    have hOc : Ones (M + 1) = some true :: Ones M := by
      rw [Ones_cons (M + 1) (by omega), show M + 1 - 1 = M by omega]
    have hstep : (ctStTM tab hL).step
        ⟨.l1, Ones (M + 1) ++ some false :: l, some true, r⟩
        = ⟨.l1, Ones M ++ some false :: l, some true, some true :: r⟩ := by
      rw [hOc]
      simp only [List.cons_append]
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l1_true]
      simp only [TM.move, blank_none]
    show (ctStTM tab hL).run (M + 2) ((ctStTM tab hL).step
        ⟨.l1, Ones (M + 1) ++ some false :: l, some true, r⟩) = _
    rw [hstep, ih (some true :: r), Ones_cons_append]

/-- **回程最后一段**（`1` 段已空、标记就在左邻）：两笔换位。 -/
theorem l1_last (l : List (Option Bool)) (b : Option Bool) (r : List (Option Bool)) :
    (ctStTM tab hL).run 2 ⟨.l1, l, some false, b :: r⟩
      = ⟨.rw, some true :: l, some false, r⟩ := by
  have hstep : (ctStTM tab hL).step ⟨.l1, l, some false, b :: r⟩
      = ⟨.gl, some true :: l, b, r⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l1_false]
    simp only [TM.move, blank_none]
  have hstep2 : (ctStTM tab hL).step ⟨.gl, some true :: l, b, r⟩
      = ⟨.rw, some true :: l, some false, r⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_gl]
    simp only [TM.move, blank_none]
  show (ctStTM tab hL).run 2 ⟨.l1, l, some false, b :: r⟩ = _
  rw [show (ctStTM tab hL).run 2 ⟨.l1, l, some false, b :: r⟩
      = (ctStTM tab hL).step ((ctStTM tab hL).step ⟨.l1, l, some false, b :: r⟩)
      from rfl, hstep, hstep2]

/-- `0^a ++ 0^b = 0^(a+b)`。 -/
theorem Zeros_add (a b : ℕ) : Zeros a ++ Zeros b = Zeros (a + b) := by
  induction a with
  | zero => rw [show 0 + b = b by omega]; exact List.nil_append _
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega,
      Zeros_cons (a + 1) (by omega), Zeros_cons (a + b + 1) (by omega),
      show a + 1 - 1 = a by omega, show a + b + 1 - 1 = a + b by omega,
      List.cons_append, ih]

/-- `(1^a ++ 0^L) ++ 0^b` 合并成 `1^a ++ 0^(L+b)`。 -/
theorem Ones_Zeros_shape (a L b : ℕ) :
    (Ones a ++ Zeros L) ++ Zeros b = Ones a ++ Zeros (L + b) := by
  rw [List.append_assoc, Zeros_add]

/-- `l1` 段 + `gl` 一步：标记右移一格、回到 `rw`。 -/
theorem l1_gl (M : ℕ) (l r : List (Option Bool)) :
    (ctStTM tab hL).run (M + 3)
      ⟨.l1, Ones M ++ (some false :: l), some true, some true :: r⟩
      = ⟨.rw, some true :: l, some false, Ones M ++ (some true :: r)⟩ := by
  have h1 := l1_phase (tab := tab) (hL := hL) (M := M) (l := l) (r := some true :: r)
  have hglr : (ctStTM tab hL).run 1
      ⟨.gl, some true :: l, some true, Ones M ++ (some true :: r)⟩
      = ⟨.rw, some true :: l, some false, Ones M ++ (some true :: r)⟩ := by
    rw [show (ctStTM tab hL).run 1
        ⟨.gl, some true :: l, some true, Ones M ++ (some true :: r)⟩
        = (ctStTM tab hL).step
        ⟨.gl, some true :: l, some true, Ones M ++ (some true :: r)⟩ from rfl,
      step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_gl]
    simp only [TM.move, blank_none]
  rw [show M + 3 = (M + 2) + 1 by omega, TM.run_add, h1, hglr]

/-- **回程**：`l0` 走到远端标记，换位后 `l1` 走回并右移标记，回到 `cfgLoop (k+1)`。 -/
theorem return_phase (m k : ℕ) (hk : k < m) :
    (ctStTM tab hL).run (m + tab.length + 2)
      ⟨.l0, Zeros (k + tab.length - 1) ++ (Ones (m - k) ++ (some false :: (Ones k ++ [none]))),
        some false, [some false]⟩
      = cfgLoop tab m (k + 1) := by
  have hstart : Zeros (k + tab.length - 1) ++ (Ones (m - k) ++ (some false :: (Ones k ++ [none])))
      = Zeros (k + tab.length - 1)
        ++ (some true :: (Ones (m - k - 1) ++ (some false :: (Ones k ++ [none])))) := by
    rw [Ones_cons (m - k) (by omega), List.cons_append]
  have hl0 : (ctStTM tab hL).run (k + tab.length)
      ⟨.l0, Zeros (k + tab.length - 1)
        ++ (some true :: (Ones (m - k - 1) ++ (some false :: (Ones k ++ [none])))),
        some false, [some false]⟩
      = ⟨.l0, Ones (m - k - 1) ++ (some false :: (Ones k ++ [none])), some true,
          Zeros (k + tab.length) ++ [some false]⟩ := by
    have h := l0_phase (tab := tab) (hL := hL) (N := k + tab.length - 1)
      (l := Ones (m - k - 1) ++ (some false :: (Ones k ++ [none]))) (r := [some false])
    rw [show k + tab.length - 1 + 1 = k + tab.length by omega] at h
    exact h
  rw [hstart]
  by_cases hM : m - k - 1 = 0
  · -- 紧贴：`k = m - 1`
    have hl : Ones (m - k - 1) ++ (some false :: (Ones k ++ [none]))
        = some false :: (Ones k ++ [none]) := by rw [hM]; rfl
    have hstep : (ctStTM tab hL).run 1
        ⟨.l0, some false :: (Ones k ++ [none]), some true,
          Zeros (k + tab.length) ++ [some false]⟩
        = ⟨.l1, Ones k ++ [none], some false,
            some true :: (Zeros (k + tab.length) ++ [some false])⟩ := by
      rw [show (ctStTM tab hL).run 1
          ⟨.l0, some false :: (Ones k ++ [none]), some true,
            Zeros (k + tab.length) ++ [some false]⟩
          = (ctStTM tab hL).step
          ⟨.l0, some false :: (Ones k ++ [none]), some true,
            Zeros (k + tab.length) ++ [some false]⟩ from rfl,
        step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l0_true]
      simp only [TM.move, blank_none]
    have hlast := l1_last (tab := tab) (hL := hL) (l := Ones k ++ [none]) (b := some true)
      (r := Zeros (k + tab.length) ++ [some false])
    rw [show m + tab.length + 2 = (k + tab.length) + (1 + 2) by omega,
      TM.run_add, hl0, TM.run_add, hl, hstep, hlast]
    rw [cfgLoop, show m - (k + 1) = m - k - 1 by omega, hM,
      Ones_Zeros_shape 0 (tab.length) (k + 1),
      show tab.length + (k + 1) = k + tab.length + 1 by omega,
      Zeros_cons_append (k + tab.length),
      show some true :: (Ones k ++ [none]) = Ones (k + 1) ++ [none] by
        rw [Ones_cons (k + 1) (by omega), show k + 1 - 1 = k by omega, List.cons_append]]
    rw [List.append_nil]
    rfl
  · -- 有间隔：`m - k - 1 ≥ 1`
    have hge : 1 ≤ m - k - 1 := by omega
    have hlr : Ones (m - k - 1) ++ (some false :: (Ones k ++ [none]))
        = some true :: (Ones (m - k - 2) ++ (some false :: (Ones k ++ [none]))) := by
      rw [Ones_cons (m - k - 1) hge, show m - k - 1 - 1 = m - k - 2 by omega,
        List.cons_append]
    have hstep : (ctStTM tab hL).run 1
        ⟨.l0, some true :: (Ones (m - k - 2) ++ (some false :: (Ones k ++ [none]))), some true,
          Zeros (k + tab.length) ++ [some false]⟩
        = ⟨.l1, Ones (m - k - 2) ++ (some false :: (Ones k ++ [none])), some true,
            some true :: (Zeros (k + tab.length) ++ [some false])⟩ := by
      rw [show (ctStTM tab hL).run 1
          ⟨.l0, some true :: (Ones (m - k - 2) ++ (some false :: (Ones k ++ [none]))), some true,
            Zeros (k + tab.length) ++ [some false]⟩
          = (ctStTM tab hL).step
          ⟨.l0, some true :: (Ones (m - k - 2) ++ (some false :: (Ones k ++ [none]))), some true,
            Zeros (k + tab.length) ++ [some false]⟩ from rfl,
        step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_l0_true]
      simp only [TM.move, blank_none]
    have hrest := l1_gl (tab := tab) (hL := hL) (M := m - k - 2)
      (l := Ones k ++ [none]) (r := Zeros (k + tab.length) ++ [some false])
    rw [show m + tab.length + 2 = (k + tab.length) + (1 + ((m - k - 2) + 3)) by omega,
      TM.run_add, hl0, TM.run_add, hlr, hstep, hrest]
    rw [cfgLoop, show m - (k + 1) = m - k - 1 by omega,
      Ones_cons_append (m - k - 2) (Zeros (k + tab.length) ++ [some false]),
      show m - k - 2 + 1 = m - k - 1 by omega,
      Ones_Zeros_shape (m - k - 1) (tab.length) (k + 1),
      show tab.length + (k + 1) = k + tab.length + 1 by omega,
      Zeros_cons_append (k + tab.length),
      show some true :: (Ones k ++ [none]) = Ones (k + 1) ++ [none] by
        rw [Ones_cons (k + 1) (by omega), show k + 1 - 1 = k by omega, List.cons_append]]
    rw [List.append_nil]

/-- **单轮**：`cfgLoop k → cfgLoop (k+1)`，`2m + 2L + 4` 步。 -/
theorem iter_phase (m k : ℕ) (hk : k < m) :
    (ctStTM tab hL).run (2 * m + 2 * tab.length + 4) (cfgLoop tab m k)
      = cfgLoop tab m (k + 1) := by
  rw [show 2 * m + 2 * tab.length + 4
      = (2 + (m + tab.length)) + (m + tab.length + 2) by omega,
    TM.run_add, rw2_phase m k hk, return_phase m k hk]

/-- **主循环**：`m` 轮，`cfgLoop 0 → cfgLoop m`。 -/
theorem loop_phase (m : ℕ) :
    ∀ k ≤ m, (ctStTM tab hL).run (k * (2 * m + 2 * tab.length + 4)) (cfgLoop tab m 0)
      = cfgLoop tab m k := by
  intro k
  induction k with
  | zero => intro _; rw [Nat.zero_mul]; rfl
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    rw [Nat.succ_mul, TM.run_add, ih (by omega), iter_phase m k hkm]

/-- **主循环（取满 `m` 轮）**。 -/
theorem loop_phase_full (m : ℕ) :
    (ctStTM tab hL).run (m * (2 * m + 2 * tab.length + 4)) (cfgLoop tab m 0)
      = cfgLoop tab m m :=
  loop_phase m m le_rfl

/-! ### 末相机械件：`fl` 覆盖占位块、`hk` 归位 -/

/-- `fl` 段机械行走：`n` 步、每步写 `tab` 的下一格；左文累积 `(tab.take (L-1)).drop i` 的反向。 -/
theorem fl_aux (n : ℕ) :
    ∀ (i : Fin tab.length), i.val + n = tab.length - 1 → ∀ (ls rs : List (Option Bool)),
      (ctStTM tab hL).run n ⟨.fl i, ls, some false, Zeros n ++ rs⟩
        = ⟨(.fl ⟨tab.length - 1, by omega⟩ : CtSt tab.length),
            ((tab.take (tab.length - 1)).drop i.val).reverse.map some ++ ls, some false, rs⟩ := by
  induction n with
  | zero =>
    intro i hi ls rs
    have hfin : i = ⟨tab.length - 1, by omega⟩ := Fin.ext (by omega)
    have hdrop : ((tab.take (tab.length - 1)).drop (tab.length - 1)) = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [hfin]
    simp only [TM.run, Zeros, List.replicate_zero, List.nil_append, hdrop, List.reverse_nil,
      List.map_nil]
  | succ n ih =>
    intro i hi ls rs
    have hlt : i.val + 1 < tab.length := by omega
    have hstep : (ctStTM tab hL).step ⟨.fl i, ls, some false, Zeros (n + 1) ++ rs⟩
        = ⟨.fl ⟨i.val + 1, hlt⟩, some (tab.get i) :: ls, some false, Zeros n ++ rs⟩ := by
      have hZ : Zeros (n + 1) = some false :: Zeros n := by
        rw [Zeros_cons (n + 1) (by omega), show n + 1 - 1 = n by omega]
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_fl_lt i hlt, hZ,
        List.cons_append]
      simp only [TM.move, blank_none]
    rw [show (ctStTM tab hL).run (n + 1) ⟨.fl i, ls, some false, Zeros (n + 1) ++ rs⟩
        = (ctStTM tab hL).run n
          ((ctStTM tab hL).step ⟨.fl i, ls, some false, Zeros (n + 1) ++ rs⟩) from rfl,
      hstep, ih ⟨i.val + 1, hlt⟩ (by simp only [Fin.val_mk]; omega) (some (tab.get i) :: ls) rs]
    have hW : i.val < (tab.take (tab.length - 1)).length := by
      rw [List.length_take]; omega
    have hcons : (tab.take (tab.length - 1)).drop i.val
        = (tab.take (tab.length - 1))[i.val] :: (tab.take (tab.length - 1)).drop (i.val + 1) :=
      List.drop_eq_getElem_cons hW
    have hge : (tab.take (tab.length - 1))[i.val] = tab.get i := by
      rw [List.getElem_take, List.get_eq_getElem]
    rw [hcons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append, hge]

/-- `fl` 末笔：写最后一格、左移进 `hk`。 -/
theorem fl_last (ls' : List (Option Bool)) (b : Option Bool) (rs : List (Option Bool)) :
    (ctStTM tab hL).run 1
      ⟨(.fl ⟨tab.length - 1, by omega⟩ : CtSt tab.length), b :: ls', some false, rs⟩
      = ⟨.hk, ls', b, some (tab.get ⟨tab.length - 1, by omega⟩) :: rs⟩ := by
  rw [show (ctStTM tab hL).run 1
        ⟨(.fl ⟨tab.length - 1, by omega⟩ : CtSt tab.length), b :: ls', some false, rs⟩
      = (ctStTM tab hL).step
        ⟨(.fl ⟨tab.length - 1, by omega⟩ : CtSt tab.length), b :: ls', some false, rs⟩ from rfl,
    step_of _ (by rintro h; cases h) (by rintro h; cases h),
    δ_fl_last ⟨tab.length - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)]
  simp only [TM.move, blank_none]

/-- `hk` 首步（左邻就是空白）：两笔到接受。 -/
theorem hk_nil (a : Option Bool) (ha : a ≠ none) (r : List (Option Bool)) :
    (ctStTM tab hL).run 2 ⟨.hk, [none], a, r⟩ = ⟨.acc, [none], a, r⟩ := by
  have h1 : (ctStTM tab hL).step ⟨.hk, [none], a, r⟩ = ⟨.hk, [], none, a :: r⟩ := by
    cases a with
    | none => exact absurd rfl ha
    | some b =>
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some b]
      simp only [TM.move, blank_none]
  have h2 : (ctStTM tab hL).step ⟨.hk, ([] : List (Option Bool)), none, a :: r⟩
      = ⟨.acc, [none], a, r⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_none]
    simp only [TM.move, blank_none]
  rw [show (ctStTM tab hL).run 2 ⟨.hk, [none], a, r⟩
      = (ctStTM tab hL).step ((ctStTM tab hL).step ⟨.hk, [none], a, r⟩) from rfl, h1, h2]

/-- `hk` 段：`1` 块非空时左行归位，`ls' ++ [z]` 全非空 ⇒ `ls'.length + 3` 步到接受。 -/
theorem hk_phase (ls' : List (Option Bool)) (z a : Option Bool) (hz : z ≠ none) (ha : a ≠ none)
    (r : List (Option Bool)) (hne : ∀ x ∈ ls', x ≠ none) :
    (ctStTM tab hL).run (ls'.length + 3) ⟨.hk, (ls' ++ [z]) ++ [none], a, r⟩
      = ⟨.acc, [none], z, ls'.reverse ++ a :: r⟩ := by
  induction ls' generalizing a r with
  | nil =>
    have h1 : (ctStTM tab hL).step ⟨.hk, [z, none], a, r⟩ = ⟨.hk, [none], z, a :: r⟩ := by
      cases a with
      | none => exact absurd rfl ha
      | some b =>
        cases z with
        | none => exact absurd rfl hz
        | some c =>
          rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some b]
          simp only [TM.move, blank_none]
    have h2 : (ctStTM tab hL).step ⟨.hk, [none], z, a :: r⟩ = ⟨.hk, [], none, z :: a :: r⟩ := by
      cases z with
      | none => exact absurd rfl hz
      | some c =>
        rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some c]
        simp only [TM.move, blank_none]
    have h3 : (ctStTM tab hL).step ⟨.hk, ([] : List (Option Bool)), none, z :: a :: r⟩
        = ⟨.acc, [none], z, a :: r⟩ := by
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_none]
      simp only [TM.move, blank_none]
    have e : ((([] : List (Option Bool)) ++ [z]) ++ [none]) = [z, none] := rfl
    rw [e, show ([] : List (Option Bool)).length + 3 = 3 from rfl]
    rw [show (ctStTM tab hL).run 3 ⟨.hk, [z, none], a, r⟩
        = (ctStTM tab hL).step ((ctStTM tab hL).step
            ((ctStTM tab hL).step ⟨.hk, [z, none], a, r⟩)) from rfl, h1, h2, h3]
    rfl
  | cons x t ih =>
    have hx : x ≠ none := hne x (List.mem_cons_self ..)
    have hne' : ∀ y ∈ t, y ≠ none := fun y hy => hne y (List.mem_cons_of_mem _ hy)
    have h1gen : ∀ (a' : Option Bool), a' ≠ none →
        (ctStTM tab hL).step ⟨.hk, x :: ((t ++ [z]) ++ [none]), a', r⟩
          = ⟨.hk, (t ++ [z]) ++ [none], x, a' :: r⟩ := by
      intro a' ha'
      cases a' with
      | none => exact absurd rfl ha'
      | some b =>
        cases x with
        | none => exact absurd rfl hx
        | some c =>
          rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some b]
          simp only [TM.move, blank_none]
    have h1 := h1gen a ha
    have e : (((x :: t) ++ [z]) ++ [none]) = x :: ((t ++ [z]) ++ [none]) := rfl
    rw [e, show ((x :: t).length + 3) = 1 + (t.length + 3) by
        simp only [List.length_cons]; omega,
      TM.run_add,
      show (ctStTM tab hL).run 1 ⟨.hk, x :: ((t ++ [z]) ++ [none]), a, r⟩
        = (ctStTM tab hL).step ⟨.hk, x :: ((t ++ [z]) ++ [none]), a, r⟩ from rfl, h1,
      ih x hx (a :: r) hne']
    cases t with
    | nil => rfl
    | cons y u =>
      rw [show (x :: y :: u).reverse = u.reverse ++ [y, x] by
          rw [List.reverse_cons, List.reverse_cons, List.append_assoc]; rfl,
        List.reverse_cons, List.append_assoc, List.append_assoc]
      rfl

theorem Ones_eq_append (n : ℕ) (h : 1 ≤ n) : Ones n = Ones (n - 1) ++ [some true] := by
  show List.replicate n (some true) = List.replicate (n - 1) (some true) ++ [some true]
  conv_lhs => rw [show n = (n - 1) + 1 by omega]
  rw [List.replicate_succ']

theorem map_some_ne_none (A : List Bool) : ∀ x ∈ A.map some, x ≠ none := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  simp

theorem hk_left_pos (X : List (Option Bool)) (m : ℕ) (h : 1 ≤ m) :
    X ++ (some false :: (Ones m ++ [none]))
      = ((X ++ [some false]) ++ Ones (m - 1) ++ [some true]) ++ [none] := by
  rw [Ones_eq_append m h]
  simp only [List.cons_append, List.append_assoc]
  rfl

theorem hk_left_zero (X : List (Option Bool)) :
    X ++ (some false :: (Ones 0 ++ [none])) = (X ++ [some false]) ++ [none] := by
  rw [List.append_assoc]; rfl

theorem tab_split_two (h : 2 ≤ tab.length) (i : Fin tab.length) (hi : i.val = tab.length - 2)
    (j : Fin tab.length) (hj : j.val = tab.length - 1) :
    tab = tab.take (tab.length - 2) ++ [tab.get i, tab.get j] := by
  have h1 : tab = tab.take (tab.length - 1) ++ [tab.get ⟨tab.length - 1, by omega⟩] := by
    have hh := List.take_append_getElem (l := tab) (i := tab.length - 1) (by omega)
    rw [show tab.length - 1 + 1 = tab.length by omega, List.take_length] at hh
    exact hh.symm
  have h2 : tab.take (tab.length - 1) =
      tab.take (tab.length - 2) ++ [tab.get ⟨tab.length - 2, by omega⟩] := by
    have hh := List.take_append_getElem (l := tab) (i := tab.length - 2) (by omega)
    rw [show tab.length - 2 + 1 = tab.length - 1 by omega] at hh
    exact hh.symm
  have hii : (⟨tab.length - 2, by omega⟩ : Fin tab.length) = i := Fin.ext hi.symm
  have hjj : (⟨tab.length - 1, by omega⟩ : Fin tab.length) = j := Fin.ext hj.symm
  calc tab = tab.take (tab.length - 1) ++ [tab.get ⟨tab.length - 1, by omega⟩] := h1
    _ = (tab.take (tab.length - 2) ++ [tab.get ⟨tab.length - 2, by omega⟩])
          ++ [tab.get ⟨tab.length - 1, by omega⟩] := by rw [h2]
    _ = tab.take (tab.length - 2) ++ [tab.get i, tab.get j] := by
        rw [hii, hjj]
        rw [List.append_assoc]
        rfl

theorem tab_eq_single_get (h : tab.length = 1) (i : Fin tab.length) (hi : i.val = 0) :
    tab = [tab.get i] := by
  cases tab with
  | nil => simp at h
  | cons b t =>
    cases t with
    | nil =>
      have hi' : i = ⟨0, by omega⟩ := Fin.ext (by simpa using hi)
      rw [hi']
      rfl
    | cons c u => simp at h

theorem tab_map_single_cons (h : tab.length = 1) (i : Fin tab.length) (hi : i.val = 0)
    (Z : List (Option Bool)) : some (tab.get i) :: Z = tab.map some ++ Z := by
  cases tab with
  | nil => simp at h
  | cons b t =>
    cases t with
    | nil =>
      have hi' : i = ⟨0, by omega⟩ := Fin.ext (by simpa using hi)
      rw [hi']
      rfl
    | cons c u => simp at h

theorem tab_map_eq (h : 2 ≤ tab.length) (i : Fin tab.length) (hi : i.val = tab.length - 2)
    (j : Fin tab.length) (hj : j.val = tab.length - 1) :
    tab.map some = (tab.take (tab.length - 2)).map some ++ [some (tab.get i), some (tab.get j)] := by
  conv_lhs => rw [tab_split_two h i hi j hj]
  simp only [List.map_append, List.map_cons, List.map_nil]

theorem tab_map_drop_two (h : 2 ≤ tab.length) (i : Fin tab.length) (hi : i.val = tab.length - 2)
    (j : Fin tab.length) (hj : j.val = tab.length - 1) (Z : List (Option Bool)) :
    (tab.take (tab.length - 2)).map some ++ some (tab.get i) :: some (tab.get j) :: Z
      = tab.map some ++ Z := by
  rw [tab_map_eq h i hi j hj]
  rw [List.append_assoc]
  rfl

theorem tab_map_single_nil (h : tab.length = 1) (i : Fin tab.length) (hi : i.val = 0) :
    some (tab.get i) :: Zeros 0 = tab.map some := by
  have h1 := tab_map_single_cons h i hi (Zeros 0)
  have h2 : tab.map some ++ Zeros 0 = tab.map some := by
    rw [show Zeros 0 = ([] : List (Option Bool)) from rfl, List.append_nil]
  exact h1.trans h2

theorem tab_map_drop_two_nil (h : 2 ≤ tab.length) (i : Fin tab.length) (hi : i.val = tab.length - 2)
    (j : Fin tab.length) (hj : j.val = tab.length - 1) :
    (tab.take (tab.length - 2)).map some ++ some (tab.get i) :: some (tab.get j) :: Zeros 0
      = tab.map some := by
  have h1 := tab_map_drop_two h i hi j hj (Zeros 0)
  have h2 : tab.map some ++ Zeros 0 = tab.map some := by
    rw [show Zeros 0 = ([] : List (Option Bool)) from rfl, List.append_nil]
  exact h1.trans h2

theorem contentOf_succ (m : ℕ) :
    contentOf tab (m + 1) =
      true :: (List.replicate m true ++ [false] ++ tab ++ List.replicate (m + 1) false) := by
  show List.replicate (m + 1) true ++ [false] ++ tab ++ List.replicate (m + 1) false = _
  rw [List.replicate_succ]
  simp only [List.cons_append]

theorem contentOf_head! {m : ℕ} (h : 1 ≤ m) : (contentOf tab m).head! = true := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [contentOf_succ]
  rfl

theorem contentOf_tail_map {m : ℕ} (h : 1 ≤ m) :
    (contentOf tab m).tail.map some = Ones (m - 1) ++ [some false] ++ tab.map some ++ Zeros m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [contentOf_succ, List.tail_cons]
  show (List.replicate m' true ++ [false] ++ tab ++ List.replicate (m' + 1) false).map some
    = Ones (m' + 1 - 1) ++ [some false] ++ tab.map some ++ Zeros (m' + 1)
  rw [show m' + 1 - 1 = m' by omega]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_replicate,
    List.replicate_succ, Ones, Zeros]

theorem contentOf_zero : contentOf tab 0 = false :: tab := by
  show List.replicate 0 true ++ [false] ++ tab ++ List.replicate 0 false = false :: tab
  simp

theorem contentOf_zero_tail : (contentOf tab 0).tail.map some = tab.map some := by
  rw [contentOf_zero]; rfl

theorem contentOf_zero_head! : (contentOf tab 0).head! = false := by
  rw [contentOf_zero]; rfl

theorem fl_local (m : ℕ) :
    (ctStTM tab hL).run (tab.length + 1) (cfgLoop tab m m) =
      ⟨(.fl ⟨tab.length - 1, by omega⟩ : CtSt tab.length),
        ((tab.take (tab.length - 1)).reverse.map some) ++ (some false :: (Ones m ++ [none])),
        some false, Zeros m⟩ := by
  have hZ : Zeros tab.length ++ Zeros m = some false :: (Zeros (tab.length - 1) ++ Zeros m) := by
    rw [Zeros_cons tab.length hL, List.cons_append]
  have hcfg : cfgLoop tab m m = ⟨.rw, Ones m ++ [none], some false, Zeros tab.length ++ Zeros m⟩ := by
    rw [cfgLoop, Nat.sub_self]
    rfl
  have hs1 : (ctStTM tab hL).run 1 (cfgLoop tab m m) =
      ⟨.ck, some false :: (Ones m ++ [none]), some false, Zeros (tab.length - 1) ++ Zeros m⟩ := by
    rw [run_one, hcfg, step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_rw, hZ]
    simp only [TM.move]
  have hs2 : (ctStTM tab hL).run 1
      ⟨.ck, some false :: (Ones m ++ [none]), some false, Zeros (tab.length - 1) ++ Zeros m⟩ =
      ⟨.fl ⟨0, hL⟩, some false :: (Ones m ++ [none]), some false,
        Zeros (tab.length - 1) ++ Zeros m⟩ := by
    rw [run_one, step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_ck_false]
    simp only [TM.move]
  have hpre : (ctStTM tab hL).run 2 (cfgLoop tab m m) =
      ⟨.fl ⟨0, hL⟩, some false :: (Ones m ++ [none]), some false,
        Zeros (tab.length - 1) ++ Zeros m⟩ := by
    rw [show 2 = 1 + 1 by omega, TM.run_add, hs1, hs2]
  have hfl := fl_aux (tab := tab) (hL := hL) (n := tab.length - 1) ⟨0, hL⟩ (by simp)
    (some false :: (Ones m ++ [none])) (Zeros m)
  have hfl' : (ctStTM tab hL).run (tab.length - 1)
      ⟨.fl ⟨0, hL⟩, some false :: (Ones m ++ [none]), some false,
        Zeros (tab.length - 1) ++ Zeros m⟩ =
      ⟨(.fl ⟨tab.length - 1, by omega⟩ : CtSt tab.length),
        ((tab.take (tab.length - 1)).reverse.map some) ++ (some false :: (Ones m ++ [none])),
        some false, Zeros m⟩ := by
    rw [hfl, List.drop_zero]
  rw [show tab.length + 1 = 2 + (tab.length - 1) by omega, TM.run_add, hpre, hfl']

theorem hk_pre_nil (a : Option Bool) (ha : a ≠ none) (r : List (Option Bool)) :
    (ctStTM tab hL).run 1 ⟨.hk, [none], a, r⟩ = ⟨.hk, [], none, a :: r⟩ := by
  have h1 : (ctStTM tab hL).step ⟨.hk, [none], a, r⟩ = ⟨.hk, [], none, a :: r⟩ := by
    cases a with
    | none => exact absurd rfl ha
    | some b =>
      rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some b]
      simp only [TM.move, blank_none]
  rw [show (ctStTM tab hL).run 1 ⟨.hk, [none], a, r⟩
      = (ctStTM tab hL).step ⟨.hk, [none], a, r⟩ from rfl, h1]

theorem hk_pre (ls' : List (Option Bool)) (z a : Option Bool) (hz : z ≠ none) (ha : a ≠ none)
    (r : List (Option Bool)) (hne : ∀ x ∈ ls', x ≠ none) :
    (ctStTM tab hL).run (ls'.length + 2) ⟨.hk, (ls' ++ [z]) ++ [none], a, r⟩
      = ⟨.hk, [], none, z :: (ls'.reverse ++ a :: r)⟩ := by
  induction ls' generalizing a r with
  | nil =>
    have h1 : (ctStTM tab hL).step ⟨.hk, [z, none], a, r⟩ = ⟨.hk, [none], z, a :: r⟩ := by
      cases a with
      | none => exact absurd rfl ha
      | some b =>
        cases z with
        | none => exact absurd rfl hz
        | some c =>
          rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some b]
          simp only [TM.move, blank_none]
    have h2 : (ctStTM tab hL).step ⟨.hk, [none], z, a :: r⟩ = ⟨.hk, [], none, z :: a :: r⟩ := by
      cases z with
      | none => exact absurd rfl hz
      | some c =>
        rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some c]
        simp only [TM.move, blank_none]
    have e : ((([] : List (Option Bool)) ++ [z]) ++ [none]) = [z, none] := rfl
    rw [e, show ([] : List (Option Bool)).length + 2 = 1 + 1 from rfl, TM.run_add,
      show (ctStTM tab hL).run 1 ⟨.hk, [z, none], a, r⟩
        = (ctStTM tab hL).step ⟨.hk, [z, none], a, r⟩ from rfl, h1,
      show (ctStTM tab hL).run 1 ⟨.hk, [none], z, a :: r⟩
        = (ctStTM tab hL).step ⟨.hk, [none], z, a :: r⟩ from rfl, h2]
    rfl
  | cons x t ih =>
    have hx : x ≠ none := hne x (List.mem_cons_self ..)
    have hne' : ∀ y ∈ t, y ≠ none := fun y hy => hne y (List.mem_cons_of_mem _ hy)
    have h1gen : ∀ (a' : Option Bool), a' ≠ none →
        (ctStTM tab hL).step ⟨.hk, x :: ((t ++ [z]) ++ [none]), a', r⟩
          = ⟨.hk, (t ++ [z]) ++ [none], x, a' :: r⟩ := by
      intro a' ha'
      cases a' with
      | none => exact absurd rfl ha'
      | some b =>
        cases x with
        | none => exact absurd rfl hx
        | some c =>
          rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_some b]
          simp only [TM.move, blank_none]
    have h1 := h1gen a ha
    have e : (((x :: t) ++ [z]) ++ [none]) = x :: ((t ++ [z]) ++ [none]) := rfl
    rw [e, show ((x :: t).length + 2) = 1 + (t.length + 2) by
        simp only [List.length_cons]; omega,
      TM.run_add,
      show (ctStTM tab hL).run 1 ⟨.hk, x :: ((t ++ [z]) ++ [none]), a, r⟩
        = (ctStTM tab hL).step ⟨.hk, x :: ((t ++ [z]) ++ [none]), a, r⟩ from rfl, h1,
      ih x hx (a :: r) hne']
    cases t with
    | nil => rfl
    | cons y u =>
      rw [show (x :: y :: u).reverse = u.reverse ++ [y, x] by
          rw [List.reverse_cons, List.reverse_cons, List.append_assoc]; rfl,
        List.reverse_cons, List.append_assoc, List.append_assoc]
      rfl

/-- 末相前半 + `fl` 末笔 + `hk` 走到倒数第二步：`m + 2L + 2` 步，停在 `⟨.hk, [], none, 内容⟩`。 -/
theorem final_aux (m : ℕ) :
    ∀ A : List Bool, A = (tab.take (tab.length - 1)).reverse →
      (ctStTM tab hL).run (m + 2 * tab.length + 2) (cfgLoop tab m m)
        = ⟨.hk, [], none, ↑(contentOf tab m).head! :: (contentOf tab m).tail.map some⟩ := by
  intro A hA
  have hfl := fl_local (tab := tab) (hL := hL) m
  rw [← hA] at hfl
  cases A with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hfl
    have hL1 : tab.length = 1 := by
      have hlen : tab.length - 1 = 0 := by
        have h0 : (tab.take (tab.length - 1)).reverse = [] := hA.symm
        have h1 : (tab.take (tab.length - 1)).length = 0 := by
          rw [← List.length_reverse, h0]; rfl
        rwa [List.length_take_of_le (Nat.sub_le _ _)] at h1
      have hle : tab.length ≤ 1 := Nat.sub_eq_zero_iff_le.mp hlen
      omega
    have hlast := fl_last (tab := tab) (hL := hL) (Ones m ++ [none]) (some false) (Zeros m)
    have hstep : (ctStTM tab hL).run (tab.length + 2) (cfgLoop tab m m) =
        ⟨.hk, Ones m ++ [none], some false,
          some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros m⟩ := by
      rw [show tab.length + 2 = (tab.length + 1) + 1 by omega, TM.run_add, hfl, hlast]
    by_cases hm : m = 0
    · subst hm
      have hstep' : (ctStTM tab hL).run (tab.length + 2) (cfgLoop tab 0 0) =
          ⟨.hk, [none], some false, [some (tab.get ⟨tab.length - 1, by omega⟩)]⟩ := by
        rw [hstep]
        simp only [Ones, Zeros, List.replicate_zero, List.nil_append]
      have hnil := hk_pre_nil (tab := tab) (hL := hL) (some false) (by simp)
        [some (tab.get ⟨tab.length - 1, by omega⟩)]
      rw [show 0 + 2 * tab.length + 2 = (tab.length + 2) + 1 by rw [hL1],
        TM.run_add, hstep', hnil]
      rw [contentOf_zero_head!, contentOf_zero_tail]
      refine congrArg (fun r : List (Option Bool) => ({ state := CtSt.hk, left := [], head := (none : Option Bool), right := r } : Cfg (CtSt tab.length) (Option Bool))) ?_
      exact congrArg (some false :: ·)
        (tab_map_single_nil hL1 ⟨tab.length - 1, by omega⟩ (by omega))
    · have hm1 : 1 ≤ m := by omega
      have hstep' : (ctStTM tab hL).run (tab.length + 2) (cfgLoop tab m m) =
          ⟨.hk, (Ones (m - 1) ++ [some true]) ++ [none], some false,
            some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros m⟩ := by
        rw [hstep, Ones_eq_append m hm1]
      have hhk := hk_pre (tab := tab) (hL := hL) (Ones (m - 1)) (some true) (some false)
        (by simp) (by simp) (some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros m)
        (ones_ne_none (m - 1))
      rw [show m + 2 * tab.length + 2
          = (tab.length + 2) + ((Ones (m - 1)).length + 2) by
        rw [hL1, show (Ones (m - 1)).length = m - 1 by simp [Ones]]
        omega, TM.run_add, hstep', hhk]
      rw [contentOf_head! hm1, contentOf_tail_map hm1]
      refine congrArg (fun r : List (Option Bool) => ({ state := CtSt.hk, left := [], head := (none : Option Bool), right := r } : Cfg (CtSt tab.length) (Option Bool))) ?_
      rw [show (Ones (m - 1)).reverse = Ones (m - 1) by simp [Ones]]
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
        using congrArg (some true :: ·)
          (congrArg (fun t => Ones (m - 1) ++ some false :: t)
            (tab_map_single_cons hL1 ⟨tab.length - 1, by omega⟩ (by omega) (Zeros m)))
  | cons a A' =>
    have hne : tab.take (tab.length - 1) ≠ [] := by
      intro h0
      rw [h0, List.reverse_nil] at hA
      exact List.cons_ne_nil a A' hA
    have hL2 : 2 ≤ tab.length := by
      have hlen : (tab.take (tab.length - 1)).length ≠ 0 :=
        fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
      rw [List.length_take_of_le (Nat.sub_le _ _)] at hlen
      have h1 : 1 ≤ tab.length - 1 := Nat.one_le_iff_ne_zero.mpr hlen
      have h2 : tab.length - 1 ≤ tab.length := Nat.sub_le _ _
      omega
    have hsplit : (tab.take (tab.length - 1)).reverse =
        tab.get ⟨tab.length - 2, by omega⟩ :: (tab.take (tab.length - 2)).reverse := by
      have h2 : tab.take (tab.length - 1) =
          tab.take (tab.length - 2) ++ [tab.get ⟨tab.length - 2, by omega⟩] := by
        have := List.take_append_getElem (l := tab) (i := tab.length - 2) (by omega)
        rw [show tab.length - 2 + 1 = tab.length - 1 by omega] at this
        exact this.symm
      rw [h2, List.reverse_append, List.reverse_singleton]
      rfl
    obtain ⟨ha, hA'⟩ := List.cons.inj (hA.trans hsplit)
    have hArev : tab.take (tab.length - 2) = A'.reverse := by
      rw [hA', List.reverse_reverse]
    simp only [List.map_cons, List.cons_append] at hfl
    have hlast := fl_last (tab := tab) (hL := hL)
      (A'.map some ++ (some false :: (Ones m ++ [none]))) (some a) (Zeros m)
    have hstep : (ctStTM tab hL).run (tab.length + 2) (cfgLoop tab m m) =
        ⟨.hk, A'.map some ++ (some false :: (Ones m ++ [none])), some a,
          some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros m⟩ := by
      rw [show tab.length + 2 = (tab.length + 1) + 1 by omega, TM.run_add, hfl, hlast]
    by_cases hm : m = 0
    · subst hm
      have hstep' : (ctStTM tab hL).run (tab.length + 2) (cfgLoop tab 0 0) =
          ⟨.hk, (A'.map some ++ [some false]) ++ [none], some a,
            some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros 0⟩ := by
        rw [hstep, hk_left_zero (A'.map some)]
      have hhk := hk_pre (tab := tab) (hL := hL) (A'.map some) (some false) (some a)
        (by simp) (by simp) (some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros 0)
        (map_some_ne_none A')
      have hAlen : A'.length = tab.length - 2 := by
        rw [hA', List.length_reverse, List.length_take_of_le (Nat.sub_le _ _)]
      rw [show 0 + 2 * tab.length + 2
          = (tab.length + 2) + ((A'.map some).length + 2) by
        simp only [List.length_map, hAlen]; omega, TM.run_add, hstep', hhk]
      rw [contentOf_zero_head!, contentOf_zero_tail]
      refine congrArg (fun r : List (Option Bool) => ({ state := CtSt.hk, left := [], head := (none : Option Bool), right := r } : Cfg (CtSt tab.length) (Option Bool))) ?_
      rw [show (A'.map some).reverse = A'.reverse.map some by rw [List.map_reverse]]
      rw [← hArev, ha]
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
        using congrArg (some false :: ·)
          (tab_map_drop_two_nil hL2 ⟨tab.length - 2, by omega⟩ rfl ⟨tab.length - 1, by omega⟩ rfl)
    · have hm1 : 1 ≤ m := by omega
      have hstep' : (ctStTM tab hL).run (tab.length + 2) (cfgLoop tab m m) =
          ⟨.hk, ((A'.map some ++ [some false]) ++ Ones (m - 1) ++ [some true]) ++ [none],
            some a, some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros m⟩ := by
        rw [hstep, hk_left_pos (A'.map some) m hm1]
      have hneA : ∀ x ∈ A'.map some ++ [some false] ++ Ones (m - 1), x ≠ none := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact map_some_ne_none A' x h2
          · rw [List.mem_singleton] at h2; subst h2; simp
        · exact ones_ne_none _ x h1
      have hhk := hk_pre (tab := tab) (hL := hL) (A'.map some ++ [some false] ++ Ones (m - 1))
        (some true) (some a) (by simp) (by simp)
        (some (tab.get ⟨tab.length - 1, by omega⟩) :: Zeros m) hneA
      have hAlen : A'.length = tab.length - 2 := by
        rw [hA', List.length_reverse, List.length_take_of_le (Nat.sub_le _ _)]
      rw [show m + 2 * tab.length + 2
          = (tab.length + 2)
              + ((A'.map some ++ [some false] ++ Ones (m - 1)).length + 2) by
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
          Ones, List.length_replicate, hAlen]
        omega, TM.run_add, hstep', hhk]
      rw [contentOf_head! hm1, contentOf_tail_map hm1]
      refine congrArg (fun r : List (Option Bool) => ({ state := CtSt.hk, left := [], head := (none : Option Bool), right := r } : Cfg (CtSt tab.length) (Option Bool))) ?_
      rw [show (A'.map some ++ [some false] ++ Ones (m - 1)).reverse
          = Ones (m - 1) ++ [some false] ++ A'.reverse.map some by
          rw [List.reverse_append, List.reverse_append, List.reverse_singleton,
            show (A'.map some).reverse = A'.reverse.map some by rw [List.map_reverse],
            show (Ones (m - 1)).reverse = Ones (m - 1) by simp [Ones],
            List.append_assoc]]
      rw [← hArev, ha]
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
        using congrArg (some true :: ·)
          (congrArg (fun t => Ones (m - 1) ++ [some false] ++ t)
            (tab_map_drop_two hL2 ⟨tab.length - 2, by omega⟩ rfl ⟨tab.length - 1, by omega⟩ rfl
              (Zeros m)))

/-- **末相倒数第二步**：`m + 2L + 2` 步后停在 `hk`，头在内容首符号上。 -/
theorem final_pre (m : ℕ) :
    (ctStTM tab hL).run (m + 2 * tab.length + 2) (cfgLoop tab m m)
      = ⟨.hk, [], none, ↑(contentOf tab m).head! :: (contentOf tab m).tail.map some⟩ :=
  final_aux m _ rfl

/-- `hk` 最后一笔：左邻空白 ⇒ 接受。 -/
theorem hk_finish (z : Option Bool) (ha : z ≠ none) (R : List (Option Bool)) :
    (ctStTM tab hL).run 1 ⟨.hk, [], none, z :: R⟩ = ⟨.acc, [none], z, R⟩ := by
  have h1 : (ctStTM tab hL).step ⟨.hk, ([] : List (Option Bool)), none, z :: R⟩
      = ⟨.acc, [none], z, R⟩ := by
    rw [step_of _ (by rintro h; cases h) (by rintro h; cases h), δ_hk_none]
    simp only [TM.move, blank_none]
  rw [show (ctStTM tab hL).run 1 ⟨.hk, [], none, z :: R⟩
      = (ctStTM tab hL).step ⟨.hk, [], none, z :: R⟩ from rfl, h1]

/-- **末相整段**：`cfgLoop m m →` 接受态，`m + 2L + 3` 步。 -/
theorem final_phase (m : ℕ) :
    (ctStTM tab hL).run (m + 2 * tab.length + 3) (cfgLoop tab m m)
      = ⟨.acc, [none], ↑(contentOf tab m).head!, (contentOf tab m).tail.map some⟩ := by
  have h1 := final_pre (tab := tab) (hL := hL) m
  have h2 : (↑(contentOf tab m).head! : Option Bool) ≠ none := by
    cases m with
    | zero => rw [contentOf_zero_head!]; simp
    | succ k => rw [contentOf_head! (Nat.succ_le_succ (Nat.zero_le k))]; simp
  rw [show m + 2 * tab.length + 3 = (m + 2 * tab.length + 2) + 1 by omega, TM.run_add, h1,
    hk_finish (tab := tab) (hL := hL) (↑(contentOf tab m).head!) h2
      ((contentOf tab m).tail.map some)]

/-- **整机走带**：`startCfg` 跑 `ctSteps L m` 步到接受态、终带 = 内容。 -/
theorem ct_run (m : ℕ) :
    (ctStTM tab hL).run (ctSteps tab.length m) (startCfg tab hL m)
      = ⟨.acc, [none], ↑(contentOf tab m).head!, (contentOf tab m).tail.map some⟩ := by
  have hsp : ctSteps tab.length m
      = (2 * m + 2 * tab.length + 3)
        + (m * (2 * m + 2 * tab.length + 4) + (m + 2 * tab.length + 3)) := by
    simp only [ctSteps, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    omega
  rw [hsp, TM.run_add, phase0]
  rw [show (⟨.rw, [none], some false, Ones m ++ Zeros tab.length⟩ :
      Cfg (CtSt tab.length) (Option Bool)) = cfgLoop tab m 0 from by simp [cfgLoop, Ones, Zeros]]
  rw [TM.run_add, loop_phase_full, final_phase]

end Loop

/-! ### 真机数值校验（`decide`） -/



/-! ## 7. 空间账：整趟 `ctSteps` 步内 `space ≤ 2m + (L+2)` -/

section Space

variable {tab : List Bool} {hL : 0 < tab.length}

/-- 单步不缩带（本地重述，免依赖 `SpaceBoundTM`）。 -/
theorem ct_step_space_ge {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    c.space ≤ (M.step c).space := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · rw [TM.step, if_pos h]
  · rcases hδ : M.δ q a with ⟨s, g, d⟩
    rw [TM.step, if_neg h, hδ]
    cases d with
    | stay => simp [TM.move, Cfg.space]
    | left =>
      cases l with
      | nil => simp [TM.move, Cfg.space] <;> omega
      | cons b l' => simp [TM.move, Cfg.space] <;> omega
    | right =>
      cases r with
      | nil => simp [TM.move, Cfg.space] <;> omega
      | cons b r' => simp [TM.move, Cfg.space] <;> omega

/-- `space` 沿 `run` 单调不减（本地重述）。 -/
theorem ct_run_space_mono {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    ∀ {i t : ℕ}, i ≤ t → (M.run i c).space ≤ (M.run t c).space := by
  intro i t h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (M.run (i + (d + 1)) c) = M.step (M.run (i + d) c) := by
      rw [show i + (d + 1) = i + d + 1 by omega, TM.run_add]
      rfl
    rw [h1]
    exact le_trans ih (ct_step_space_ge M (M.run (i + d) c))

/-- **空间界**：`ctStTM` 在 `ctSteps L m` 步内的任一时刻，带子占用 `≤ 2m + (L+2)`。 -/
theorem ct_space (m j : ℕ) (hj : j ≤ ctSteps tab.length m) :
    ((ctStTM tab hL).run j (startCfg tab hL m)).space
      ≤ 2 * m + (tab.length + 2) := by
  refine le_trans (ct_run_space_mono (ctStTM tab hL) (startCfg tab hL m) hj) ?_
  rw [ct_run]
  show 2 + ((contentOf tab m).tail.map some).length ≤ 2 * m + (tab.length + 2)
  have hlen : ((contentOf tab m).tail.map some).length = 2 * m + tab.length := by
    rw [List.length_map, List.length_tail]
    have hc : (contentOf tab m).length = 2 * m + tab.length + 1 := by
      simp [contentOf, List.length_append, List.length_replicate, Nat.mul_comm,
        Nat.mul_left_comm, Nat.mul_assoc] <;> omega
    omega
  omega

end Space

/-! ### 真机数值校验（`decide`） -/

/-- 三元组比较（`Triple` 没有 `DecidableEq`）。 -/
def tripleEq (a b : Triple) : Bool :=
  decide (a.left = b.left) && decide (a.head = b.head) && decide (a.right = b.right)

/-- 去掉两端空白（只用于数值校验）。 -/
def normTape (l : List (Option Bool)) : List (Option Bool) :=
  let a := l.dropWhile (fun x => x == none)
  (a.reverse.dropWhile (fun x => x == none)).reverse

def checkOut (tab : List Bool) (hL : 0 < tab.length) (m : ℕ) : Bool :=
  let M := ctStTM tab hL
  let c := M.run (ctSteps tab.length m) (startCfg tab hL m)
  (c.state == CtSt.acc) &&
    decide (normTape (c.left.reverse ++ c.head :: c.right) = normTape (up (contentOf tab m)))

#eval checkOut [false] (by decide) 0
#eval checkOut [false] (by decide) 1
#eval checkOut [false] (by decide) 2
#eval checkOut [false] (by decide) 5
#eval checkOut [true, false] (by decide) 3
#eval checkOut [true, true, false] (by decide) 1
#eval checkOut [false, false] (by decide) 0
#eval checkOut [false, false] (by decide) 2
#eval checkOut [true, false, true, false] (by decide) 4
#eval ((ctStTM [true, false] (by decide)).run (ctSteps 2 1)
    (startCfg [true, false] (by decide) 1)).state

/-! ## 8. `ctStation`：`Station` 契约

三件事：`blank_none`（`rfl`）、`exit`（`ct_run` 搬到 `PaddedTape` 口径）、
`safe`（**回到尾部再看**：末相倒数一步是 `hk`，而停机态是格局不动点 ⇒ 若某步
已是 `acc`，则最后一步前也必然是 `acc`，与 `hk` 矛盾；同理 `rej`）。 -/

section StationProof

variable {tab : List Bool} {hL : 0 < tab.length}

/-- **末相倒数一步**：`ctSteps - 1`（写成加式）步后停在 `hk`、头在内容首符号上。 -/
theorem ct_run_last (m : ℕ) :
    (ctStTM tab hL).run
        ((2 * m + 2 * tab.length + 3)
          + (m * (2 * m + 2 * tab.length + 4) + (m + 2 * tab.length + 2)))
        (startCfg tab hL m)
      = ⟨.hk, [], none, ↑(contentOf tab m).head! :: (contentOf tab m).tail.map some⟩ := by
  rw [TM.run_add, phase0]
  rw [show (⟨.rw, [none], some false, Ones m ++ Zeros tab.length⟩ :
      Cfg (CtSt tab.length) (Option Bool)) = cfgLoop tab m 0 from by simp [cfgLoop, Ones, Zeros]]
  rw [TM.run_add, loop_phase_full, final_pre]

/-- 步数恒等式：`ctSteps = 末相倒数一步的加式 + 1`。 -/
theorem ctSteps_succ (m : ℕ) :
    ctSteps tab.length m
      = ((2 * m + 2 * tab.length + 3)
          + (m * (2 * m + 2 * tab.length + 4) + (m + 2 * tab.length + 2))) + 1 := by
  simp only [ctSteps, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm,
    Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  omega

/-- **交接前不停机**：`j < ctSteps` 时状态既不是 `acc` 也不是 `rej`。

用「尾部倒推」：末相倒数一步的状态是 `hk`；若某 `j` 已是停机态，则其后（含最后
倒数一步）一直是同一状态（`TM.step` 在停机态上是不动点），矛盾。 -/
theorem ct_safe (m j : ℕ) (hj : j < ctSteps tab.length m) :
    ((ctStTM tab hL).run j (startCfg tab hL m)).state ≠ .acc ∧
    ((ctStTM tab hL).run j (startCfg tab hL m)).state ≠ .rej := by
  have hlast := ct_run_last (tab := tab) (hL := hL) m
  set N := (2 * m + 2 * tab.length + 3)
      + (m * (2 * m + 2 * tab.length + 4) + (m + 2 * tab.length + 2)) with hN
  have hNst : ((ctStTM tab hL).run N (startCfg tab hL m)).state = .hk := congrArg Cfg.state hlast
  have hjN : j ≤ N := by
    have h := ctSteps_succ (tab := tab) m
    omega
  constructor
  · intro hacc
    have hlastN : (ctStTM tab hL).run N (startCfg tab hL m)
        = (ctStTM tab hL).run j (startCfg tab hL m) := by
      rw [show N = j + (N - j) by omega, TM.run_add]
      exact TM.run_of_halted _ (Or.inl hacc) (N - j)
    have hEq : (.acc : CtSt tab.length) = .hk := by
      rw [← hNst]
      rw [hlastN, hacc]
    exact absurd hEq (by intro h; cases h)
  · intro hrej
    have hlastN : (ctStTM tab hL).run N (startCfg tab hL m)
        = (ctStTM tab hL).run j (startCfg tab hL m) := by
      rw [show N = j + (N - j) by omega, TM.run_add]
      exact TM.run_of_halted _ (Or.inr hrej) (N - j)
    have hEq : (.rej : CtSt tab.length) = .hk := by
      rw [← hNst]
      rw [hlastN, hrej]
    exact absurd hEq (by intro h; cases h)

end StationProof

/-! ### `tap ∘ init` 的逐字形状 -/

/-- 「`inp := some`」的机在非空输入上的入口带子。 -/
theorem tap_init_some {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (hinp : M.inp = some)
    {c : List Bool} (hc : c ≠ []) :
    tap (M.init c) = ⟨[], ↑c.head!, c.tail.map some⟩ := by
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hc
  simp [TM.init, tap, hinp]

theorem ctContent_ne_nil (l : List ℕ) (m : ℕ) : ctContent l m ≠ [] := by
  intro h
  have h2 := congrArg List.length h
  simp [ctContent] at h2

/-- `entryTape` 的逐字形状（`tab = tabOf l`）。 -/
theorem entryTape_shape {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    entryTape B l m
      = ⟨[], ↑(contentOf (tabOf l) m).head!, (contentOf (tabOf l) m).tail.map some⟩ := by
  rw [entryTape_content]
  rw [tap_init_some (PvsNP.EnumChain.chainTM B l.length)
    (PvsNP.EnumChainFull.chainTM_inp B l.length) (ctContent_ne_nil l m)]
  rfl

/-! ### 主交付：`Station` 实例 -/

/-- **`CT` 站满足 `Station` 契约**：`oneEntry m ↦ entryTape B l m`，`ctSteps` 步。 -/
theorem ctStation {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) (l : List ℕ)
    (hL : 0 < (tabOf l).length) :
    Station (ctTM (tabOf l) hL) (fun m => oneEntry m) (fun m => entryTape B l m)
      (fun m => ctSteps (tabOf l).length m) where
  blank_none := rfl
  exit := by
    intro m
    have hcfg : ofTap (ctTM (tabOf l) hL).start (oneEntry m)
        = mapCfg (ctEquiv (tabOf l).length) (startCfg (tabOf l) hL m) := rfl
    refine ⟨[none], ↑(contentOf (tabOf l) m).head!,
      (contentOf (tabOf l) m).tail.map some, ?_, ?_⟩
    · rw [hcfg, ctTM_run_map, ct_run]
      rfl
    · rw [entryTape_shape B l m]
      exact ⟨rfl, 1, 0, by simp, by simp⟩
  safe := by
    intro m j hj
    have hcfg : ofTap (ctTM (tabOf l) hL).start (oneEntry m)
        = mapCfg (ctEquiv (tabOf l).length) (startCfg (tabOf l) hL m) := rfl
    have hs := ct_safe (tab := tabOf l) (hL := hL) m j hj
    rw [hcfg, ctTM_run_map]
    exact ⟨fun h => hs.1 ((ctEquiv (tabOf l).length).injective h),
      fun h => hs.2 ((ctEquiv (tabOf l).length).injective h)⟩

end SliceFamilyCT
end PvsNP
