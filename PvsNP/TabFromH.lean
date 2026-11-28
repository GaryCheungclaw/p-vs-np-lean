import PvsNP.TabTM
import PvsNP.ChkStateH

/-!
# `TabFromH`：值驱动的表格展开机 `tabFromTM`（段数从带上的一元块读）

缺口 ① 的机器层（见 `NOTES_DECODEQ_PLAN.md` §5）：

> `TabTM.tabTM N` 把段数编进状态（`start = 2*N`），而表段数 `3*k*m` 是运行时算出来的。
> 本文件把它改成**段数在带上**：计数块 `ho^N` 摆在段区左边，机器每处理一段就
> **吃掉一格计数**（改写成空白 `hz`），吃完即停 —— 状态里没有任何 `N`。

## 带子布局（读头起在第一道右墙 `hx` 上）

```
物理左→右：   hy   ho^N   hx   segs tbl   hk2   rest
              └ 计数器左端哨兵  └ 计数块（N 格）  └ 段区（每段 = ho^v hz）  └ 与 rest 的隔墙
```

* `hy` = 计数器左端哨兵（「计数器见底」的判据；`hz` 是空白，走到左端会无限右移，
  所以需要一个**非空白**的端点标记）；
* `ho^N` = 计数块本体：一格 `ho` = 还剩一段要处理；
* `hx` = 计数区与段区之间的墙（`segs` 里不会出现 `hx`）；
* `hk2` = 段区与 `rest` 之间的墙（给收尾清扫一个确定的停靠点）。

## 机器（4 个非停机状态）

| 状态 | 含义 | 规则 |
|---|---|---|
| `4` | 找下一格计数 | `ho` ⇒ 吃掉（写 `hz`）右行转 `2`；`hy` ⇒ 见底，原地转 `5`；其它 ⇒ 左行 |
| `2` | 跨计数区残余 + 右墙 | `hx` ⇒ 停在墙上转 `3`；其它 ⇒ 右行 |
| `3` | 跨已处理块区、处理下一段 | `ho` ⇒ 改写 `hw` 右行；`hz` ⇒ 本段收尾（写 `hk1`）左行转 `4`；其它 ⇒ 右行 |
| `5` | 收尾清扫 | `hk2` ⇒ 右行并停机；`hk1` ⇒ 还原 `hz` 右行；其它 ⇒ 右行 |

## 「本段收尾写 `hk1`」是干什么的

`tabTM` 的段尾直接写回 `hz`；这里必须**临时**写 `hk1`，因为状态 `3` 要跨过**已处理**块区
去找下一段，而「已处理块区」和「下一段」都由 `hw`/`hz` 组成：若已处理段尾也是 `hz`，
就分不清「已处理段的段尾」和「下一段的空段尾」（`unary 0 = [hz]` 的老问题）。
把已处理段尾标成 `hk1` 后，跨块区时见到的第一个 `hz` **必定**是下一段的段尾（含空段）；
收尾清扫（状态 `5`）再把所有 `hk1` 还原成 `hz` —— 出口内容与 `tabTM` 的 `blocks` 逐字一致。

## 出口形（与 `tabTM_spec` 逐字对齐的部分 + 计数区残渣）

`tabTM_spec` 的出口是 `cfH 0 (pile tbl []) rest`。本机出口是

```
cfH 0 (hk2 :: pile tbl [] ++ hx :: (hz^N ++ [hy])) rest
```

即：**`pile tbl []` 一字不差**（`blocks tbl` 从读头往外，见 `TabTM.pile_rev`），读头压在
`rest` 首格；多出来的只有**计数区残渣**（`N` 格被吃掉的 `ho` 变成 `hz`，加三块哨兵）——
这是物理必然：图灵机不删格，计数器占过的格子只能留成空白。

## 交付（零 sorry、零 admit；只新建本文件）

* `tfTM`（别名 `tabFromTM`）/ `inCfg` / `loopCfg` / `endCfg` / `mblocks` / `unmark`；
* 单步 12 条 + 走段 6 条（`tf_walk2_hz` / `tf_walk3` / `tf_walk4` / `tf_walk4_hz` /
  `tf_seek` / `tf_body` / `tf_walk5`）；
* `phase`（处理一段，`segCost j B v` 步）、`loop_run`（对剩余段归纳，`loopSteps`）；
* `tabFrom_run`（主定理，出口逐字）、`tabFrom_steps`（粗界）、`tabFrom_space`；
* 2 个 `decide` 实例（`tbl = [2]`、`tbl = [0,1]`，后者含空段）。
-/

set_option autoImplicit false

namespace PvsNP
namespace TabFromH

open PvsNP.HeadTM3
open PvsNP.ChkStateH
open PvsNP.CodeBits (unary encNats)

set_option maxHeartbeats 2000000

/-! ## 0. 符号区分（局部，`Fin 10` 上一律 `decide`） -/

theorem ho_ne_hz : ho ≠ hz := by decide
theorem hz_ne_ho : hz ≠ ho := ho_ne_hz.symm
theorem ho_ne_hy : ho ≠ hy := by decide
theorem hy_ne_ho : hy ≠ ho := ho_ne_hy.symm
theorem hz_ne_hy : hz ≠ hy := by decide
theorem hy_ne_hz : hy ≠ hz := hz_ne_hy.symm
theorem hx_ne_ho : hx ≠ ho := by decide
theorem ho_ne_hx : ho ≠ hx := hx_ne_ho.symm
theorem hx_ne_hy : hx ≠ hy := by decide
theorem hy_ne_hx : hy ≠ hx := hx_ne_hy.symm
theorem hx_ne_hz : hx ≠ hz := by decide
theorem hz_ne_hx : hz ≠ hx := hx_ne_hz.symm
theorem hw_ne_ho : hw ≠ ho := by decide
theorem ho_ne_hw : ho ≠ hw := hw_ne_ho.symm
theorem hw_ne_hz : hw ≠ hz := by decide
theorem hz_ne_hw : hz ≠ hw := hw_ne_hz.symm
theorem hw_ne_hy : hw ≠ hy := by decide
theorem hy_ne_hw : hy ≠ hw := hw_ne_hy.symm
theorem hw_ne_hx : hw ≠ hx := by decide
theorem hx_ne_hw : hx ≠ hw := hw_ne_hx.symm
theorem hk1_ne_ho : hk1 ≠ ho := by decide
theorem ho_ne_hk1 : ho ≠ hk1 := hk1_ne_ho.symm
theorem hk1_ne_hz : hk1 ≠ hz := by decide
theorem hz_ne_hk1 : hz ≠ hk1 := hk1_ne_hz.symm
theorem hk1_ne_hy : hk1 ≠ hy := by decide
theorem hy_ne_hk1 : hy ≠ hk1 := hk1_ne_hy.symm
theorem hk1_ne_hw : hk1 ≠ hw := by decide
theorem hw_ne_hk1 : hw ≠ hk1 := hk1_ne_hw.symm
theorem hk1_ne_hx : hk1 ≠ hx := by decide
theorem hx_ne_hk1 : hx ≠ hk1 := hk1_ne_hx.symm
theorem hk2_ne_ho : hk2 ≠ ho := by decide
theorem ho_ne_hk2 : ho ≠ hk2 := hk2_ne_ho.symm
theorem hk2_ne_hz : hk2 ≠ hz := by decide
theorem hz_ne_hk2 : hz ≠ hk2 := hk2_ne_hz.symm
theorem hk2_ne_hy : hk2 ≠ hy := by decide
theorem hy_ne_hk2 : hy ≠ hk2 := hk2_ne_hy.symm
theorem hk2_ne_hk1 : hk2 ≠ hk1 := by decide
theorem hk1_ne_hk2 : hk1 ≠ hk2 := hk2_ne_hk1.symm
theorem hk2_ne_hx : hk2 ≠ hx := by decide
theorem hx_ne_hk2 : hx ≠ hk2 := hk2_ne_hx.symm
theorem hk2_ne_hw : hk2 ≠ hw := by decide
theorem hw_ne_hk2 : hw ≠ hk2 := hk2_ne_hw.symm

/-! ## 1. 形态函数 -/

/-- 已处理段的「收尾标记形态」：每段 `hw^v hk1`（段尾先打 `hk1`，收尾时还原 `hz`）。 -/
def mblocks (tbl : List ℕ) : List ΓH :=
  tbl.foldr (fun v acc => List.replicate v hw ++ hk1 :: acc) []

/-- 收尾还原：`hk1 ↦ hz`，其余不动。 -/
def unmark (g : ΓH) : ΓH := if g = hk1 then hz else g

theorem unmark_hk1 : unmark hk1 = hz := by simp [unmark]

theorem unmark_of_ne {g : ΓH} (h : g ≠ hk1) : unmark g = g := by
  simp [unmark, h]

theorem mblocks_cons (v : ℕ) (vs : List ℕ) :
    mblocks (v :: vs) = List.replicate v hw ++ hk1 :: mblocks vs := rfl

theorem mblocks_nil : mblocks [] = [] := rfl

theorem blocks_cons (v : ℕ) (vs : List ℕ) :
    TabTM.blocks (v :: vs) = List.replicate v hw ++ hz :: TabTM.blocks vs := rfl

/-- `segs [] = []`。 -/
theorem segs_nil : TabTM.segs [] = [] := rfl

theorem segs_cons (v : ℕ) (vs : List ℕ) :
    TabTM.segs (v :: vs) = List.replicate v ho ++ hz :: TabTM.segs vs := rfl

theorem unmark_hz : unmark hz = hz := unmark_of_ne hz_ne_hk1
theorem unmark_ho : unmark ho = ho := unmark_of_ne ho_ne_hk1
theorem unmark_hx : unmark hx = hx := unmark_of_ne hx_ne_hk1
theorem unmark_hw : unmark hw = hw := unmark_of_ne hw_ne_hk1
theorem unmark_hy : unmark hy = hy := unmark_of_ne hy_ne_hk1

/-- 收尾还原把「标记块」变回 `tabTM` 的 `blocks`（这才是「出口逐字对齐」的关键一步）。 -/
theorem unmark_map_mblocks : ∀ tbl : List ℕ, (mblocks tbl).map unmark = TabTM.blocks tbl
  | [] => rfl
  | v :: vs => by
    rw [mblocks_cons, blocks_cons, List.map_append, List.map_cons, unmark_hk1,
      unmark_map_mblocks vs]
    simp [unmark_hw]

theorem rep_ok (μ : ΓH) (k : ℕ) (h1 : μ ≠ ho) (h2 : μ ≠ hz) (h3 : μ ≠ hy) :
    ∀ g ∈ List.replicate k μ, g ≠ ho ∧ g ≠ hz ∧ g ≠ hy := by
  intro g hg
  have h : g = μ := List.eq_of_mem_replicate hg
  subst h
  exact ⟨h1, h2, h3⟩

theorem rev_ok (X : List ΓH) (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hz ∧ g ≠ hy) :
    ∀ g ∈ X.reverse, g ≠ ho ∧ g ≠ hz ∧ g ≠ hy := by
  intro g hg
  exact hX g (by simpa using hg)

/-- 已处理块区只含 `hw` / `hk1`。 -/
theorem mblocks_ok (tbl : List ℕ) : ∀ g ∈ mblocks tbl, g = hw ∨ g = hk1 := by
  induction tbl with
  | nil => intro g hg; simp [mblocks] at hg
  | cons v vs ih =>
    intro g hg
    rw [mblocks_cons] at hg
    rcases List.mem_append.1 hg with h | h
    · left; exact List.eq_of_mem_replicate h
    · rcases List.mem_cons.1 h with h2 | h2
      · right; exact h2
      · exact ih g h2

/-- 块区追加保持「只含 `hw`/`hk1`」。 -/
theorem append_ok (B B' : List ΓH) (h1 : ∀ g ∈ B, g = hw ∨ g = hk1)
    (h2 : ∀ g ∈ B', g = hw ∨ g = hk1) : ∀ g ∈ B ++ B', g = hw ∨ g = hk1 := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h
  · exact h2 g h

/-- `hw`/`hk1` 与 `ho`/`hz`/`hy` 全不同。 -/
theorem hwk1_facts {g : ΓH} (h : g = hw ∨ g = hk1) : g ≠ ho ∧ g ≠ hz ∧ g ≠ hy := by
  rcases h with h | h <;> subst h
  · exact ⟨hw_ne_ho, hw_ne_hz, hw_ne_hy⟩
  · exact ⟨hk1_ne_ho, hk1_ne_hz, hk1_ne_hy⟩

/-- `hw`/`hk1` 都不是 `hk2`。 -/
theorem hwk1_ne_hk2 {g : ΓH} (h : g = hw ∨ g = hk1) : g ≠ hk2 := by
  rcases h with h | h <;> subst h
  · exact hw_ne_hk2
  · exact hk1_ne_hk2

/-! ### 「不是 `ho` 也不是 `hy`」的组合工具（左行清扫用） -/

theorem app_ok2 (X Y : List ΓH) (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hy)
    (hY : ∀ g ∈ Y, g ≠ ho ∧ g ≠ hy) : ∀ g ∈ X ++ Y, g ≠ ho ∧ g ≠ hy := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact hX g h
  · exact hY g h

theorem rev_ok2 (X : List ΓH) (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hy) :
    ∀ g ∈ X.reverse, g ≠ ho ∧ g ≠ hy := by
  intro g hg; exact hX g (by simpa using hg)

theorem rep_ok2 (μ : ΓH) (k : ℕ) (h1 : μ ≠ ho) (h2 : μ ≠ hy) :
    ∀ g ∈ List.replicate k μ, g ≠ ho ∧ g ≠ hy := by
  intro g hg
  have h : g = μ := List.eq_of_mem_replicate hg
  subst h; exact ⟨h1, h2⟩

theorem cons_ok2 (μ : ΓH) (h1 : μ ≠ ho) (h2 : μ ≠ hy) (X : List ΓH)
    (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hy) : ∀ g ∈ μ :: X, g ≠ ho ∧ g ≠ hy := by
  intro g hg
  rcases List.mem_cons.1 hg with h | h
  · subst h; exact ⟨h1, h2⟩
  · exact hX g h

/-! ## 2. 机器 -/

/-- 转移表（见文件头表格）。 -/
def tfδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  match s with
  | 0 => (0, g, Dir.stay)
  | 4 => if g = ho then (2, hz, Dir.right)
         else if g = hy then (5, hy, Dir.stay)
         else (4, g, Dir.left)
  | 2 => if g = hx then (3, hx, Dir.stay) else (2, g, Dir.right)
  | 3 => if g = ho then (3, hw, Dir.right)
         else if g = hz then (4, hk1, Dir.left)
         else (3, g, Dir.right)
  | 5 => if g = hk2 then (0, hk2, Dir.right)
         else if g = hk1 then (5, hz, Dir.right)
         else (5, g, Dir.right)
  | _ => (0, g, Dir.stay)

/-- 值驱动的表格展开机：`start = 4`（读头起在计数区右墙 `hx`），`accept = reject = 0`。 -/
def tfTM : TM ℕ ΓH where
  start := 4
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := tfδ

/-- 交付名（同一台机）。 -/
abbrev tabFromTM : TM ℕ ΓH := tfTM

theorem tfTM_blank : tfTM.blank = hz := rfl

theorem tfTM_δ_4_ho : tfTM.δ 4 ho = (2, hz, Dir.right) := by simp [tfTM, tfδ]

theorem tfTM_δ_4_hy : tfTM.δ 4 hy = (5, hy, Dir.stay) := by
  simp [tfTM, tfδ, hy_ne_ho]

theorem tfTM_δ_4_pass (a : ΓH) (h1 : a ≠ ho) (h2 : a ≠ hy) :
    tfTM.δ 4 a = (4, a, Dir.left) := by simp [tfTM, tfδ, h1, h2]

theorem tfTM_δ_2_hx : tfTM.δ 2 hx = (3, hx, Dir.stay) := by simp [tfTM, tfδ]

theorem tfTM_δ_2_pass (a : ΓH) (h : a ≠ hx) : tfTM.δ 2 a = (2, a, Dir.right) := by
  simp [tfTM, tfδ, h]

theorem tfTM_δ_3_ho : tfTM.δ 3 ho = (3, hw, Dir.right) := by simp [tfTM, tfδ]

theorem tfTM_δ_3_hz : tfTM.δ 3 hz = (4, hk1, Dir.left) := by
  simp [tfTM, tfδ]

theorem tfTM_δ_3_pass (a : ΓH) (h1 : a ≠ ho) (h2 : a ≠ hz) :
    tfTM.δ 3 a = (3, a, Dir.right) := by simp [tfTM, tfδ, h1, h2]

theorem tfTM_δ_5_hk2 : tfTM.δ 5 hk2 = (0, hk2, Dir.right) := by simp [tfTM, tfδ]

theorem tfTM_δ_5_pass (a : ΓH) (h : a ≠ hk2) :
    tfTM.δ 5 a = (5, unmark a, Dir.right) := by
  by_cases hk : a = hk1
  · subst hk
    simp [tfTM, tfδ, unmark, hk1_ne_hk2]
  · simp [tfTM, tfδ, h, hk, unmark_of_ne hk]

/-! ## 3. 单步 -/

/-- 状态 `4` 跨一个「非 `ho`/`hy`」符号：左行。 -/
theorem tf_step_4_pass (a : ΓH) (h1 : a ≠ ho) (h2 : a ≠ hy)
    (c : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨4, c :: L, a, R⟩ : Cfg ℕ ΓH) = ⟨4, L, c, a :: R⟩ := by
  show tfTM.step (⟨4, c :: L, a, R⟩ : Cfg ℕ ΓH) = ⟨4, L, c, a :: R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_4_pass a h1 h2]
  rfl

/-- 状态 `4` 吃一格计数：写 `hz`（吃成空白）右行转 `2`。 -/
theorem tf_step_4_consume (b : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨4, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hz :: L, b, R⟩ := by
  show tfTM.step (⟨4, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hz :: L, b, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_4_ho]
  rfl

/-- 状态 `4` 撞左端哨兵 `hy`：计数器见底，原地转 `5`。 -/
theorem tf_step_4_end (L R : List ΓH) :
    tfTM.run 1 (⟨4, L, hy, R⟩ : Cfg ℕ ΓH) = ⟨5, L, hy, R⟩ := by
  show tfTM.step (⟨4, L, hy, R⟩ : Cfg ℕ ΓH) = ⟨5, L, hy, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_4_hy]
  rfl

/-- 状态 `2` 跨空白 `hz`：右行。 -/
theorem tf_step_2_hz (b : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨2, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hz :: L, b, R⟩ := by
  show tfTM.step (⟨2, L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨2, hz :: L, b, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_2_pass hz hz_ne_hx]
  rfl

/-- 状态 `2` 撞计数区右墙 `hx`：停在墙上转 `3`。 -/
theorem tf_step_2_hx (L R : List ΓH) :
    tfTM.run 1 (⟨2, L, hx, R⟩ : Cfg ℕ ΓH) = ⟨3, L, hx, R⟩ := by
  show tfTM.step (⟨2, L, hx, R⟩ : Cfg ℕ ΓH) = ⟨3, L, hx, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_2_hx]
  rfl

/-- 状态 `3` 跨一个「非 `ho`/`hz`」符号：右行（`hw`/`hk1`/`hx`）。 -/
theorem tf_step_3_pass (a : ΓH) (h1 : a ≠ ho) (h2 : a ≠ hz)
    (b : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨3, L, a, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, a :: L, b, R⟩ := by
  show tfTM.step (⟨3, L, a, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, a :: L, b, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_3_pass a h1 h2]
  rfl

/-- 状态 `3` 见 `ho`：改写成 `hw`（这就是 `o ↦ hw` 的展开），右行。 -/
theorem tf_step_3_ho (b : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨3, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, hw :: L, b, R⟩ := by
  show tfTM.step (⟨3, L, ho, b :: R⟩ : Cfg ℕ ΓH) = ⟨3, hw :: L, b, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_3_ho]
  rfl

/-- 状态 `3` 见 `hz`：本段收尾，写 `hk1` 标记后左行转 `4`（找下一格计数）。 -/
theorem tf_step_3_hz (c : ΓH) (b : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨3, c :: L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨4, L, c, hk1 :: b :: R⟩ := by
  show tfTM.step (⟨3, c :: L, hz, b :: R⟩ : Cfg ℕ ΓH) = ⟨4, L, c, hk1 :: b :: R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_3_hz]
  rfl

/-- 状态 `3` 见段尾 `hz`（右带为空时）：写 `hk1`、左行转 `4`。 -/
theorem tf_step_3_hz_nil (c : ΓH) (L : List ΓH) :
    tfTM.run 1 (⟨3, c :: L, hz, []⟩ : Cfg ℕ ΓH) = ⟨4, L, c, [hk1]⟩ := by
  show tfTM.step (⟨3, c :: L, hz, []⟩ : Cfg ℕ ΓH) = ⟨4, L, c, [hk1]⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_3_hz]
  rfl

/-- 状态 `5` 跨一个「非 `hk2`」符号（`hk1` 就地还原成 `hz`，其余原样）。 -/
theorem tf_step_5_pass (a : ΓH) (ha : a ≠ hk2) (b : ΓH) (L R : List ΓH) :
    tfTM.run 1 (⟨5, L, a, b :: R⟩ : Cfg ℕ ΓH) = ⟨5, unmark a :: L, b, R⟩ := by
  show tfTM.step (⟨5, L, a, b :: R⟩ : Cfg ℕ ΓH) = ⟨5, unmark a :: L, b, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_5_pass a ha]
  rfl

/-- 状态 `5` 撞与 `rest` 的隔墙 `hk2`：跨过去并停机（`accept = 0`）。 -/
theorem tf_step_5_hk2 (L : List ΓH) (b : ΓH) (R : List ΓH) :
    tfTM.run 1 (⟨5, L, hk2, b :: R⟩ : Cfg ℕ ΓH) = ⟨0, hk2 :: L, b, R⟩ := by
  show tfTM.step (⟨5, L, hk2, b :: R⟩ : Cfg ℕ ΓH) = ⟨0, hk2 :: L, b, R⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_5_hk2]
  rfl

/-- 状态 `5` 撞隔墙 `hk2`（右带为空时）：跨过去停机。 -/
theorem tf_step_5_hk2_nil (L : List ΓH) :
    tfTM.run 1 (⟨5, L, hk2, []⟩ : Cfg ℕ ΓH) = cfH 0 (hk2 :: L) [] := by
  show tfTM.step (⟨5, L, hk2, []⟩ : Cfg ℕ ΓH) = ⟨0, hk2 :: L, hz, []⟩
  unfold TM.step
  rw [if_neg (by simp [TM.halted, tfTM]), tfTM_δ_5_hk2]
  rfl

/-! ## 4. 走段工具 -/

/-- 一格拼接：`μ^k ++ μ :: L = μ^(k+1) ++ L`。 -/
theorem tf_rep_cons (k : ℕ) (μ : ΓH) (L : List ΓH) :
    List.replicate k μ ++ μ :: L = List.replicate (k + 1) μ ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show List.replicate (k + 1) μ = μ :: List.replicate k μ from List.replicate_succ,
      show List.replicate (k + 1 + 1) μ = μ :: List.replicate (k + 1) μ
        from List.replicate_succ,
      List.cons_append, List.cons_append, ih]

/-- 状态 `2` 右行跨 `hz^k`，落在 `t` 上（`k + 1` 步）。 -/
theorem tf_walk2_hz : ∀ (k : ℕ) (L : List ΓH) (t : ΓH) (R : List ΓH),
    tfTM.run (k + 1)
        (⟨2, L, hz, List.replicate k hz ++ t :: R⟩ : Cfg ℕ ΓH)
      = ⟨2, List.replicate (k + 1) hz ++ L, t, R⟩
  | 0, L, t, R => by
    simpa using tf_step_2_hz t L R
  | k + 1, L, t, R => by
    have h1 : tfTM.run 1
        (⟨2, L, hz, List.replicate (k + 1) hz ++ t :: R⟩ : Cfg ℕ ΓH)
        = ⟨2, hz :: L, hz, List.replicate k hz ++ t :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact tf_step_2_hz hz L (List.replicate k hz ++ t :: R)
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, h1,
      tf_walk2_hz k (hz :: L) t R]
    rw [tf_rep_cons (k + 1) hz L]
    rw [show (k + 1) + 1 = 1 + (k + 1) from by omega]

/-- 状态 `3` 右行跨一整段 `X`（元素都 ∉ `{ho, hz}`，即 `hw`/`hk1`/`hx`），落在 `t` 上。 -/
theorem tf_walk3 (X : List ΓH) (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hz) :
    ∀ (a : ΓH) (t : ΓH) (L R : List ΓH), (a ≠ ho ∧ a ≠ hz) →
      tfTM.run (X.length + 1)
          (⟨3, L, a, X ++ t :: R⟩ : Cfg ℕ ΓH)
        = ⟨3, X.reverse ++ a :: L, t, R⟩
  | a, t, L, R, ha => by
    cases X with
    | nil =>
      simpa using tf_step_3_pass a ha.1 ha.2 t L R
    | cons g X' =>
      have hg : g ≠ ho ∧ g ≠ hz := hX g (by simp)
      have hX' : ∀ c ∈ X', c ≠ ho ∧ c ≠ hz := fun c hc => hX c (by simp [hc])
      have h1 : tfTM.run 1
          (⟨3, L, a, (g :: X') ++ (t :: R)⟩ : Cfg ℕ ΓH)
          = ⟨3, a :: L, g, X' ++ t :: R⟩ := by
        rw [List.cons_append]
        exact tf_step_3_pass a ha.1 ha.2 g L (X' ++ t :: R)
      rw [show (g :: X').length + 1 = 1 + (X'.length + 1) from by
            simp [List.length_cons]; omega,
        TM.run_add, h1, tf_walk3 X' hX' g t (a :: L) R hg]
      simp [List.reverse_cons, List.append_assoc]

/-- 状态 `4` 左行跨一整段 `X`（元素都 ∉ `{ho, hy}`），落在 `t` 上。 -/
theorem tf_walk4 (X : List ΓH) (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hy) :
    ∀ (a : ΓH) (t : ΓH) (L R : List ΓH), (a ≠ ho ∧ a ≠ hy) →
      tfTM.run (X.length + 1)
          (⟨4, X ++ t :: L, a, R⟩ : Cfg ℕ ΓH)
        = ⟨4, L, t, X.reverse ++ a :: R⟩
  | a, t, L, R, ha => by
    cases X with
    | nil =>
      simpa using tf_step_4_pass a ha.1 ha.2 t L R
    | cons g X' =>
      have hg : g ≠ ho ∧ g ≠ hy := hX g (by simp)
      have hX' : ∀ c ∈ X', c ≠ ho ∧ c ≠ hy := fun c hc => hX c (by simp [hc])
      have h1 : tfTM.run 1
          (⟨4, (g :: X') ++ (t :: L), a, R⟩ : Cfg ℕ ΓH)
          = ⟨4, X' ++ t :: L, g, a :: R⟩ := by
        rw [List.cons_append]
        exact tf_step_4_pass a ha.1 ha.2 g (X' ++ t :: L) R
      rw [show (g :: X').length + 1 = 1 + (X'.length + 1) from by
            simp [List.length_cons]; omega,
        TM.run_add, h1, tf_walk4 X' hX' g t L (a :: R) hg]
      simp [List.reverse_cons, List.append_assoc]

/-- `hz` 串特例：状态 `4` 左行跨 `hz^k` 落在 `t` 上。 -/
theorem tf_walk4_hz (k : ℕ) (a t : ΓH) (ha : a ≠ ho ∧ a ≠ hy) (L R : List ΓH) :
    tfTM.run (k + 1)
        (⟨4, List.replicate k hz ++ t :: L, a, R⟩ : Cfg ℕ ΓH)
      = ⟨4, L, t, List.replicate k hz ++ a :: R⟩ := by
  have hX : ∀ g ∈ List.replicate k hz, g ≠ ho ∧ g ≠ hy := by
    intro g hg
    have hge : g = hz := List.eq_of_mem_replicate hg
    subst hge
    exact ⟨hz_ne_ho, hz_ne_hy⟩
  have h := tf_walk4 (List.replicate k hz) hX a t L R ha
  simp only [List.length_replicate, List.reverse_replicate] at h
  exact h

/-- **本段收尾**：状态 `3` 见段尾 `hz` ⇒ 写 `hk1`、左行，然后一直左行到 `t`
（下一格计数 `ho`，或见底的 `hy`）。 -/
theorem tf_seek (z0 : ΓH) (X' : List ΓH)
    (hX : ∀ g ∈ z0 :: X', g ≠ ho ∧ g ≠ hy)
    (t : ΓH) (L : List ΓH) (R : List ΓH) :
    tfTM.run ((z0 :: X').length + 1)
        (⟨3, (z0 :: X') ++ t :: L, hz, R⟩ : Cfg ℕ ΓH)
      = ⟨4, L, t, (z0 :: X').reverse ++ hk1 :: R⟩ := by
  have hz0 : z0 ≠ ho ∧ z0 ≠ hy := hX z0 (by simp)
  have hX' : ∀ g ∈ X', g ≠ ho ∧ g ≠ hy := fun g hg => hX g (by simp [hg])
  cases R with
  | nil =>
    have h1 : tfTM.run 1
        (⟨3, (z0 :: X') ++ (t :: L), hz, []⟩ : Cfg ℕ ΓH)
        = ⟨4, X' ++ t :: L, z0, [hk1]⟩ := by
      rw [List.cons_append]
      exact tf_step_3_hz_nil z0 (X' ++ t :: L)
    rw [show (z0 :: X').length + 1 = 1 + (X'.length + 1) from by
          simp [List.length_cons]; omega,
      TM.run_add, h1, tf_walk4 X' hX' z0 t L [hk1] hz0]
    simp [List.reverse_cons]
  | cons b R' =>
    have h1 : tfTM.run 1
        (⟨3, (z0 :: X') ++ (t :: L), hz, b :: R'⟩ : Cfg ℕ ΓH)
        = ⟨4, X' ++ t :: L, z0, hk1 :: b :: R'⟩ := by
      rw [List.cons_append]
      exact tf_step_3_hz z0 b (X' ++ t :: L) R'
    rw [show (z0 :: X').length + 1 = 1 + (X'.length + 1) from by
          simp [List.length_cons]; omega,
      TM.run_add, h1, tf_walk4 X' hX' z0 t L (hk1 :: b :: R') hz0]
    simp [List.reverse_cons]

/-- 非空版收尾（不需要点名首元素）。 -/
theorem tf_seek_ne (X : List ΓH) (hne : X ≠ [])
    (hX : ∀ g ∈ X, g ≠ ho ∧ g ≠ hy)
    (t : ΓH) (L : List ΓH) (R : List ΓH) :
    tfTM.run (X.length + 1)
        (⟨3, X ++ t :: L, hz, R⟩ : Cfg ℕ ΓH)
      = ⟨4, L, t, X.reverse ++ hk1 :: R⟩ := by
  cases X with
  | nil => exact absurd rfl hne
  | cons z0 X' => exact tf_seek z0 X' hX t L R

/-- 段体：状态 `3` 连续把 `ho^k` 改写成 `hw^k`，落在段尾前（头仍在 `ho`）。 -/
theorem tf_body : ∀ (k : ℕ) (L : List ΓH) (b : ΓH) (R : List ΓH),
    tfTM.run k (⟨3, L, ho, List.replicate k ho ++ b :: R⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate k hw ++ L, ho, b :: R⟩
  | 0, L, b, R => rfl
  | k + 1, L, b, R => by
    have h1 : tfTM.run 1
        (⟨3, L, ho, List.replicate (1 + k) ho ++ b :: R⟩ : Cfg ℕ ΓH)
        = ⟨3, hw :: L, ho, List.replicate k ho ++ b :: R⟩ := by
      rw [show 1 + k = k + 1 from by omega, List.replicate_succ, List.cons_append]
      exact tf_step_3_ho ho L (List.replicate k ho ++ b :: R)
    rw [show k + 1 = 1 + k from by omega, TM.run_add, h1,
      tf_body k (hw :: L) b R, tf_rep_cons k hw L]
    rw [show k + 1 = 1 + k from by omega]

/-- 状态 `5` 右行清扫一整段 `X`（元素都 ≠ `hk2`），`hk1 ↦ hz` 就地还原，跨 `hk2` 停机。 -/
theorem tf_walk5 (X : List ΓH) (hX : ∀ g ∈ X, g ≠ hk2) :
    ∀ (a : ΓH) (ha : a ≠ hk2) (L : List ΓH) (R0 : List ΓH),
      tfTM.run (X.length + 2)
          (⟨5, L, a, X ++ hk2 :: R0⟩ : Cfg ℕ ΓH)
        = cfH 0 (hk2 :: (X.map unmark).reverse ++ unmark a :: L) R0
  | a, ha, L, R0 => by
    cases X with
    | nil =>
      cases R0 with
      | nil =>
        have h2 : tfTM.run 2 (⟨5, L, a, hk2 :: ([] : List ΓH)⟩ : Cfg ℕ ΓH)
            = cfH 0 (hk2 :: unmark a :: L) [] := by
          rw [show 2 = 1 + 1 from rfl, TM.run_add,
            tf_step_5_pass a ha hk2 L [], tf_step_5_hk2_nil (unmark a :: L)]
        simpa using h2
      | cons b R' =>
        have h2 : tfTM.run 2 (⟨5, L, a, hk2 :: b :: R'⟩ : Cfg ℕ ΓH)
            = ⟨0, hk2 :: unmark a :: L, b, R'⟩ := by
          rw [show 2 = 1 + 1 from rfl, TM.run_add,
            tf_step_5_pass a ha hk2 L (b :: R'), tf_step_5_hk2 (unmark a :: L) b R']
        simpa [cfH_cons] using h2
    | cons g X' =>
      have hg : g ≠ hk2 := hX g (by simp)
      have hX' : ∀ c ∈ X', c ≠ hk2 := fun c hc => hX c (by simp [hc])
      have h1 : tfTM.run 1
          (⟨5, L, a, (g :: X') ++ (hk2 :: R0)⟩ : Cfg ℕ ΓH)
          = ⟨5, unmark a :: L, g, X' ++ hk2 :: R0⟩ := by
        rw [List.cons_append]
        exact tf_step_5_pass a ha g L (X' ++ hk2 :: R0)
      rw [show (g :: X').length + 2 = 1 + (X'.length + 2) from by
            simp [List.length_cons]; omega,
        TM.run_add, h1, tf_walk5 X' hX' g hg (unmark a :: L) R0]
      simp [List.reverse_cons, List.append_assoc, List.map_cons]

/-! ## 5. 吃一格计数 + 跨残余（`tf_go`） -/

/-- 吃掉一格计数（`ho ↦ hz`），再跨过 `hz^j` 残余与右墙 `hx`，落进段区（状态 `3` 停在墙上）。 -/
theorem tf_go (j : ℕ) (L : List ΓH) (R0 : List ΓH) :
    tfTM.run (j + 2)
        (⟨4, L, ho, List.replicate j hz ++ hx :: R0⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate (j + 1) hz ++ L, hx, R0⟩ := by
  cases j with
  | zero =>
    have h1 : tfTM.run 1 (⟨4, L, ho, hx :: R0⟩ : Cfg ℕ ΓH) = ⟨2, hz :: L, hx, R0⟩ :=
      tf_step_4_consume hx L R0
    rw [show List.replicate 0 hz = ([] : List ΓH) from rfl, List.nil_append,
      show 0 + 2 = 1 + 1 from rfl, TM.run_add, h1, tf_step_2_hx]
    rfl
  | succ k =>
    have h1 : tfTM.run 1
        (⟨4, L, ho, List.replicate (k + 1) hz ++ hx :: R0⟩ : Cfg ℕ ΓH)
        = ⟨2, hz :: L, hz, List.replicate k hz ++ hx :: R0⟩ := by
      rw [List.replicate_succ, List.cons_append]
      exact tf_step_4_consume hz L (List.replicate k hz ++ hx :: R0)
    have h2 := tf_walk2_hz k (hz :: L) hx R0
    rw [show k + 1 + 2 = 1 + ((k + 1) + 1) from by omega, TM.run_add, h1, TM.run_add,
      h2, tf_step_2_hx]
    rw [tf_rep_cons (k + 1) hz L]

/-! ## 6. 循环点 / 代价 / 输入形态 -/

/-- 循环点：还剩 `st` 段。`st` 非空时读头压在下一格计数 `ho` 上（左带 `ho^(|st|-1) hy`），
`st = []` 时压在计数器左端哨兵 `hy` 上。计数区残余 `hz^j` 与已处理块区 `B` 都在右带。 -/
def loopCfg (j : ℕ) (B : List ΓH) (st : List ℕ) (R : List ΓH) : Cfg ℕ ΓH :=
  match st with
  | [] => ⟨4, [], hy, List.replicate j hz ++ hx :: B ++ hk2 :: R⟩
  | v :: vs => ⟨4, List.replicate vs.length ho ++ [hy], ho,
                List.replicate j hz ++ hx :: B ++ TabTM.segs (v :: vs) ++ hk2 :: R⟩

theorem loopCfg_nil (j : ℕ) (B : List ΓH) (R : List ΓH) :
    loopCfg j B [] R = ⟨4, [], hy, List.replicate j hz ++ hx :: B ++ hk2 :: R⟩ := rfl

theorem loopCfg_cons (j : ℕ) (B : List ΓH) (v : ℕ) (vs : List ℕ) (R : List ΓH) :
    loopCfg j B (v :: vs) R
      = ⟨4, List.replicate vs.length ho ++ [hy], ho,
          List.replicate j hz ++ hx :: B ++ TabTM.segs (v :: vs) ++ hk2 :: R⟩ := rfl

/-- 处理一段的代价（见 `phase`：`2j + 2|B| + 2v + 6`）。 -/
def segCost (j : ℕ) (B : List ΓH) (v : ℕ) : ℕ := 2 * j + 2 * B.length + 2 * v + 6

/-- 循环总步数（精确值；`tabFrom_steps` 给粗界）。 -/
def loopSteps : ℕ → List ΓH → List ℕ → ℕ
  | j, B, [] => j + B.length + 4
  | j, B, v :: vs => segCost j B v + loopSteps (j + 1) (B ++ mblocks [v]) vs

/-- 输入形态：`hy ho^N hx segs tbl hk2 rest`，读头压在计数区右墙 `hx` 上。 -/
def inCfg (tbl : List ℕ) (R : List ΓH) : Cfg ℕ ΓH :=
  ⟨4, List.replicate tbl.length ho ++ [hy], hx, TabTM.segs tbl ++ hk2 :: R⟩

/-- 总步数：`1`（步进到循环点）`+ loopSteps 0 [] tbl`。 -/
def tabFromSteps (tbl : List ℕ) : ℕ := 1 + loopSteps 0 [] tbl

/-! ## 7. 第二半：跨块区 + 展开一段 + 回到计数 -/

/-- 从「状态 `3` 压在计数区右墙 `hx`、左带 `hz^(j+1) ++ t :: L1`」出发，
处理掉下一段 `ho^v hz`（内容按 `o ↦ hw` 展开），落回计数区（头压在下一格计数 `t` 上）。 -/
theorem phase_b (j : ℕ) (B : List ΓH) (hB : ∀ g ∈ B, g = hw ∨ g = hk1)
    (v : ℕ) (S : List ΓH) (t : ΓH) (L1 : List ΓH) (R : List ΓH) :
    tfTM.run (2 * B.length + 2 * v + j + 4)
      (⟨3, List.replicate (j + 1) hz ++ (t :: L1), hx,
        (B ++ (List.replicate v ho ++ hz :: S)) ++ hk2 :: R⟩ : Cfg ℕ ΓH)
      = ⟨4, L1, t, (List.replicate (j + 1) hz ++ (hx :: B)) ++
          (List.replicate v hw ++ hk1 :: S) ++ hk2 :: R⟩ := by
  have hB1 : ∀ g ∈ B, g ≠ ho ∧ g ≠ hz :=
    fun g hg => ⟨(hwk1_facts (hB g hg)).1, (hwk1_facts (hB g hg)).2.1⟩
  have hB2 : ∀ g ∈ B, g ≠ ho ∧ g ≠ hy :=
    fun g hg => ⟨(hwk1_facts (hB g hg)).1, (hwk1_facts (hB g hg)).2.2⟩
  have hB5 : ∀ g ∈ B, g ≠ hk2 := fun g hg => hwk1_ne_hk2 (hB g hg)
  have hZ : ∀ g ∈ List.replicate (j + 1) hz, g ≠ ho ∧ g ≠ hy :=
    rep_ok2 hz (j + 1) hz_ne_ho hz_ne_hy
  cases v with
  | zero =>
    -- 空段：跨块区直接落在段尾 `hz` 上
    have h1 : tfTM.run (B.length + 1)
        (⟨3, List.replicate (j + 1) hz ++ (t :: L1), hx,
          (B ++ (List.replicate 0 ho ++ hz :: S)) ++ hk2 :: R⟩ : Cfg ℕ ΓH)
        = ⟨3, B.reverse ++ hx :: (List.replicate (j + 1) hz ++ (t :: L1)), hz,
            S ++ hk2 :: R⟩ := by
      simpa using tf_walk3 B hB1 hx hz (List.replicate (j + 1) hz ++ (t :: L1))
        (S ++ hk2 :: R) ⟨hx_ne_ho, hx_ne_hz⟩
    -- 收尾：左行到 `t`
    have hZne : (B.reverse ++ (hx :: List.replicate (j + 1) hz)) ≠ [] := by simp
    have hZ2 : ∀ g ∈ B.reverse ++ (hx :: List.replicate (j + 1) hz), g ≠ ho ∧ g ≠ hy :=
      app_ok2 B.reverse (hx :: List.replicate (j + 1) hz) (rev_ok2 B hB2)
        (cons_ok2 hx hx_ne_ho hx_ne_hy _ hZ)
    have h2 : tfTM.run ((B.reverse ++ (hx :: List.replicate (j + 1) hz)).length + 1)
        (⟨3, B.reverse ++ hx :: (List.replicate (j + 1) hz ++ (t :: L1)), hz,
          S ++ hk2 :: R⟩ : Cfg ℕ ΓH)
        = ⟨4, L1, t, (List.replicate (j + 1) hz ++ (hx :: B)) ++
            (List.replicate 0 hw ++ hk1 :: S) ++ hk2 :: R⟩ := by
      simpa using tf_seek_ne (B.reverse ++ (hx :: List.replicate (j + 1) hz)) hZne hZ2
        t L1 (S ++ hk2 :: R)
    rw [show 2 * B.length + 2 * 0 + j + 4
          = (B.length + 1) +
              ((B.reverse ++ (hx :: List.replicate (j + 1) hz)).length + 1) from by
        simp only [List.length_append, List.length_cons, List.length_reverse,
          List.length_replicate]
        omega,
      TM.run_add, h1, h2]
  | succ k =>
    -- 非空段：先跨块区到段体首格
    have h1 : tfTM.run (B.length + 1)
        (⟨3, List.replicate (j + 1) hz ++ (t :: L1), hx,
          (B ++ (List.replicate (k + 1) ho ++ hz :: S)) ++ hk2 :: R⟩ : Cfg ℕ ΓH)
        = ⟨3, B.reverse ++ hx :: (List.replicate (j + 1) hz ++ (t :: L1)), ho,
            List.replicate k ho ++ hz :: S ++ hk2 :: R⟩ := by
      simpa [List.replicate_succ] using tf_walk3 B hB1 hx ho
        (List.replicate (j + 1) hz ++ (t :: L1))
        (List.replicate k ho ++ hz :: S ++ hk2 :: R) ⟨hx_ne_ho, hx_ne_hz⟩
    -- 段体：`ho^k` 改写成 `hw^k`
    have h2 : tfTM.run k
        (⟨3, B.reverse ++ hx :: (List.replicate (j + 1) hz ++ (t :: L1)), ho,
          List.replicate k ho ++ hz :: S ++ hk2 :: R⟩ : Cfg ℕ ΓH)
        = ⟨3, List.replicate k hw ++ (B.reverse ++ hx ::
              (List.replicate (j + 1) hz ++ (t :: L1))), ho,
            hz :: S ++ hk2 :: R⟩ := by
      simpa using tf_body k (B.reverse ++ hx :: (List.replicate (j + 1) hz ++ (t :: L1)))
        hz (S ++ hk2 :: R)
    -- 段体最后一格：右行落到段尾 `hz` 上
    have h3 : tfTM.run 1
        (⟨3, List.replicate k hw ++ (B.reverse ++ hx ::
              (List.replicate (j + 1) hz ++ (t :: L1))), ho,
            hz :: S ++ hk2 :: R⟩ : Cfg ℕ ΓH)
        = ⟨3, hw :: (List.replicate k hw ++ (B.reverse ++ hx ::
              (List.replicate (j + 1) hz ++ (t :: L1)))), hz, S ++ hk2 :: R⟩ := by
      simpa using tf_step_3_ho hz
        (List.replicate k hw ++ (B.reverse ++ hx :: (List.replicate (j + 1) hz ++ (t :: L1))))
        (S ++ hk2 :: R)
    -- 收尾：左行到 `t`；清理块区 = `hw :: (hw^k ++ B.reverse)`
    have hXne : (hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
        List.replicate (j + 1) hz))) ≠ [] := by simp
    have hXok : ∀ g ∈ hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
        List.replicate (j + 1) hz)), g ≠ ho ∧ g ≠ hy :=
      cons_ok2 hw hw_ne_ho hw_ne_hy _
        (app_ok2 (List.replicate k hw ++ B.reverse) (hx :: List.replicate (j + 1) hz)
          (app_ok2 (List.replicate k hw) B.reverse
            (rep_ok2 hw k hw_ne_ho hw_ne_hy) (rev_ok2 B hB2))
          (cons_ok2 hx hx_ne_ho hx_ne_hy _ hZ))
    have h4 : tfTM.run ((hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
          List.replicate (j + 1) hz))).length + 1)
        (⟨3, hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
            List.replicate (j + 1) hz)) ++ (t :: L1), hz,
          S ++ hk2 :: R⟩ : Cfg ℕ ΓH)
        = ⟨4, L1, t, (List.replicate (j + 1) hz ++ (hx :: B)) ++
            (List.replicate k hw ++ hw :: hk1 :: S) ++ hk2 :: R⟩ := by
      simpa using tf_seek_ne (hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
        List.replicate (j + 1) hz))) hXne hXok t L1 (S ++ hk2 :: R)
    have hjoin : hw :: (List.replicate k hw ++ (B.reverse ++ hx ::
        (List.replicate (j + 1) hz ++ (t :: L1))))
        = (hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
            List.replicate (j + 1) hz))) ++ (t :: L1) := by
      simp [List.append_assoc]
    rw [hjoin] at h3
    rw [show 2 * B.length + 2 * (k + 1) + j + 4
          = (B.length + 1) + (k + (1 + ((hw :: (List.replicate k hw ++ B.reverse ++ (hx ::
              List.replicate (j + 1) hz))).length + 1))) from by
        simp only [List.length_cons, List.length_append, List.length_reverse,
          List.length_replicate, List.length_nil, List.length_cons]
        omega,
      TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4, tf_rep_cons k hw (hk1 :: S)]

/-! ## 8. 一段的完整代价（吃计数 + 跨块区 + 展开 + 回到计数） -/

/-- 一段的完整代价：`segCost j B v` 步后从 `loopCfg j B (v :: vs)` 走到
`loopCfg (j+1) (B ++ mblocks [v]) vs`。 -/
theorem phase (j : ℕ) (B : List ΓH) (hB : ∀ g ∈ B, g = hw ∨ g = hk1)
    (v : ℕ) (vs : List ℕ) (R : List ΓH) :
    tfTM.run (segCost j B v) (loopCfg j B (v :: vs) R)
      = loopCfg (j + 1) (B ++ mblocks [v]) vs R := by
  -- ① 吃掉一格计数，落进段区
  have h1 : tfTM.run (j + 2) (loopCfg j B (v :: vs) R)
      = ⟨3, List.replicate (j + 1) hz ++ (List.replicate vs.length ho ++ [hy]), hx,
          B ++ (TabTM.segs (v :: vs) ++ hk2 :: R)⟩ := by
    rw [loopCfg_cons]
    simpa using tf_go j (List.replicate vs.length ho ++ [hy])
      (B ++ (TabTM.segs (v :: vs) ++ hk2 :: R))
  -- ② 跨块区、展开一段、回到计数区
  cases vs with
  | nil =>
    have h1' : tfTM.run (j + 2) (loopCfg j B (v :: []) R)
        = ⟨3, List.replicate (j + 1) hz ++ [hy], hx,
            B ++ (TabTM.segs [v] ++ hk2 :: R)⟩ := by
      simpa only [List.length_nil, List.replicate_zero, List.nil_append] using h1
    have h2 := phase_b j B hB v (TabTM.segs []) hy [] (R := R)
    rw [show segCost j B v = (j + 2) + (2 * B.length + 2 * v + j + 4) from by
        simp only [segCost]; omega,
      TM.run_add, h1']
    rw [show B ++ (TabTM.segs [v] ++ hk2 :: R)
          = B ++ (List.replicate v ho ++ hz :: TabTM.segs []) ++ hk2 :: R from by
        rw [segs_cons]; simp [List.append_assoc]]
    rw [h2]
    rw [show TabTM.segs [] = ([] : List ΓH) from rfl]
    simp [loopCfg, mblocks_cons, mblocks_nil, List.append_assoc, List.singleton_append]
  | cons w ws =>
    have h1' : tfTM.run (j + 2) (loopCfg j B (v :: w :: ws) R)
        = ⟨3, List.replicate (j + 1) hz ++ (ho :: (List.replicate ws.length ho ++ [hy])), hx,
            B ++ (TabTM.segs (v :: w :: ws) ++ hk2 :: R)⟩ := by
      simpa only [List.length_cons, List.replicate_succ, List.cons_append] using h1
    have h2 := phase_b j B hB v (TabTM.segs (w :: ws)) ho
      (List.replicate ws.length ho ++ [hy]) (R := R)
    rw [show segCost j B v = (j + 2) + (2 * B.length + 2 * v + j + 4) from by
        simp only [segCost]; omega,
      TM.run_add, h1']
    rw [show B ++ (TabTM.segs (v :: w :: ws) ++ hk2 :: R)
          = (B ++ (List.replicate v ho ++ hz :: TabTM.segs (w :: ws))) ++ hk2 :: R from by
        rw [segs_cons]; simp [List.append_assoc]]
    rw [h2]
    simp [loopCfg, mblocks_cons, mblocks_nil, List.append_assoc, List.singleton_append,
      List.cons_append, List.replicate_succ]

/-! ## 9. 见底：收尾清扫 -/

/-- 计数器见底（`st = []`）：`1` 步转 `5`，然后右行清扫（`hk1 ↦ hz`）并跨 `hk2` 停机。 -/
theorem sweep (d : ℕ) (B : List ΓH) (hB : ∀ g ∈ B, g = hw ∨ g = hk1)
    (R : List ΓH) :
    tfTM.run (d + B.length + 4) (loopCfg d B [] R)
      = cfH 0 (hk2 :: (B.map unmark).reverse ++
          hx :: (List.replicate d hz ++ [hy])) R := by
  have h1 : tfTM.run 1 (loopCfg d B [] R)
      = ⟨5, [], hy, List.replicate d hz ++ hx :: B ++ hk2 :: R⟩ := by
    rw [loopCfg_nil]
    exact tf_step_4_end [] _
  have hZ : ∀ g ∈ List.replicate d hz ++ hx :: B, g ≠ hk2 := by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    · have hg2 : g = hz := List.eq_of_mem_replicate h
      subst hg2
      exact hz_ne_hk2
    · rcases List.mem_cons.1 h with h2 | h2
      · subst h2; exact hx_ne_hk2
      · exact hwk1_ne_hk2 (hB g h2)
  have h2 : tfTM.run ((List.replicate d hz ++ hx :: B).length + 2)
      (⟨5, [], hy, (List.replicate d hz ++ hx :: B) ++ hk2 :: R⟩ : Cfg ℕ ΓH)
      = cfH 0 (hk2 :: ((List.replicate d hz ++ hx :: B).map unmark).reverse ++
          unmark hy :: []) R :=
    tf_walk5 _ hZ hy hy_ne_hk2 [] R
  rw [show d + B.length + 4
        = 1 + ((List.replicate d hz ++ hx :: B).length + 2) from by
      simp only [List.length_append, List.length_replicate, List.length_cons]
      omega,
    TM.run_add, h1, h2]
  simp only [List.map_append, List.map_cons, unmark_hz, unmark_hx, unmark_hy,
    List.map_replicate, List.reverse_append, List.reverse_cons,
    List.reverse_replicate, List.singleton_append, List.cons_append, List.append_assoc,
    List.nil_append]

/-! ## 10. 主循环归纳 -/

theorem loop_run (j : ℕ) (B : List ΓH) (hB : ∀ g ∈ B, g = hw ∨ g = hk1)
    (st : List ℕ) (R : List ΓH) :
    tfTM.run (loopSteps j B st) (loopCfg j B st R)
      = cfH 0 (hk2 :: ((B ++ mblocks st).map unmark).reverse ++
          hx :: (List.replicate (j + st.length) hz ++ [hy])) R := by
  induction st generalizing j B with
  | nil =>
    have h := sweep j B hB R
    simpa [loopSteps, mblocks_nil, List.map_nil, List.append_nil] using h
  | cons v vs ih =>
    have hB' : ∀ g ∈ B ++ mblocks [v], g = hw ∨ g = hk1 :=
      append_ok B (mblocks [v]) hB (mblocks_ok [v])
    have hp := phase j B hB v vs R
    have hrec := ih (j + 1) (B ++ mblocks [v]) hB'
    rw [loopSteps, TM.run_add, hp, hrec]
    have hEq : (B ++ mblocks [v]) ++ mblocks vs = B ++ mblocks (v :: vs) := by
      simp only [mblocks_cons, mblocks_nil, List.nil_append, List.append_assoc,
        List.singleton_append]
    have hidx : j + 1 + vs.length = j + (v :: vs).length := by
      simp only [List.length_cons]; omega
    rw [hEq, hidx]

/-! ## 11. 主定理 -/

/-- 输入一步到循环点（`hy ho^N | hx` → 头压在最后一格计数上）。 -/
theorem inCfg_step (tbl : List ℕ) (R : List ΓH) :
    tfTM.run 1 (inCfg tbl R) = loopCfg 0 [] tbl R := by
  cases tbl with
  | nil => rfl
  | cons v vs =>
    have h := tf_step_4_pass hx hx_ne_ho hx_ne_hy ho
      (List.replicate vs.length ho ++ [hy]) (TabTM.segs (v :: vs) ++ hk2 :: R)
    have hL : List.replicate (v :: vs).length ho ++ [hy]
        = ho :: (List.replicate vs.length ho ++ [hy]) := by
      rw [show (v :: vs).length = vs.length + 1 from rfl, List.replicate_succ,
        List.cons_append]
    show tfTM.run 1 (⟨4, List.replicate (v :: vs).length ho ++ [hy], hx,
        TabTM.segs (v :: vs) ++ hk2 :: R⟩ : Cfg ℕ ΓH) = loopCfg 0 [] (v :: vs) R
    rw [hL]
    exact h

/-- 输入 `hy ho^N hx segs tbl hk2 rest`（头在计数区右墙 `hx` 上），`tabFromSteps tbl` 步停机：

出口左带 = `hk2 :: pile tbl [] ++ hx :: hz^N ++ [hy]`，读头压在 `rest` 首格。
其中 `pile tbl []` 与 `TabTM.tabTM_spec` 的出口**逐字一致**，前面多一个 `hk2`（`rest` 隔墙），
后面多 `hx :: hz^N ++ [hy]`（计数区残渣：被吃掉的 `N` 格计数 + 两道哨兵）。 -/
theorem tabFrom_run (tbl : List ℕ) (rest : List ΓH) :
    tfTM.run (tabFromSteps tbl) (inCfg tbl rest)
      = cfH 0 (hk2 :: (TabTM.pile tbl [] ++ hx ::
          (List.replicate tbl.length hz ++ [hy]))) rest := by
  have hpile : (TabTM.pile tbl []).reverse = TabTM.blocks tbl := by
    simpa using TabTM.pile_rev tbl []
  have hB : ∀ g ∈ ([] : List ΓH), g = hw ∨ g = hk1 := by
    intro g hg; simp at hg
  rw [tabFromSteps, TM.run_add, inCfg_step, loop_run 0 [] hB tbl rest]
  simp only [List.nil_append, unmark_map_mblocks, Nat.zero_add]
  rw [← hpile, List.reverse_reverse]
  rfl

/-- 停机后的物理带子（左→右）：`hy hz^N hx blocks tbl hk2` 接上 `rest`（读头压在 `rest` 首格）。 -/
theorem tabFrom_tape (tbl : List ℕ) (a : ΓH) (r : List ΓH) :
    tapeBits (tfTM.run (tabFromSteps tbl) (inCfg tbl (a :: r)))
      = hy :: (List.replicate tbl.length hz ++ hx :: TabTM.blocks tbl ++ hk2 :: a :: r) := by
  rw [tabFrom_run]
  simp [tapeBits_cons, TabTM.pile_rev, List.append_assoc]

/-! ## 12. 步数粗界 -/

/-- 循环步数的粗界母函数。 -/
def boundLoop (j : ℕ) (B : List ΓH) (st : List ℕ) : ℕ :=
  3 * j + 2 * B.length + 2 * st.sum + 5 * st.length + 6

theorem mblocks_len : ∀ tbl : List ℕ, (mblocks tbl).length = tbl.sum + tbl.length
  | [] => rfl
  | v :: vs => by
    rw [mblocks_cons, List.length_append, List.length_cons, List.length_replicate,
      mblocks_len vs]
    simp only [List.sum_cons, List.length_cons]
    omega

/-- **粗界**：`loopSteps j B st ≤ (|st|+1) * boundLoop j B st`（每段代价被「当前 j/|B|」的
粗界压住，而 `boundLoop` 沿递归不增）。 -/
theorem loopSteps_le (j : ℕ) (B : List ΓH) (st : List ℕ) :
    loopSteps j B st ≤ (st.length + 1) * boundLoop j B st := by
  induction st generalizing j B with
  | nil =>
    rw [loopSteps]
    simp only [boundLoop, List.length_nil, List.sum_nil, Nat.mul_zero, Nat.zero_add,
      Nat.add_zero]
    try omega
  | cons v vs ih =>
    rw [loopSteps]
    have h1 := ih (j + 1) (B ++ mblocks [v])
    have hM : boundLoop (j + 1) (B ++ mblocks [v]) vs = boundLoop j B (v :: vs) := by
      simp only [boundLoop, List.length_append]
      rw [mblocks_len [v]]
      simp
      try omega
    rw [hM] at h1
    have hseg : segCost j B v ≤ boundLoop j B (v :: vs) := by
      simp only [segCost, boundLoop]
      simp
      try omega
    calc segCost j B v + loopSteps (j + 1) (B ++ mblocks [v]) vs
        ≤ boundLoop j B (v :: vs) + (vs.length + 1) * boundLoop j B (v :: vs) :=
          Nat.add_le_add hseg h1
      _ = ((v :: vs).length + 1) * boundLoop j B (v :: vs) := by
          rw [Nat.add_comm, ← Nat.succ_mul]
          congr 1

/-- 粗界（干净形式）。 -/
def tabFromStepsBound (tbl : List ℕ) : ℕ :=
  1 + (tbl.length + 1) * (2 * tbl.sum + 5 * tbl.length + 6)

/-- **`tabFrom_steps`**：精确步数 `tabFromSteps tbl` 不超过 `tabFromStepsBound tbl`
（`O(|tbl| · (Σ tbl + |tbl|))`）。 -/
theorem tabFrom_steps (tbl : List ℕ) :
    tabFromSteps tbl ≤ tabFromStepsBound tbl := by
  have h := loopSteps_le 0 [] tbl
  simp only [boundLoop, List.length_nil, List.sum_nil, Nat.mul_zero, Nat.zero_mul,
    Nat.zero_add, Nat.add_zero] at h
  simp only [tabFromSteps, tabFromStepsBound]
  omega

/-- 粗界版主定理：机器在前 `tabFromStepsBound tbl` 步内就停机在出口形态上。 -/
theorem tabFrom_run_bound (tbl : List ℕ) (rest : List ΓH) :
    tfTM.run (tabFromStepsBound tbl) (inCfg tbl rest)
      = cfH 0 (hk2 :: (TabTM.pile tbl [] ++ hx ::
          (List.replicate tbl.length hz ++ [hy]))) rest := by
  have hle := tabFrom_steps tbl
  have hmain := tabFrom_run tbl rest
  obtain ⟨e, he⟩ := Nat.le.dest hle
  rw [← he, TM.run_add, hmain]
  refine TM.run_of_halted tfTM (Or.inl ?_) e
  cases rest <;> simp [cfH, tfTM]

/-! ## 13. 空间 -/

theorem pile_len_gen : ∀ (tbl : List ℕ) (L : List ΓH),
    (TabTM.pile tbl L).length = L.length + tbl.sum + tbl.length
  | [], L => by simp [TabTM.pile]
  | v :: vs, L => by
    rw [show TabTM.pile (v :: vs) L
        = TabTM.pile vs (hz :: (List.replicate v hw ++ L)) from by simp [TabTM.pile]]
    rw [pile_len_gen vs (hz :: (List.replicate v hw ++ L))]
    simp only [List.length_cons, List.length_append, List.length_replicate, List.sum_cons,
      List.length_nil, List.sum_nil]
    omega

theorem pile_len (tbl : List ℕ) : (TabTM.pile tbl []).length = tbl.sum + tbl.length := by
  have h := pile_len_gen tbl []
  simpa using h

theorem segs_len (tbl : List ℕ) : (TabTM.segs tbl).length = tbl.sum + tbl.length := by
  induction tbl with
  | nil => rfl
  | cons v vs ih =>
    rw [segs_cons, List.length_append, List.length_cons, List.length_replicate, ih]
    simp only [List.sum_cons, List.length_cons]
    omega

/-- **空间**：格数只多 1（`rest = []` 时读头跨到新空白格；`rest` 非空时**格数完全不变**）。 -/
theorem tabFrom_space (tbl : List ℕ) (rest : List ΓH) :
    cellCount (tfTM.run (tabFromSteps tbl) (inCfg tbl rest))
      ≤ cellCount (inCfg tbl rest) + 1 := by
  rw [tabFrom_run]
  cases rest with
  | nil =>
    simp only [cellCount, cfH_nil, inCfg, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil, pile_len, segs_len]
    omega
  | cons a r =>
    simp only [cellCount, cfH_cons, inCfg, List.length_cons, List.length_append,
      List.length_replicate, List.concat_eq_append, pile_len, segs_len]
    omega

/-! ## 14. 小实例（`decide`） -/

/-- `tbl = [2]`：一段 `ho ho hz`，收尾见底。 -/
theorem tabFrom_demo2 :
    tfTM.run (tabFromSteps [2]) (inCfg [2] [])
      = ⟨0, [hk2, hz, hw, hw, hx, hz, hy], hz, []⟩ := by decide

/-- `tbl = [0, 1]`：第一段是空段（`hz`），第二段一格。 -/
theorem tabFrom_demo01 :
    tfTM.run (tabFromSteps [0, 1]) (inCfg [0, 1] [])
      = ⟨0, [hk2, hz, hw, hz, hx, hz, hz, hy], hz, []⟩ := by decide

/-! ## 15. 公理 -/

#print axioms PvsNP.TabFromH.mblocks_ok
#print axioms PvsNP.TabFromH.unmark_map_mblocks
#print axioms PvsNP.TabFromH.tf_walk3
#print axioms PvsNP.TabFromH.tf_walk4
#print axioms PvsNP.TabFromH.tf_seek
#print axioms PvsNP.TabFromH.tf_walk5
#print axioms PvsNP.TabFromH.tf_go
#print axioms PvsNP.TabFromH.phase_b
#print axioms PvsNP.TabFromH.phase
#print axioms PvsNP.TabFromH.sweep
#print axioms PvsNP.TabFromH.loop_run
#print axioms PvsNP.TabFromH.inCfg_step
#print axioms PvsNP.TabFromH.tabFrom_run
#print axioms PvsNP.TabFromH.loopSteps_le
#print axioms PvsNP.TabFromH.tabFrom_steps
#print axioms PvsNP.TabFromH.tabFrom_run_bound
#print axioms PvsNP.TabFromH.pile_len
#print axioms PvsNP.TabFromH.segs_len
#print axioms PvsNP.TabFromH.tabFrom_space
#print axioms PvsNP.TabFromH.tabFrom_demo2
#print axioms PvsNP.TabFromH.tabFrom_demo01

end TabFromH
end PvsNP
