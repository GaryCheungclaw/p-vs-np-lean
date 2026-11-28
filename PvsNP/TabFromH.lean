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

/-- 已处理块区只含 `hw` / `hk1`（⇒ 都不是 `ho`/`hz`/`hy`）。 -/
theorem mblocks_ok (tbl : List ℕ) : ∀ g ∈ mblocks tbl, g ≠ ho ∧ g ≠ hz ∧ g ≠ hy := by
  induction tbl with
  | nil => intro g hg; simp [mblocks] at hg
  | cons v vs ih =>
    intro g hg
    rw [mblocks_cons] at hg
    rcases List.mem_append.1 hg with h1 | h2
    · have : g = hw := List.eq_of_mem_replicate h1
      subst this
      exact ⟨hw_ne_ho, hw_ne_hz, hw_ne_hy⟩
    · rcases List.mem_cons.1 h2 with h2 | h2
      · subst h2
        exact ⟨hk1_ne_ho, hk1_ne_hz, hk1_ne_hy⟩
      · exact ih g h2

/-- 块区追加保持「只含 `hw`/`hk1`」。 -/
theorem append_ok (B B' : List ΓH)
    (h1 : ∀ g ∈ B, g ≠ ho ∧ g ≠ hz ∧ g ≠ hy)
    (h2 : ∀ g ∈ B', g ≠ ho ∧ g ≠ hz ∧ g ≠ hy) :
    ∀ g ∈ B ++ B', g ≠ ho ∧ g ≠ hz ∧ g ≠ hy := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h
  · exact h2 g h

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

end TabFromH
end PvsNP
