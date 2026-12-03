/-
# L13i · `descend → depthTst` 显式进 δ：`delta16v`

**首句**：本文件新建候选机 `delta16v`：把 `descend` 相的出口**显式**写成
`depthTst`（`108 + 进位`，`Dir.stay`、字母原样），其余格逐字沿用 `delta16u`。

## 一处按源码修正的卡面前提（诚实边界 1）

卡面背景写「`descend` 仍然直接落 `pushRd`」。按源码核对：这只对**旧机 `delta16`**
成立（`SavitchDepthBranch.delta16_descend_lands_pushRd`）。`delta16u` 经
`delta16s`（`s.val < 108 → delta16g`）+ `delta16g`（`descend → mkNew 108`）**已经**
把 `descend` 接到 `depthTst`。故 `delta16v` 与 `delta16u` **逐格相等**，
差异格数实测 **0**（不是卡面猜的 5）。`delta16v` 的价值是把这条边**显式写在本机
自己的表里**（不再依赖嵌套的 `phOf13` 分支），可独立 `decide` 复核。

## 诚实边界 2（真跑的口径）

§1–§3 证 δ 层的边（入口落点 + 与 `delta16u` 的一致 + 与 `depthBr` 两臂的接续）；
§5 用仓库自己的 `TM.run` **整机真跑**：`k=0` 落 `base`（`44`）、`k>0` 落 `pushRd`（`8`），
两条都以 `∃ t` 给出步数（`W n + 4`）。真跑起点取 `descend` 的 **carry=`z0`** 变体
（`18 → 110 = st110`），与 `SavitchDepthScan.scan_run_carry` 的起点对齐；
carry=`bl` 的 `16 → 108` 入口边另由 `descend_enters_scan` 单独证。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`descend` 的 carry=`bl` 变体 `16` → `108`；`108 ≠ 8`、`16 ≠ 108`；
`depthBr` 两臂 `114 → 44`、`115 → 8`。
-/

import PvsNP.SavitchDepthBranch
import PvsNP.SavitchDepthDecide
import PvsNP.SavitchDepthScan

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDescendScan

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchDepthBranch SavitchDepthDecide
  SavitchDepthScan SavitchCounterAudit SavitchFrameDepth

/-! ## §1 新机 `delta16v`：`descend` 出口显式 → `depthTst` -/

/-- `descend` 相带指定进位的状态（`16 + carryIdx c`）。 -/
def descendState (c : SG) : Fin 116 := upQ (st13 (.p11 (.p10 .descend)) c)

/-- **`delta16v`**：`descend` 相 → `depthTst`（`108 + 进位`，`stay`、字母原样）；
其余格逐字 `delta16u`（`depthBr` 的两臂二选一照旧）。 -/
def delta16v (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if h : s.val < 108 then
    (if phOf13 ⟨s.val, h⟩ = .p11 (.p10 .descend) then
      (mkNew 108 s.val (by norm_num), g, Dir.stay)
     else delta16u s g)
  else delta16u s g

/-- **验收 1（入口接上，全进位，三元组版）**：`descend` → `depthTst`（`stay`、字母原样）。 -/
theorem delta16v_descend (c : SG) (g : Alph) :
    delta16v (descendState c) g
      = (⟨108 + carryIdx c, by have := carryIdx_lt c; omega⟩, g, Dir.stay) := by
  have hlt : (descendState c).val < 108 := by
    simp only [descendState, upQ, st13_val]
    have hc := carryIdx_lt c
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]; omega
  have hph : phOf13 ⟨(descendState c).val, hlt⟩ = .p11 (.p10 .descend) := by
    have hs : (⟨(descendState c).val, hlt⟩ : Fin 108)
        = st13 (.p11 (.p10 .descend)) c := Fin.ext rfl
    rw [hs, phOf13_st]
  unfold delta16v
  rw [dite_eq_left hlt, ite_eq_left hph]
  apply Prod.ext
  · apply Fin.ext
    show 108 + (descendState c).val % 4 = 108 + carryIdx c
    simp only [descendState, upQ, st13_val]
    have hc := carryIdx_lt c
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]; omega
  · rfl

/-- **验收 1（入口接上，全进位）**：`descend` 相（任意进位）→ `depthTst`（`108 + 进位`）。 -/
theorem descend_enters_scan (c : SG) (g : Alph) :
    (delta16v (descendState c) g).1.val = 108 + carryIdx c := by
  rw [delta16v_descend]

/-- `descend`（carry=`bl`，状态 `16`）→ `depthTst` 的 `108`。 -/
theorem descend16_enters_108 (g : Alph) :
    (delta16v (⟨16, by norm_num⟩ : Fin 116) g).1.val = 108 := by
  have h : (⟨16, by norm_num⟩ : Fin 116) = descendState SG.bl := by decide
  rw [h, descend_enters_scan]
  show 108 + 0 = 108
  rfl

theorem descendState_bl_val : (descendState SG.bl).val = 16 := by decide

/-! ## §2 与 `delta16u` 的一致：逐格相等（差异 0 格） -/

/-- 新相（`≥ 108`）上两机逐字相同。 -/
theorem delta16v_agrees_new (s : Fin 116) (hs : 108 ≤ s.val) (g : Alph) :
    delta16v s g = delta16u s g := by
  unfold delta16v
  rw [dite_eq_right (by omega)]

/-- 旧相里**非** `descend` 的格上两机逐字相同。 -/
theorem delta16v_agrees_old_nondescend (s : Fin 116) (hs : s.val < 108) (g : Alph)
    (h : phOf13 ⟨s.val, hs⟩ ≠ .p11 (.p10 .descend)) :
    delta16v s g = delta16u s g := by
  unfold delta16v
  rw [dite_eq_left hs, ite_eq_right h]

/-- `delta16u` 在 `descend` 相上其实已经落 `mkNew 108`（经 `delta16s → delta16g`）。 -/
theorem delta16u_descend_gen (s : Fin 116) (hs : s.val < 108)
    (hph : phOf13 ⟨s.val, hs⟩ = .p11 (.p10 .descend)) (g : Alph) :
    delta16u s g = (mkNew 108 s.val (by norm_num), g, Dir.stay) := by
  have h1 : s.val ≠ 114 := by omega
  have h2 : s.val ≠ 115 := by omega
  have hu : delta16u s g = delta16s s g := by
    unfold delta16u
    rw [ite_eq_right h1, ite_eq_right h2]
  rw [hu, delta16s_extends_delta16g s hs g]
  unfold delta16g
  rw [dite_eq_left hs, ite_eq_left hph]

/-- **验收 1（主）**：`delta16v` 与 `delta16u` **逐格相等**（卡面前提已过时，实测差 0）。 -/
theorem delta16v_eq_delta16u (s : Fin 116) (g : Alph) : delta16v s g = delta16u s g := by
  by_cases hs : s.val < 108
  · by_cases hph : phOf13 ⟨s.val, hs⟩ = .p11 (.p10 .descend)
    · rw [delta16u_descend_gen s hs hph g]
      unfold delta16v
      rw [dite_eq_left hs, ite_eq_left hph]
    · exact delta16v_agrees_old_nondescend s hs g hph
  · exact delta16v_agrees_new s (by omega) g

/-- 差异格数（实测）：`delta16v` vs `delta16u` = **0**（不是卡面猜的 5）。 -/
def diffCount16v : ℕ :=
  (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta16v p.1 p.2 ≠ delta16u p.1 p.2)).card

theorem diffCount16v_eq : diffCount16v = 0 := by
  unfold diffCount16v
  simp [delta16v_eq_delta16u]

/-! ## §3 与 `depthBr` 两臂的接续（δ 层两步链） -/

/-- `depthBr` 的 `z0` 变体（`114`）在 `delta16v` 上落 `base`（`44`）。 -/
theorem delta16v_114_to_base (g : Alph) :
    (delta16v (⟨114, by norm_num⟩ : Fin 116) g).1.val = 44 := by
  rw [delta16v_eq_delta16u]
  exact depthBr_z0_to_base g

/-- `depthBr` 的 `z1` 变体（`115`）在 `delta16v` 上落 `pushRd`（`8`）。 -/
theorem delta16v_115_to_pushRd (g : Alph) :
    (delta16v (⟨115, by norm_num⟩ : Fin 116) g).1.val = 8 := by
  rw [delta16v_eq_delta16u]
  exact depthBr_z1_to_pushRd g

/-- **接续（k=0）**：扫完 `k=0` 的 `c` 段落 `114`，`delta16v` 再走一步到 `base`（`44`）。 -/
theorem k0_scan_then_base (n : ℕ) :
    (delta16v (scanRun st110 ((cField (W n) 0).map symOf ++ [blankA])) blankA).1.val = 44 := by
  have hk : 0 < 2 ^ W n := Nat.two_pow_pos _
  rw [scan_run_carry n 0 hk, ite_eq_left rfl, depthBrOf_z0]
  exact delta16v_114_to_base blankA

/-- **接续（k>0）**：扫完 `k>0` 的 `c` 段落 `115`，`delta16v` 再走一步到 `pushRd`（`8`）。 -/
theorem kpos_scan_then_pushRd (n k : ℕ) (hk : k < 2 ^ W n) (hk0 : k ≠ 0) :
    (delta16v (scanRun st110 ((cField (W n) k).map symOf ++ [blankA])) blankA).1.val = 8 := by
  rw [scan_run_carry n k hk, ite_eq_right hk0, depthBrOf_z1]
  exact delta16v_115_to_pushRd blankA

/-! ## §4 数字（`#eval` + 定理） -/

#eval (16 : ℕ)
#eval (108 : ℕ)
#eval (44 : ℕ)
#eval (8 : ℕ)
#eval (descendState SG.bl).val
#eval (delta16v (⟨16, by norm_num⟩ : Fin 116) (symOf SG.z0)).1.val
#eval (delta16u (⟨16, by norm_num⟩ : Fin 116) (symOf SG.z0)).1.val
#eval (delta16 (⟨16, by norm_num⟩ : Fin 116) (symOf SG.z1)).1.val
#eval (delta16v (⟨114, by norm_num⟩ : Fin 116) (symOf SG.z0)).1.val
#eval (delta16v (⟨115, by norm_num⟩ : Fin 116) (symOf SG.z1)).1.val
#eval diffCount16v

/-- 账不能兑水：`108 ≠ 8`。 -/
theorem n108_ne_8 : (108 : ℕ) ≠ 8 := by norm_num

/-- 入口/落点可分：`16 ≠ 108`。 -/
theorem n16_ne_108 : (16 : ℕ) ≠ 108 := by norm_num

/-- 入口不是落点：`16 ≠ 44`。 -/
theorem n16_ne_44 : (16 : ℕ) ≠ 44 := by norm_num

/-- 两臂可分：`44 ≠ 8`。 -/
theorem n44_ne_8 : (44 : ℕ) ≠ 8 := by norm_num

/-- 差异格数不是卡面猜的 5：`0 ≠ 5`。 -/
theorem n0_ne_5 : (0 : ℕ) ≠ 5 := by norm_num

/-! ## §5 整机真跑：`TM.run` 从 `descend` 走到两臂 -/

/-- 用 `delta16v` 当 δ 的整机（其余字段同 `realTM16`）。 -/
def realTM16v : TM (Fin 116) Alph where
  start := realTM16.start
  accept := realTM16.accept
  reject := realTM16.reject
  blank := realTM16.blank
  inp := realTM16.inp
  δ := delta16v

theorem accept16v_val : realTM16v.accept.val = 39 := by decide

theorem reject16v_val : realTM16v.reject.val = 38 := by decide

/-- 扫描相（`108..111`）永不撞停机态（`39` / `38`）。 -/
theorem not_halted_scan (s : Fin 116) (hs : 108 ≤ s.val) (l : List Alph) (a : Alph)
    (r : List Alph) : ¬ realTM16v.halted ⟨s, l, a, r⟩ := by
  intro h
  rcases h with h | h
  · have hh : s = realTM16v.accept := h
    have hv : s.val = 39 := by
      have := congrArg (fun q : Fin 116 => q.val) hh
      rw [accept16v_val] at this
      exact this
    rw [hv] at hs
    exact absurd hs (by norm_num)
  · have hh : s = realTM16v.reject := h
    have hv : s.val = 38 := by
      have := congrArg (fun q : Fin 116 => q.val) hh
      rw [reject16v_val] at this
      exact this
    rw [hv] at hs
    exact absurd hs (by norm_num)

/-- `descend` 相（状态 `16..19`）永不撞停机态（`39` / `38`）。 -/
theorem not_halted_descend (c : SG) (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ realTM16v.halted ⟨descendState c, l, a, r⟩ := by
  have hval : (descendState c).val = 16 + carryIdx c := by
    simp only [descendState, upQ, st13_val]
    have hp : phIdx13 (.p11 (.p10 .descend)) = 4 := rfl
    rw [hp]
  have hc := carryIdx_lt c
  intro h
  rcases h with h | h
  · have hh : descendState c = realTM16v.accept := h
    have hv : (descendState c).val = 39 := by
      have := congrArg (fun q : Fin 116 => q.val) hh
      rw [accept16v_val] at this
      exact this
    rw [hval] at hv
    omega
  · have hh : descendState c = realTM16v.reject := h
    have hv : (descendState c).val = 38 := by
      have := congrArg (fun q : Fin 116 => q.val) hh
      rw [reject16v_val] at this
      exact this
    rw [hval] at hv
    omega

/-- 扫描相上 `delta16v` 逐字 = `delta16s`。 -/
theorem delta16v_scanEq (s : Fin 116) (hs1 : 108 ≤ s.val) (hs2 : s.val < 112) (g : Alph) :
    delta16v s g = delta16s s g := by
  rw [delta16v_eq_delta16u]
  unfold delta16u
  rw [ite_eq_right (by omega : ¬ s.val = 114), ite_eq_right (by omega : ¬ s.val = 115)]

/-- 一步：`descend` 相（`stay`）。 -/
theorem step_descend (c : SG) (g : Alph) (l : List Alph) (r : List Alph) :
    realTM16v.step ⟨descendState c, l, g, r⟩
      = ⟨(⟨108 + carryIdx c, by have := carryIdx_lt c; omega⟩ : Fin 116), l, g, r⟩ := by
  have hnh := not_halted_descend c l g r
  have hδ : realTM16v.δ (descendState c) g
      = (⟨108 + carryIdx c, by have := carryIdx_lt c; omega⟩, g, Dir.stay) := by
    show delta16v (descendState c) g = _
    exact delta16v_descend c g
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- 一步：扫描相读 `z0`（右移）。 -/
theorem step_z0_cons (s : Fin 116) (hs1 : 108 ≤ s.val) (hs2 : s.val < 112)
    (l : List Alph) (b : Alph) (r : List Alph) :
    realTM16v.step ⟨s, l, symOf SG.z0, b :: r⟩
      = ⟨s, symOf SG.z0 :: l, b, r⟩ := by
  have hnh := not_halted_scan s hs1 l (symOf SG.z0) (b :: r)
  have hδ : realTM16v.δ s (symOf SG.z0) = (s, symOf SG.z0, Dir.right) := by
    show delta16v s (symOf SG.z0) = _
    rw [delta16v_scanEq s hs1 hs2, delta16s_z0 s hs1 hs2]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- 一步：扫描相读 `z0`、右带到底（挪出空白）。 -/
theorem step_z0_nil (s : Fin 116) (hs1 : 108 ≤ s.val) (hs2 : s.val < 112)
    (l : List Alph) :
    realTM16v.step ⟨s, l, symOf SG.z0, []⟩
      = ⟨s, symOf SG.z0 :: l, blankA, []⟩ := by
  have hnh := not_halted_scan s hs1 l (symOf SG.z0) []
  have hδ : realTM16v.δ s (symOf SG.z0) = (s, symOf SG.z0, Dir.right) := by
    show delta16v s (symOf SG.z0) = _
    rw [delta16v_scanEq s hs1 hs2, delta16s_z0 s hs1 hs2]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- 一步：扫描相读 `z1`（进位置 `111`、右移）。 -/
theorem step_z1_cons (s : Fin 116) (hs1 : 108 ≤ s.val) (hs2 : s.val < 112)
    (l : List Alph) (b : Alph) (r : List Alph) :
    realTM16v.step ⟨s, l, symOf SG.z1, b :: r⟩
      = ⟨st111, symOf SG.z1 :: l, b, r⟩ := by
  have hnh := not_halted_scan s hs1 l (symOf SG.z1) (b :: r)
  have hδ : realTM16v.δ s (symOf SG.z1) = (st111, symOf SG.z1, Dir.right) := by
    show delta16v s (symOf SG.z1) = _
    rw [delta16v_scanEq s hs1 hs2, delta16s_z1 s hs1 hs2]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- 一步：扫描相读 `z1`、右带到底。 -/
theorem step_z1_nil (s : Fin 116) (hs1 : 108 ≤ s.val) (hs2 : s.val < 112)
    (l : List Alph) :
    realTM16v.step ⟨s, l, symOf SG.z1, []⟩
      = ⟨st111, symOf SG.z1 :: l, blankA, []⟩ := by
  have hnh := not_halted_scan s hs1 l (symOf SG.z1) []
  have hδ : realTM16v.δ s (symOf SG.z1) = (st111, symOf SG.z1, Dir.right) := by
    show delta16v s (symOf SG.z1) = _
    rw [delta16v_scanEq s hs1 hs2, delta16s_z1 s hs1 hs2]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- 一步：扫描相读段尾（非 `z0/z1`）→ `depthBr`。 -/
theorem step_end (s : Fin 116) (hs1 : 108 ≤ s.val) (hs2 : s.val < 112)
    (l : List Alph) (g : Alph) (hg0 : g ≠ symOf SG.z0) (hg1 : g ≠ symOf SG.z1)
    (r : List Alph) :
    realTM16v.step ⟨s, l, g, r⟩ = ⟨mkNew 112 s.val (by norm_num), l, g, r⟩ := by
  have hnh := not_halted_scan s hs1 l g r
  have hδ : realTM16v.δ s g = (mkNew 112 s.val (by norm_num), g, Dir.stay) := by
    show delta16v s g = _
    rw [delta16v_scanEq s hs1 hs2, delta16s_end s hs1 hs2 g hg0 hg1]
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  rfl

/-- **扫描段整机版**：从左带 `l`、读头 `c`（`z0/z1`）、右带 `r`（全 `z0/z1`）起，
    走 `r.length + 2` 步 = 扫码 + 在段尾 `stay`；落状态 = `scanRun`，带面全记下。 -/
theorem run_scan_full :
    ∀ (s : Fin 116), 108 ≤ s.val → s.val < 112 →
      ∀ (l : List Alph) (c : Alph) (r : List Alph),
        (c = symOf SG.z0 ∨ c = symOf SG.z1) →
        (∀ g ∈ r, g = symOf SG.z0 ∨ g = symOf SG.z1) →
        realTM16v.run (r.length + 2) ⟨s, l, c, r⟩
          = ⟨scanRun s (c :: r ++ [blankA]), (c :: r).reverse ++ l, blankA, []⟩ := by
  intro s hs1 hs2 l c r hc hall
  induction r generalizing l c s with
  | nil =>
      rcases hc with hc | hc
      · subst hc
        change realTM16v.run 2 ⟨s, l, symOf SG.z0, []⟩ = _
        rw [show realTM16v.run 2 ⟨s, l, symOf SG.z0, []⟩
              = realTM16v.step (realTM16v.step ⟨s, l, symOf SG.z0, []⟩) from rfl,
            step_z0_nil s hs1 hs2 l,
            step_end s hs1 hs2 (symOf SG.z0 :: l) blankA (by decide) (by decide) []]
        have hscan : scanRun s ((symOf SG.z0 :: ([] : List Alph)) ++ [blankA])
            = mkNew 112 s.val (by norm_num) := by
          show scanRun s [symOf SG.z0, blankA] = _
          rw [scanRun_cons_right s (symOf SG.z0) [blankA] s (delta16s_z0 s hs1 hs2),
              scanRun_cons_stay s blankA []
                (by rw [delta16s_end s hs1 hs2 blankA (by decide) (by decide)]),
              delta16s_end s hs1 hs2 blankA (by decide) (by decide)]
        rw [hscan]
        simp
      · subst hc
        change realTM16v.run 2 ⟨s, l, symOf SG.z1, []⟩ = _
        rw [show realTM16v.run 2 ⟨s, l, symOf SG.z1, []⟩
              = realTM16v.step (realTM16v.step ⟨s, l, symOf SG.z1, []⟩) from rfl,
            step_z1_nil s hs1 hs2 l,
            step_end st111 (by decide) (by decide) (symOf SG.z1 :: l) blankA (by decide) (by decide) []]
        have hscan : scanRun s ((symOf SG.z1 :: ([] : List Alph)) ++ [blankA])
            = mkNew 112 st111.val (by norm_num) := by
          show scanRun s [symOf SG.z1, blankA] = _
          rw [scanRun_cons_right s (symOf SG.z1) [blankA] st111 (delta16s_z1 s hs1 hs2),
              scanRun_cons_stay st111 blankA []
                (by rw [delta16s_end st111 (by decide) (by decide) blankA (by decide) (by decide)])]
          rw [delta16s_end st111 (by decide) (by decide) blankA (by decide) (by decide)]
        rw [hscan]
        simp
  | cons b br ih =>
      rw [show (b :: br).length + 2 = (br.length + 2) + 1 by
            rw [List.length_cons]]
      rw [show realTM16v.run ((br.length + 2) + 1) ⟨s, l, c, b :: br⟩
            = realTM16v.run (br.length + 2) (realTM16v.step ⟨s, l, c, b :: br⟩) from rfl]
      rcases hc with hc | hc
      · subst hc
        rw [step_z0_cons s hs1 hs2 l b br]
        rw [ih s hs1 hs2 (symOf SG.z0 :: l) b (hall b (by simp))
              (fun g hg => hall g (List.mem_cons_of_mem _ hg))]
        have hscan : scanRun s ((symOf SG.z0 :: (b :: br)) ++ [blankA])
            = scanRun s (b :: br ++ [blankA]) :=
          scanRun_cons_right s (symOf SG.z0) (b :: br ++ [blankA]) s (delta16s_z0 s hs1 hs2)
        rw [hscan]
        simp
      · subst hc
        rw [step_z1_cons s hs1 hs2 l b br]
        rw [ih st111 (by decide) (by decide) (symOf SG.z1 :: l) b (hall b (by simp))
              (fun g hg => hall g (List.mem_cons_of_mem _ hg))]
        have hscan : scanRun s ((symOf SG.z1 :: (b :: br)) ++ [blankA])
            = scanRun st111 (b :: br ++ [blankA]) :=
          scanRun_cons_right s (symOf SG.z1) (b :: br ++ [blankA]) st111 (delta16s_z1 s hs1 hs2)
        rw [hscan]
        simp

/-- 起点构型：`descend` 相（carry=`z0`），读头在 `z0` 上，右带是 `c` 段。 -/
def startCfg (n k : ℕ) : Cfg (Fin 116) Alph :=
  ⟨descendState SG.z0, [], symOf SG.z0, (cField (W n) k).map symOf⟩

/-- `cField` 只产生 `z0/z1`。 -/
theorem cField_bits (w k : ℕ) : ∀ b ∈ cField w k, b = SG.z0 ∨ b = SG.z1 := by
  induction w generalizing k with
  | zero => intro b hb; simp [cField] at hb
  | succ w ih =>
      intro b hb
      rw [cField_succ] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · unfold bitAt; split <;> simp
      · exact ih (k / 2) b hb

/-- 一步到 `base`：`114` 上走一步状态值 = `44`。 -/
theorem step_114_val (g : Alph) (l r : List Alph) :
    (realTM16v.step ⟨(⟨114, by norm_num⟩ : Fin 116), l, g, r⟩).state.val = 44 := by
  have hnh := not_halted_scan (⟨114, by norm_num⟩ : Fin 116) (by norm_num) l g r
  have hδ : realTM16v.δ (⟨114, by norm_num⟩ : Fin 116) g = (baseBl, g, Dir.stay) := by
    show delta16v (⟨114, by norm_num⟩ : Fin 116) g = _
    rw [delta16v_eq_delta16u]
    exact depthBr_val114_to_base ⟨114, by norm_num⟩ rfl g
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  show baseBl.val = 44
  exact baseBl_val

/-- 一步到 `pushRd`：`115` 上走一步状态值 = `8`。 -/
theorem step_115_val (g : Alph) (l r : List Alph) :
    (realTM16v.step ⟨(⟨115, by norm_num⟩ : Fin 116), l, g, r⟩).state.val = 8 := by
  have hnh := not_halted_scan (⟨115, by norm_num⟩ : Fin 116) (by norm_num) l g r
  have hδ : realTM16v.δ (⟨115, by norm_num⟩ : Fin 116) g = (pushRdBl, g, Dir.stay) := by
    show delta16v (⟨115, by norm_num⟩ : Fin 116) g = _
    rw [delta16v_eq_delta16u]
    exact depthBr_val115_to_pushRd ⟨115, by norm_num⟩ rfl g
  unfold TM.step
  rw [ite_eq_right hnh, hδ]
  show pushRdBl.val = 8
  exact pushRdBl_val

/-- **整机真跑（k=0）**：从 `descend`（carry=`z0`）起，`W n + 4` 步后状态值 = `44`（`base`）。 -/
theorem k0_goes_base (n : ℕ) :
    ∃ t, (realTM16v.run t (startCfg n 0)).state.val = 44 := by
  have hall : ∀ g ∈ (cField (W n) 0).map symOf, g = symOf SG.z0 ∨ g = symOf SG.z1 := by
    intro g hg
    rcases List.mem_map.1 hg with ⟨b, hb, rfl⟩
    rcases cField_bits (W n) 0 b hb with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hrun := run_scan_full st110 (by decide) (by decide) [] (symOf SG.z0)
    ((cField (W n) 0).map symOf) (Or.inl rfl) hall
  have hlen : ((cField (W n) 0).map symOf).length + 2 = W n + 2 := by
    rw [List.length_map, cField_length]
  refine ⟨1 + (W n + 2) + 1, ?_⟩
  rw [TM.run_add, TM.run_add]
  have h1 : realTM16v.run 1 (startCfg n 0)
      = ⟨st110, [], symOf SG.z0, (cField (W n) 0).map symOf⟩ := by
    show realTM16v.step (startCfg n 0) = _
    exact step_descend SG.z0 (symOf SG.z0) [] ((cField (W n) 0).map symOf)
  rw [h1, ← hlen, hrun]
  have hscan : scanRun st110 (symOf SG.z0 :: List.map symOf (cField (W n) 0) ++ [blankA]) = st114 := by
    rw [List.cons_append,
        scanRun_cons_right st110 (symOf SG.z0) _ st110 (delta16s_z0 st110 (by decide) (by decide)),
        scan_run_carry n 0 (Nat.two_pow_pos _), ite_eq_left rfl, depthBrOf_z0]
  rw [hscan]
  exact step_114_val blankA _ _

/-- **整机真跑（k>0）**：从 `descend`（carry=`z0`）起，`W n + 4` 步后状态值 = `8`（`pushRd`）。 -/
theorem kpos_goes_pushRd (n k : ℕ) (hk : k < 2 ^ W n) (hk0 : k ≠ 0) :
    ∃ t, (realTM16v.run t (startCfg n k)).state.val = 8 := by
  have hall : ∀ g ∈ (cField (W n) k).map symOf, g = symOf SG.z0 ∨ g = symOf SG.z1 := by
    intro g hg
    rcases List.mem_map.1 hg with ⟨b, hb, rfl⟩
    rcases cField_bits (W n) k b hb with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hrun := run_scan_full st110 (by decide) (by decide) [] (symOf SG.z0)
    ((cField (W n) k).map symOf) (Or.inl rfl) hall
  have hlen : ((cField (W n) k).map symOf).length + 2 = W n + 2 := by
    rw [List.length_map, cField_length]
  refine ⟨1 + (W n + 2) + 1, ?_⟩
  rw [TM.run_add, TM.run_add]
  have h1 : realTM16v.run 1 (startCfg n k)
      = ⟨st110, [], symOf SG.z0, (cField (W n) k).map symOf⟩ := by
    show realTM16v.step (startCfg n k) = _
    exact step_descend SG.z0 (symOf SG.z0) [] ((cField (W n) k).map symOf)
  rw [h1, ← hlen, hrun]
  have hscan : scanRun st110 (symOf SG.z0 :: List.map symOf (cField (W n) k) ++ [blankA]) = st115 := by
    rw [List.cons_append,
        scanRun_cons_right st110 (symOf SG.z0) _ st110 (delta16s_z0 st110 (by decide) (by decide)),
        scan_run_carry n k hk, ite_eq_right hk0, depthBrOf_z1]
  rw [hscan]
  exact step_115_val blankA _ _

/-! ## §6 公理自检 -/

#print axioms descend_enters_scan
#print axioms descend16_enters_108
#print axioms descendState_bl_val
#print axioms delta16v_agrees_new
#print axioms delta16v_agrees_old_nondescend
#print axioms delta16u_descend_gen
#print axioms delta16v_eq_delta16u
#print axioms diffCount16v_eq
#print axioms delta16v_114_to_base
#print axioms delta16v_115_to_pushRd
#print axioms k0_scan_then_base
#print axioms kpos_scan_then_pushRd
#print axioms realTM16v
#print axioms accept16v_val
#print axioms reject16v_val
#print axioms not_halted_scan
#print axioms not_halted_descend
#print axioms delta16v_scanEq
#print axioms step_descend
#print axioms step_z0_cons
#print axioms step_z0_nil
#print axioms step_z1_cons
#print axioms step_z1_nil
#print axioms step_end
#print axioms run_scan_full
#print axioms cField_bits
#print axioms step_114_val
#print axioms step_115_val
#print axioms k0_goes_base
#print axioms kpos_goes_pushRd
#print axioms n108_ne_8
#print axioms n16_ne_108
#print axioms n16_ne_44
#print axioms n44_ne_8
#print axioms n0_ne_5

end SavitchDescendScan
end PvsNP
