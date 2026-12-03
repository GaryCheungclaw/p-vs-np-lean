/-
# L13e · 深度语义进 δ：`depthBr` 按进位二选一（`base` / `pushRd`）

**首句**：本文件把「k = 0 走基例」真正写进转移表：新机 `delta16u` 在 `depthBr` 的
两个可达变体上分叉——carry=`z0`（状态 `114`）→ `base`（`44`），
carry=`z1`（状态 `115`）→ `pushRd`（`8`）；其余格**逐字**沿用 `delta16s`。

## 落点 / 方向为什么是这样（带面读法）

`depthBr` 的读头停在 `c` 段之后的那一格：扫描机的段尾判据是「读到非 `z0/z1` 符号」
（`SavitchDepthScan.delta16s_end`），帧布局上紧跟 `cField` 的是空白（扫描主张里显式拼
`blankA`，见 `scan_run_carry` 的 `++ [blankA]`）。`base` / `pushRd` 都是旧相，入口边在
自己的相里从这一格起算，所以 `depthBr → base/pushRd` 这一边 **`Dir.stay`、字母 `g`
原样回写**，读头位置不改。进位在 `depthBr` 只当判零旗标用：判完就清成 `bl`
（`44 = 11·4 + carryIdx bl`、`8 = 2·4 + carryIdx bl`），旧相自己会重设进位。

## 与卡面草稿的一处出入（按源码定）

卡面草稿写返回类型 `Fin 116 × Dir × Alph`；`delta16s` 的返回类型是
`Fin 116 × Alph × Dir`（状态, 字母, 方向）。为了让 `else delta16s s g` 直接接上，
`delta16u` **沿用 `delta16s` 的三元组顺序**，方向仍在最后一位。

## 诚实边界

1. `descend → depthTst` **仍未进** `delta16` / `delta16u`：`delta16u` 只在 `delta16s`
   之上改 `depthBr` 的两个可达变体（`114`/`115`），`descend` 仍走 `delta16g` 的旧出口。
   这是下一步。
2. `delta16u` 是候选机：本卡只证「二选一进 δ + 其余格逐字不变」。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`114 → 44`、`115 → 8`；**114 ≠ 44**、**115 ≠ 8**、**44 ≠ 8**。
差异格数实测 **10 = 2 个状态 × 5 个字母**（卡面猜的 8 是按 4 个进位算的，但
`Alph = Fin 5`：4 个 `SG` 符号 + 空白；按实测记 10）。
-/

import PvsNP.SavitchDepthBranch
import PvsNP.SavitchDepthScan
import PvsNP.SavitchFrameDepth

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthDecide

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchCounterAudit SavitchDepthBranch
  SavitchDepthScan SavitchFrameDepth

/-! ## §1 落点字面（按源码：`base` 相位 11、`pushRd` 相位 2，进位 `bl`）

`st13 p c` 的状态号 = `phIdx13 p * 4 + carryIdx c`，`upQ` 抬进 `Fin 116`。 -/

/-- `base` 的 carry=`bl` 状态（`44 = 11·4 + 0`）。 -/
def baseBl : Fin 116 := upQ (st13 (.p11 (.p10 .base)) SG.bl)

/-- `pushRd` 的 carry=`bl` 状态（`8 = 2·4 + 0`）。 -/
def pushRdBl : Fin 116 := upQ (st13 (.p11 (.p10 .pushRd)) SG.bl)

theorem baseBl_val : baseBl.val = 44 := by decide

theorem pushRdBl_val : pushRdBl.val = 8 := by decide

/-- 两个落点不同（二选一不是常函数）。 -/
theorem baseBl_ne_pushRdBl : baseBl ≠ pushRdBl := by decide

/-! ## §2 新 δ：`depthBr` 按进位二选一 -/

/-- **`delta16u`**：`depthBr` 的 `z0` 变体（`114`）→ `base`，
`z1` 变体（`115`）→ `pushRd`（落点/方向见文件头）；其余格逐字 `delta16s`。 -/
def delta16u (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if s.val = 114 then (baseBl, g, Dir.stay)
  else if s.val = 115 then (pushRdBl, g, Dir.stay)
  else delta16s s g

/-- 带 `114` 进位的任意状态：一律落 `base`（`stay`、字母原样）。 -/
theorem depthBr_val114_to_base (s : Fin 116) (h : s.val = 114) (g : Alph) :
    delta16u s g = (baseBl, g, Dir.stay) := by
  unfold delta16u
  rw [ite_eq_left h]

/-- 带 `115` 进位的任意状态：一律落 `pushRd`（`stay`、字母原样）。 -/
theorem depthBr_val115_to_pushRd (s : Fin 116) (h : s.val = 115) (g : Alph) :
    delta16u s g = (pushRdBl, g, Dir.stay) := by
  unfold delta16u
  rw [ite_eq_right (by omega : ¬ s.val = 114), ite_eq_left h]

/-! ## §3 验收 1：非 depthBr 格逐字 = `delta16s` -/

/-- **验收 1（逐格版）**：不在 `114`/`115` 上的格，`delta16u` = `delta16s` 逐字。 -/
theorem delta16u_elsewhere (s : Fin 116) (g : Alph)
    (h0 : s.val ≠ 114) (h1 : s.val ≠ 115) :
    delta16u s g = delta16s s g := by
  unfold delta16u
  rw [ite_eq_right h0, ite_eq_right h1]

/-- `delta16s` 在 `depthBr` 段（`≥ 112`）的显式形状：一律落 `base` 的 `44 + 进位`。
    （这是旧机：它把判零旗标当进位带进 `base`，本卡正是要改这一点。） -/
theorem delta16s_depthBr (s : Fin 116) (h : 112 ≤ s.val) (g : Alph) :
    delta16s s g = (mkNew 44 s.val (by norm_num), g, Dir.stay) := by
  unfold delta16s
  rw [ite_eq_right (by omega : ¬ s.val < 108), ite_eq_right (by omega : ¬ s.val < 112)]
  unfold delta16
  rw [dite_eq_right (by omega : ¬ s.val < 108), ite_eq_right (by omega : ¬ s.val < 112)]

theorem delta16s_st114_val (g : Alph) : (delta16s st114 g).1.val = 46 := by
  rw [delta16s_depthBr st114 (by decide) g]
  show 44 + st114.val % 4 = 46
  decide

theorem delta16s_st115_val (g : Alph) : (delta16s st115 g).1.val = 47 := by
  rw [delta16s_depthBr st115 (by decide) g]
  show 44 + st115.val % 4 = 47
  decide

/-- **验收 1（差异集刻画）**：`delta16u` 与 `delta16s` 恰在两个 depthBr 变体上不同。 -/
theorem delta16u_diff_iff (s : Fin 116) (g : Alph) :
    delta16u s g ≠ delta16s s g ↔ s.val = 114 ∨ s.val = 115 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    exact h (delta16u_elsewhere s g hc.1 hc.2)
  · rintro (h | h)
    · have hs : s = st114 := Fin.ext h
      subst hs
      have hu : (delta16u st114 g).1.val = 44 := by
        rw [depthBr_val114_to_base st114 (by decide) g]
        exact baseBl_val
      intro heq
      have hc := congrArg (fun r => r.1.val) heq
      rw [hu, delta16s_st114_val g] at hc
      exact (by norm_num : (44 : ℕ) ≠ 46) hc
    · have hs : s = st115 := Fin.ext h
      subst hs
      have hu : (delta16u st115 g).1.val = 8 := by
        rw [depthBr_val115_to_pushRd st115 (by decide) g]
        exact pushRdBl_val
      intro heq
      have hc := congrArg (fun r => r.1.val) heq
      rw [hu, delta16s_st115_val g] at hc
      exact (by norm_num : (8 : ℕ) ≠ 47) hc

/-- 差异集恰是 `{114, 115} × 全部字母`（由 `delta16u_diff_iff` 逐格判定）。 -/
theorem delta16u_diff_set :
    (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
      (fun p => delta16u p.1 p.2 ≠ delta16s p.1 p.2))
      = ({st114, st115} : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    rcases (delta16u_diff_iff p.1 p.2).1 h with hv | hv
    · left
      apply Fin.ext
      simpa [st114] using hv
    · right
      apply Fin.ext
      simpa [st115] using hv
  · rintro (h | h)
    · exact (delta16u_diff_iff p.1 p.2).2 (Or.inl (by rw [h]; rfl))
    · exact (delta16u_diff_iff p.1 p.2).2 (Or.inr (by rw [h]; rfl))

theorem card_st114_st115 : ({st114, st115} : Finset (Fin 116)).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [st114, st115])]
  simp

/-- **差异格数（实测）**：`(状态, 字母)` 对里 δ 不同的个数 = `2 状态 × 5 字母 = 10`
    （不是卡面猜的 8：`Alph = Fin 5`）。 -/
def diffCount16u : ℕ :=
  (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta16u p.1 p.2 ≠ delta16s p.1 p.2)).card

theorem diffCount16u_eq : diffCount16u = 10 := by
  unfold diffCount16u
  rw [delta16u_diff_set, Finset.card_product, card_st114_st115]
  simp

/-! ## §4 验收 2/3：二选一的两条定理 -/

/-- **验收 2**：`depthBr` 的 `z0` 变体（`114`）→ `base`（状态号 `44`）。 -/
theorem depthBr_z0_to_base (g : Alph) :
    (delta16u (⟨114, by norm_num⟩ : Fin 116) g).1.val = 44 := by
  rw [depthBr_val114_to_base ⟨114, by norm_num⟩ rfl g]
  exact baseBl_val

/-- **验收 3**：`depthBr` 的 `z1` 变体（`115`）→ `pushRd`（状态号 `8`）。 -/
theorem depthBr_z1_to_pushRd (g : Alph) :
    (delta16u (⟨115, by norm_num⟩ : Fin 116) g).1.val = 8 := by
  rw [depthBr_val115_to_pushRd ⟨115, by norm_num⟩ rfl g]
  exact pushRdBl_val

/-! ## §5 验收 4：与规格对上（`k = 0 → frameDepth = some 0 → 进位 z0 → base`） -/

/-- **验收 4**：`k = 0` 的帧走到底，`delta16u` 的落点就是 `base`。
    链路逐段引用已有定理：
    ① `SavitchFrameDepth.frameDepth_cField`：`k=0 → frameDepth = some 0`；
    ② `SavitchFrameDepth.frameDepth_zero_iff_carry`：`some 0 ⟺` 扫描落 `z0` 变体（`114`）；
    ③ `depthBr_val114_to_base`：`114 → baseBl`。 -/
theorem depth_zero_chain (l rest : List Alph) (w : ℕ) (hl : l.length = 1 + 2 * w)
    (g : Alph) :
    (delta16u (scanRun st110 ((cField w 0).map symOf ++ [blankA])) g).1 = baseBl := by
  -- ① 带面读数：k=0 读出 some 0
  have hz : frameDepth (l ++ (cField w 0).map symOf ++ rest) w = some 0 :=
    frameDepth_cField l rest w 0 (Nat.two_pow_pos w) hl
  -- ② 读数 0 ⟺ 扫描落 z0 变体 114
  have hcarry :=
    (frameDepth_zero_iff_carry l rest w 0 (Nat.two_pow_pos w) hl).1 hz
  -- ③ δ：114 → base
  rw [hcarry, depthBrOf_z0, depthBr_val114_to_base st114 (by decide) g]

/-! ## §6 数字（`#eval` + 定理） -/

#eval (114 : ℕ)
#eval (115 : ℕ)
#eval baseBl.val
#eval pushRdBl.val
#eval (delta16u st114 (symOf SG.z0)).1.val
#eval (delta16u st115 (symOf SG.z1)).1.val
#eval (delta16s st114 (symOf SG.z0)).1.val
#eval diffCount16u

/-- 账不能兑水：`114 ≠ 44`。 -/
theorem n114_ne_44 : (114 : ℕ) ≠ 44 := by norm_num

/-- 账不能兑水：`115 ≠ 8`。 -/
theorem n115_ne_8 : (115 : ℕ) ≠ 8 := by norm_num

/-- 两臂落点可分：`44 ≠ 8`。 -/
theorem n44_ne_8 : (44 : ℕ) ≠ 8 := by norm_num

/-- 差异格数不是卡面猜的 8：`10 ≠ 8`。 -/
theorem n10_ne_8 : (10 : ℕ) ≠ 8 := by norm_num

/-! ## §7 公理自检 -/

#print axioms baseBl_val
#print axioms pushRdBl_val
#print axioms baseBl_ne_pushRdBl
#print axioms delta16u_elsewhere
#print axioms delta16s_depthBr
#print axioms delta16s_st114_val
#print axioms delta16s_st115_val
#print axioms delta16u_diff_iff
#print axioms delta16u_diff_set
#print axioms card_st114_st115
#print axioms diffCount16u_eq
#print axioms depthBr_val114_to_base
#print axioms depthBr_val115_to_pushRd
#print axioms depthBr_z0_to_base
#print axioms depthBr_z1_to_pushRd
#print axioms depth_zero_chain
#print axioms n114_ne_44
#print axioms n115_ne_8
#print axioms n44_ne_8
#print axioms n10_ne_8

end SavitchDepthDecide
end PvsNP
