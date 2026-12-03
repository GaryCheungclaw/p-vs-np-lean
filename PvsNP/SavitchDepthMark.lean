/-
# L13a · 深度量的重定义：`md` 的**位置**而不是个数

本文件**只新建**，不改任何已有文件。零 `sorry` / `admit` / 新 `axiom`；
公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 一句话

L12w 实测：「`md` 的**个数**」不是递归深度（清栈把栈顶搬进左带，个数反而 +1）。
本卡改量 **`md` 在左带里的位置**：`firstMark` 找第一个 `md` 的下标，`markDist` 把它
折算成「离列表末端还有多远」。三段（清栈 / 圈体 / 上升）各测一遍，符号以 `#eval` 为准。

## 下标语义（**代码里 `Cfg.left` 是「最近的在前」**，见 `SimRel.lean` §2）

- `firstMark l`：从左往右扫 `l`，第一个 `md`（编码 `1`）的**从 0 起下标**；无 `md` 记 `none`。
- `markDist l`：`= l.length - (index+1)`；无 `md` 记 `0`。
- ⚠️ 本仓库 `Cfg.left` 的头格在**列表左端**，所以下标 0 = 离读头最近的格；
  于是 `markDist` 实际量的是「第一个 `md` 到**列表末端**的格数」。
  换一个记法（把左带按带面画成「…末端 …… 读头」）它就是「离读头多远」。
  两套读法在 §2 用 `headDist`（= 下标本身，离头距离）并列给出，不留含糊。

## 实测（`#eval`，**不预设符号**）

| 段 | 左带 `markDist` | 左带 `firstMark`（离头下标） |
|---|---|---|
| 清栈 `popRd → bkJoin`（4 步） | `3 → 3`（**0**：左带逐字不变） | `0 → 0` |
| 圈体 `postMerge → bkJoin`（4 步） | `1 → 1`（**0**：`z1` 插在近端，两端同增 1） | `0 → 1`（**+1**：被推远一格） |
| 上升 `peekGo → pushRd`（`d+3` 步，`d=3`） | `1 → 1`（**0**：`d+1` 个空白插在近端） | `0 → 4`（**+4**） |

清栈另有一个「读后中间态」口径：`popRd` 之后 `md` 已在读头格、左带只剩栈尾
（`firstMark` 从 `1` 变 `0`，即搬到了最靠读头处 = 位置 −1）；这正是 L12w 里
「左带个数 1 → 2」的那次搬运。**个数 +1 ⇔ 同一个 `md` 从中间态的位置 1 挪到 0**。
-/

import PvsNP.SavitchDepthInvariant
import PvsNP.SavitchAscendRepair

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthMark

open SavitchStackTM SavitchRealTM SavitchNoPend SavitchEdgePlan SavitchFinalLoop
  SavitchRealTQBF2 SavitchRound96 SavitchPushExit SavitchDepth2 SavitchBackMerge
  SavitchDriverBackFix SavitchEnc13Shapes SavitchAscendAlign
  SavitchClearStackRun SavitchLoopBodyRun SavitchAscendRun

/-! ## §1 定义 -/

/-- `md` 的带符号（`symOf SG.md = 1`）。 -/
abbrev mdA : Alph := symOf SG.md

/-- 第一个 `md` 的从 0 起下标；无 `md` 记 `none`。 -/
def firstMark : List Alph → Option ℕ
  | [] => none
  | a :: as => if a = mdA then some 0 else (firstMark as).map (· + 1)

/-- `md` 到列表末端的格数：`length - (index+1)`；无 `md` 记 `0`。 -/
def markDist (l : List Alph) : ℕ :=
  match firstMark l with
  | none => 0
  | some i => l.length - (i + 1)

/-- 对照量：`md` 到**读头**的格数（= 下标本身，`Cfg.left` 最近在前）。 -/
def headDist (l : List Alph) : ℕ :=
  match firstMark l with
  | none => 0
  | some i => i

/-! ## §2 基本引理 -/

/-- `md` 在头部：下标 0。 -/
theorem firstMark_md_cons (l : List Alph) : firstMark (mdA :: l) = some 0 := by
  simp [firstMark]

/-- 非 `md` 在头部：整体下标后移一位。 -/
theorem firstMark_ne_cons (a : Alph) (l : List Alph) (h : a ≠ mdA) :
    firstMark (a :: l) = (firstMark l).map (· + 1) := by
  simp [firstMark, h]

/-- 找到的下标必在长度内。 -/
theorem firstMark_lt {l : List Alph} {i : ℕ} (h : firstMark l = some i) : i < l.length := by
  induction l generalizing i with
  | nil => rw [firstMark] at h; exact absurd h (by simp)
  | cons a as ih =>
      by_cases ha : a = mdA
      · have h0 : firstMark (a :: as) = some 0 := by simp [firstMark, ha]
        rw [h0] at h
        have hi : i = 0 := (Option.some.inj h).symm
        subst hi; simp
      · rw [firstMark_ne_cons a as ha] at h
        cases hf : firstMark as with
        | none => rw [hf] at h; simp at h
        | some j =>
            rw [hf] at h
            simp only [Option.map_some, Option.some.injEq] at h
            have hj : j < as.length := ih hf
            simp only [List.length_cons]
            omega

/-- 头部不是 `md`：`markDist` 不变（近端插格，长度与下标同增 1）。 -/
theorem markDist_cons_ne (a : Alph) (l : List Alph) (h : a ≠ mdA) :
    markDist (a :: l) = markDist l := by
  unfold markDist
  rw [firstMark_ne_cons a l h]
  cases hf : firstMark l with
  | none => simp
  | some i =>
      have hi : i < l.length := firstMark_lt hf
      simp only [Option.map_some, List.length_cons]
      omega

/-- 头部是 `md`：`markDist = 剩余长度`。 -/
theorem markDist_md_cons (l : List Alph) : markDist (mdA :: l) = l.length := by
  unfold markDist
  rw [firstMark_md_cons]
  simp

/-- 空白串插在近端：`markDist` 不变。 -/
theorem markDist_blanks (d : ℕ) (L : List Alph) :
    markDist (List.replicate d blankA ++ L) = markDist L := by
  induction d with
  | zero => simp
  | succ j ih =>
      rw [List.replicate_succ, List.cons_append,
        markDist_cons_ne blankA _ (by decide), ih]

/-- 空白串插在近端：`firstMark` 的下标整体 +`d`。 -/
theorem firstMark_blanks (d : ℕ) (L : List Alph) :
    firstMark (List.replicate d blankA ++ L) = (firstMark L).map (· + d) := by
  induction d with
  | zero => simp
  | succ j ih =>
      rw [List.replicate_succ, List.cons_append,
        firstMark_ne_cons blankA _ (by decide), ih]
      cases hf : firstMark L with
      | none => rfl
      | some i =>
          simp only [Option.map_some, Option.some.injEq]
          omega

/-! ## §3 三段实测（验收 1、2、3） -/

/-- **清栈 4 步**：落点左带与起点左带逐字相同（`md` 只是被写回原位），
`markDist` 变化 **0**。 -/
theorem markDist_clear_stack (n : ℕ) (c : SG) (stk scr : List SG) :
    markDist ((realTM15.run 4 (enc13 n ⟨c, .p11 (.p10 .popRd), stk, scr⟩)).left)
      = markDist (stk.map symOf) := by
  rw [clear_stack_run]
  cases stk with
  | nil => simp [markDist, firstMark, enc13, mdA, symOf, sgOf, blankA, headSym]
  | cons a as => simp only [enc13, List.tail_cons, headSym_cons, sgOf_symOf]

/-- **圈体 4 步**：左带近端插一个 `z1`，`markDist` 变化 **0**。 -/
theorem markDist_loop_body (c : SG) (L rest : List Alph) :
    markDist ((realTM15.run 4
      (⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩
        : Cfg (Fin 108) Alph)).left)
      = markDist L := by
  rw [postMerge_to_bkJoin_run]
  exact markDist_cons_ne (symOf SG.z1) L (by decide)

/-- **上升整段 `d+3` 步**：左带近端插 `d+1` 个空白，`markDist` 变化 **0**。 -/
theorem markDist_ascend (d : ℕ) (c : SG) (L R : List Alph) :
    markDist ((realTM15.run (d + 3)
      (⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
        : Cfg (Fin 108) Alph)).left)
      = markDist L := by
  rw [ascend_run]
  exact markDist_blanks (d + 1) L

/-- 圈体：`firstMark` 下标 **+1**（`md` 被推远一格）。 -/
theorem firstMark_loop_body (c : SG) (L rest : List Alph) :
    firstMark ((realTM15.run 4
      (⟨st13 (.p11 (.p10 .postMerge)) c, L, symOf SG.z1, rest⟩
        : Cfg (Fin 108) Alph)).left)
      = (firstMark L).map (· + 1) := by
  rw [postMerge_to_bkJoin_run, firstMark_ne_cons _ _ (by decide)]

/-- 上升：`firstMark` 下标整体 **+`d+1`**。 -/
theorem firstMark_ascend (d : ℕ) (c : SG) (L R : List Alph) :
    firstMark ((realTM15.run (d + 3)
      (⟨sPeek c, L, blankA, List.replicate d blankA ++ (symOf SG.md :: R)⟩
        : Cfg (Fin 108) Alph)).left)
      = (firstMark L).map (· + (d + 1)) := by
  rw [ascend_run, firstMark_blanks]

/-! ## §4 与 L12w 的关系（验收 4）：个数 +1 的那次搬运是「位置 −1」

清栈的「读后中间态」（`popRd` 已读，`md` 上了读头格）左带 = 栈尾：
`firstMark` 从 `1` 变 `0`（搬到了最靠读头处），而落地左带里的 `md` 个数从 `1` 变 `2`
（L12w 的 +1）。两者是**同一件事的两面**，不是矛盾：新增的那个 `md` 正是位置更浅（下标 −1）。
圈体 / 上升相反：个数不变，位置被推远（下标 +1 / +`d+1`）。 -/
theorem clear_mid_and_land :
    firstMark [symOf SG.z1, mdA, symOf SG.z0] = some 1 ∧
    firstMark [mdA, symOf SG.z1, mdA, symOf SG.z0] = some 0 := by
  constructor <;> decide

/-! ## §5 数字 -/

/-- 清栈实例：两层帧。 -/
def clearStk : List SG := [SG.md, SG.z1, SG.md, SG.z0]

/-- 圈体实例左带。 -/
def loopL : List Alph := [mdA, symOf SG.z0]

-- 清栈：`3 → 3`
#eval markDist (clearStk.map symOf)
#eval markDist ((sgOf (headSym clearStk) :: clearStk.tail).map symOf)
-- 圈体：`1 → 1`，下标 `0 → 1`
#eval markDist loopL
#eval markDist (symOf SG.z1 :: loopL)
#eval firstMark (symOf SG.z1 :: loopL)
-- 上升（d = 3）：`1 → 1`，下标 `0 → 4`
#eval markDist ([mdA, mdA] : List Alph)
#eval markDist (List.replicate 4 blankA ++ ([mdA, mdA] : List Alph))
#eval firstMark (List.replicate 4 blankA ++ ([mdA, mdA] : List Alph))

/-- 三段 `markDist` 实测值：`3`、`1`、`1`。 -/
theorem num_marks : markDist (clearStk.map symOf) = 3 ∧
    markDist loopL = 1 ∧
    markDist (List.replicate 4 blankA ++ ([mdA, mdA] : List Alph)) = 1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- **`1 ≠ 0`**。 -/
theorem one_ne_zero : (1 : ℕ) ≠ 0 := by decide

/-- **`2 ≠ 1`**。 -/
theorem two_ne_one : (2 : ℕ) ≠ 1 := by decide

/-! ## §6 公理表 -/

#print axioms firstMark_ne_cons
#print axioms firstMark_lt
#print axioms markDist_cons_ne
#print axioms markDist_blanks
#print axioms firstMark_blanks
#print axioms markDist_clear_stack
#print axioms markDist_loop_body
#print axioms markDist_ascend
#print axioms firstMark_loop_body
#print axioms firstMark_ascend
#print axioms clear_mid_and_land
#print axioms num_marks
#print axioms one_ne_zero
#print axioms two_ne_one

end SavitchDepthMark
end PvsNP
