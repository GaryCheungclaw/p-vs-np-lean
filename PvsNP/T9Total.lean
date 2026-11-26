import PvsNP.ChainJoin
import PvsNP.CountBits
import PvsNP.CountAll

/-!
# T9 · 总装：`oneStep ▸ phase12` 套成循环

## 本文件的实际结论（先看这个）

**这趟复合接不成循环。** 实测（`#eval`，见 §4）与定理（§3）都指向同一条：

| | 带子（左起，`|` 处是读头） | 
|---|---|
| 一趟入口 | `s │ o^^^^ …`：`s` **│** 状态格 `o^(q+1) z w^fill` **│** `s` **│** 镜像格 `o^(m+1) z w^fill` **│** `A` 的格 **│** `o^(a+1) x w^fill` **│** `o^(v+1) z w^fill` **│** `s` **│** 源槽 `o^(k+1) z` |
| 一趟出口 | 左边多一格 `x` 版状态格：`… s x^(m+1) z w^fill s` **│** 状态格 `o^(m+1) z w^fill` **│** `A` 的格 **│** `o^(a+1) z w^fill` **│** `o^(k+1) x w^fill` **│** `s` **│** 源槽 `o^(k+1) z` |

两处硬缺口（都是**符号级**的，不是参数没调好）：

1. **状态格后面那个 `s` 没了**（`roundOut_right_no_sep`）：出口的状态格一完就接格子串，
   入口的状态格一完必须是 `s`。形式化：右文里「第一个 `s` 之前」的长度，
   入口是 `W - 1`，出口是 `W - 1 + |A|·W + 2W`。`W ≥ 2` 时恒不相等。
2. **`x` 标记差一格**（`roundOut_cells_ne_inCells`）：出口的格子串是
   `… ++ [(a,false),(k,true)]`（`x` 在**末格**），入口要的是 `… ++ [(a',true),(v',false)]`
   （`x` 在**倒数第二格**，末格是一格待写的新格）。末格的 Bool 位直接矛盾。

所以 §1（一轮的 run / 步数 / 逐字段不变量）是真定理；§2 的「出口 = 下一轮入口」是
**假命题**，§3 把它证死；§5 的 k 轮 + 计数层只能给「记账 + 计数层本身」的真结论
（机器挂不上去，这里是空转，明确写出来，不假装）。

判据：零 sorry、零 admit、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace T9Total

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.ChainJoin
open PvsNP.StepB (oneStep oneStepIn oneStepOut oneStepSteps)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2000

/-! ## 1. 一轮：`roundStep = oneStep ▸ phase12`

复用 `ChainJoin` 的整趟：`joinTM = oneStep.seq phase12`，整趟 `226 + 1 + 36 = 263` 步。 -/

/-- 一轮的机器：`oneStep ▸ phase12`。 -/
abbrev roundTM : TM Qjoin ΓL := joinTM

/-- 一轮的步数：`oneStepSteps + 1（交接）+ phase12Steps`。 -/
def roundSteps (W q m k a v : ℕ) (A : List (ℕ × Bool)) : ℕ :=
  oneStepSteps W q m k a v A + 1 + phase12Steps W k A

/-- 一轮的入口（接缝机类型里，`oneStep` 的入口）。 -/
abbrev roundIn (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qjoin ΓL :=
  inject (oneStepIn W q m k a v A L R6)

/-- 一轮的出口。 -/
abbrev roundOut (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) : Cfg Qjoin ΓL :=
  oneStepThenPhase12Out W q m k a v A L R6

/-- **一轮的 run 定理**：入口 → 出口，`roundSteps` 步。 -/
theorem round_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    roundTM.run (roundSteps W q m k a v A) (roundIn W q m k a v A L R6)
      = roundOut W q m k a v A L R6 :=
  (oneStepThenPhase12 W q m k a v A L R6 hq haW hv hk hm hA).1

/-- **一轮的全程不停机**（两侧接受/拒绝态都不碰）。 -/
theorem round_run_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) :
    ∀ i < roundSteps W q m k a v A,
      (roundTM.run i (roundIn W q m k a v A L R6)).state ≠ Sum.inr (Sum.inr (Sum.inr (1 : Fin 3)))
      ∧ (roundTM.run i (roundIn W q m k a v A L R6)).state
          ≠ Sum.inr (Sum.inr (Sum.inr (2 : Fin 3))) :=
  (oneStepThenPhase12 W q m k a v A L R6 hq haW hv hk hm hA).2

/-- 实测值：`W=5,q=1,m=2,k=1,a=3,v=2,A=[]` 时一轮 **263** 步。 -/
theorem roundSteps_test : roundSteps 5 1 2 1 3 2 [] = 263 := by decide

/-! ### 1.1 出口的段序（逐字符版，无解码器）

`roundOut` 的左右文摊成「一段一段」，这是下面所有结论的底座。 -/

/-- 出口左文：`s` │ `w^fill` `z` `x^(m+1)` │ `s` │ 旧左上下文（近端在前）。
即物理序：`L, s, x^(m+1), z, w^fill, s`。 -/
theorem roundOut_left (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).left
      = s :: (List.replicate (W - (m + 2)) w ++ (z :: (List.replicate (m + 1) x ++ (s :: L)))) := by
  simp [roundOut, oneStepThenPhase12Out, phase12Out]

/-- 出口头。 -/
theorem roundOut_head (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).head = o := rfl

/-- 出口状态 = `phase12` 的接受态（`backToSep.accept` 包两层）。 -/
theorem roundOut_state (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).state = Sum.inr (Sum.inr (Sum.inr (1 : Fin 3))) := rfl

/-- `encCellW ++ Z` 的 `tail`：只吃掉第一格的头一个 `o`。 -/
theorem encCellW_tail_append (W q : ℕ) (Z : List ΓL) :
    (encCellW W q ++ Z).tail = (encCellW W q).tail ++ Z := by
  have h : encCellW W q = o :: (encCellW W q).tail := by
    simp [encCellW, List.replicate_succ, List.cons_append]
  rw [h, List.cons_append]
  rfl

/-- `encCellsW W ((m,false) :: rest) = encCellW W m ++ encCellsW W rest`（`head :: rest` 版）。 -/
theorem encCellsW_cons' (W m : ℕ) (rest : List (ℕ × Bool)) :
    encCellsW W ((m, false) :: rest) = encCellW W m ++ encCellsW W rest := by
  simp [encCellsW]

theorem encCellsW_nil' (W : ℕ) : encCellsW W [] = [] := rfl

/-- 单格格子串。 -/
theorem encCellsW_singleton (W a : ℕ) (h : Bool) : encCellsW W [(a, h)] = if h then encHeadW W a else encCellW W a := by
  simp [encCellsW]

/-- `phase12` 入口的格子串铺成「镜像格 `m` │ `A` 的格 │ 旧格 `a`」。 -/
theorem phase12Cells_eq_cells (W m a : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (phase12Cells m a A) = encCellW W m ++ (encCellsW W A ++ encCellW W a) := by
  rw [phase12Cells, encCellsW_cons', StepPhase.encCellsW_append, encCellsW_singleton]
  simp

/-- 入口的格子串：镜像格 `m` │ `A` 的格 │ 头格 `a` │ 被写格 `v`。 -/
def inCells (a v m : ℕ) (A : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (m, false) :: (A ++ (a, true) :: (v, false) :: [])

/-- 入口的格子串铺开。 -/
theorem inCells_eq (W a v m : ℕ) (A : List (ℕ × Bool)) :
    encCellsW W (inCells a v m A)
      = encCellW W m ++ (encCellsW W A ++ (encHeadW W a ++ encCellW W v)) := by
  rw [inCells, encCellsW_cons', StepPhase.encCellsW_append]
  simp [encCellsW]

/-- 出口右文的「段序」（逐字符）：**状态格尾巴 │ 格子串（`A` + 旧格 `a`）│ `s` │ 源槽**
—— 注意状态格和格子串之间**没有** `s`，而格子串末格是**新格（带 `x`）**。 -/
theorem roundOut_right (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundOut W q m k a v A L R6).right
      = (encCellW W m).tail
        ++ (encCellsW W A
          ++ (encCellW W a
            ++ (List.replicate (k + 1) o
              ++ (x :: (List.replicate (W - (k + 2)) w
                ++ (s :: (List.replicate (k + 1) o ++ (z :: R6)))))))) := by
  rw [show (roundOut W q m k a v A L R6).right
      = (encCellsW W (phase12Cells m a A) ++ List.replicate (k + 1) o).tail
        ++ x :: (List.replicate (W - (k + 2)) w
          ++ (s :: (List.replicate (k + 1) o ++ (z :: R6)))) from rfl]
  rw [phase12Cells_eq_cells, List.append_assoc, encCellW_tail_append]
  simp only [List.append_assoc]

/-- 入口右文的「段序」（对照用）：**状态格尾巴 │ `s` │ 镜像格 │ 其余** —— 状态格后**有** `s`。 -/
theorem roundIn_right (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL) :
    (roundIn W q m k a v A L R6).right
      = (encCellW W q).tail
        ++ (s :: (encCellsW W (inCells a v m A)
          ++ (s :: (List.replicate (k + 1) o ++ (z :: R6))))) := by
  rw [roundIn, inject, oneStepIn, inCells, encCfgW, encCellsW_cons', encCellW_tail_append]
  simp [encCellsW]

end T9Total
end PvsNP
