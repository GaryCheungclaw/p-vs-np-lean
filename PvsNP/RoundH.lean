import PvsNP.SpaceBound
import PvsNP.RevCellsH
import PvsNP.MulOnTapeH
import PvsNP.InterpRoundH

/-!
# P14 `RoundH`：回合闭合第一块 —— `addTM`（一元加法 `hw^a ho hw^b → hw^(a+b)`）

对账表见 `NOTES_P14_PLAN.md`。本文件先交第一块（卡片第二步 1）。

## 关键发现（省掉整台 swap 机）

`hw^a ho hw^b → hw^(a+b)` 不需要相邻交换：**把间隔 `ho` 改写成 `hw`（+1），
再把 b 块末格的 `hw` 改写成 `hz`（−1）**，两块自动连成 `hw^(a+b)`；末尾的 `hz`
是新的空位，不破坏连通性。四相（状态 `ℕ`，无需 carry）：

```
① 1: head hz            → (2, ·, right)            进块
② 2: 扫 a 块 hw 右移；见 ho → 写 hw，右移，进 3   （吃掉间隔，+1）
③ 3: 扫 b 块 hw 右移；见 ho → 左移，进 4           （站到 b 块末格）
④ 4: 写 hz，停机                                    （−1，块闭合）
```
步数 `a+b+4`（`a,b ≥ 1`）。

出口：`⟨0, hw^(a+b) ++ hz :: L, hz, ho :: T⟩` —— 块 `hw^(a+b)` 紧贴原来的 a 块位置，
右邻一格是新空位 `hz`，原来 b 块后的 `ho` 原样保留。

零 sorry、零 admit。
-/

set_option autoImplicit false

namespace PvsNP
namespace RoundH

open PvsNP.HeadTM3

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

/-! ## 1. 机器 -/

/-- `addTM` 的转移函数。`0` = 停机。 -/
def addδ (q : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  match q with
  | 0 => (0, g, Dir.stay)
  | 1 => (2, g, Dir.right)
  | 2 => if g = hw then (2, hw, Dir.right) else (3, hw, Dir.right)
  | 3 => if g = hw then (3, hw, Dir.right) else (4, g, Dir.left)
  | 4 => (0, hz, Dir.stay)
  | _ => (0, g, Dir.stay)

/-- 无参数一元加法机 `hw^a ho hw^b → hw^(a+b)`。`accept = reject = 0`。 -/
def addTM : TM ℕ ΓH where
  start := 2
  accept := 0
  reject := 0
  blank := hz
  inp := inpB
  δ := addδ

theorem addTM_blank : addTM.blank = hz := rfl

theorem addTM_not_halted (q : ℕ) (hq : q ≠ 0) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ addTM.halted (⟨q, L, a, R⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, addTM, hq]

/-- 一步：非停机态按 `addδ` 走。 -/
theorem step_go (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (d : Dir) (L R : List ΓH)
    (hδ : addδ q g = (q', g', d)) :
    addTM.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = TM.move (M := addTM) q' L g' R d := by
  have h : ¬ addTM.halted (⟨q, L, g, R⟩ : Cfg ℕ ΓH) := addTM_not_halted q hq L g R
  unfold TM.step
  rw [if_neg h]
  show (let t := addTM.δ q g; TM.move (M := addTM) t.1 L t.2.1 R t.2.2)
      = TM.move (M := addTM) q' L g' R d
  rw [show addTM.δ q g = (q', g', d) from hδ]

/-! ## 2. 各相位的转移（`decide` / `simp`） -/

theorem addδ1 (g : ΓH) : addδ 1 g = (2, g, Dir.right) := rfl
theorem addδ2_hw : addδ 2 hw = (2, hw, Dir.right) := by decide
theorem addδ2_other (g : ΓH) (h : g ≠ hw) : addδ 2 g = (3, hw, Dir.right) := by
  simp [addδ, h]
theorem addδ3_hw : addδ 3 hw = (3, hw, Dir.right) := by decide
theorem addδ3_other (g : ΓH) (h : g ≠ hw) : addδ 3 g = (4, g, Dir.left) := by
  simp [addδ, h]
theorem addδ4 (g : ΓH) : addδ 4 g = (0, hz, Dir.stay) := rfl

theorem ho_ne_hw : ho ≠ hw := by decide

/-! ## 3. 单步形态：右移 / 左移 / 不动 -/

theorem step_S (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (L R : List ΓH)
    (hδ : addδ q g = (q', g', Dir.stay)) :
    addTM.step (⟨q, L, g, R⟩ : Cfg ℕ ΓH) = ⟨q', L, g', R⟩ := by
  rw [step_go q q' hq g g' Dir.stay L R hδ]; rfl

theorem step_R (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (L : List ΓH) (p : ΓH) (R' : List ΓH)
    (hδ : addδ q g = (q', g', Dir.right)) :
    addTM.step (⟨q, L, g, p :: R'⟩ : Cfg ℕ ΓH) = ⟨q', g' :: L, p, R'⟩ := by
  rw [step_go q q' hq g g' Dir.right L (p :: R') hδ]
  simp [TM.move]

theorem step_L (q q' : ℕ) (hq : q ≠ 0) (g g' : ΓH) (p : ΓH) (L : List ΓH) (R : List ΓH)
    (hδ : addδ q g = (q', g', Dir.left)) :
    addTM.step (⟨q, p :: L, g, R⟩ : Cfg ℕ ΓH) = ⟨q', L, p, g' :: R⟩ := by
  rw [step_go q q' hq g g' Dir.left (p :: L) R hδ]
  simp [TM.move]

/-! ## 4. 列表算术 -/

/-- `s^j ++ s :: L = s^(j+1) ++ L`。 -/
theorem rep_cons (j : ℕ) (s : ΓH) (L : List ΓH) :
    List.replicate j s ++ s :: L = List.replicate (j + 1) s ++ L := by
  rw [List.replicate_add (m := j) (n := 1), List.append_assoc]
  simp

/-! ## 5. 走段：状态 `2`/`3` 从头部 `hw` 起扫（`j+1` 格）落在块后的 `ho` 上 -/

/-- 状态 `2`：头部 `hw` + 后面 `j` 个 `hw`（共 `j+1` 格，`j+1` 步），落在块后 `ho` 上。 -/
theorem walkA (j : ℕ) (L post : List ΓH) :
    addTM.run (j + 1)
        (⟨2, L, hw, List.replicate j hw ++ (ho :: post)⟩ : Cfg ℕ ΓH)
      = ⟨2, List.replicate (j + 1) hw ++ L, ho, post⟩ := by
  induction j generalizing L with
  | zero =>
    show addTM.step (⟨2, L, hw, ho :: post⟩ : Cfg ℕ ΓH) = _
    exact step_R 2 2 (by decide) hw hw L ho post addδ2_hw
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) by omega, TM.run_add]
    have hone : addTM.run 1
        (⟨2, L, hw, List.replicate (k + 1) hw ++ (ho :: post)⟩ : Cfg ℕ ΓH)
        = ⟨2, hw :: L, hw, List.replicate k hw ++ (ho :: post)⟩ := by
      show addTM.step
        (⟨2, L, hw, List.replicate (k + 1) hw ++ (ho :: post)⟩ : Cfg ℕ ΓH) = _
      rw [List.replicate_succ]
      exact step_R 2 2 (by decide) hw hw L hw _ addδ2_hw
    rw [hone, ih (hw :: L), rep_cons (k + 1) hw L,
      show 1 + (k + 1) = k + 1 + 1 by omega]

/-- 状态 `3`：同 `walkA`，扫 `hw` 后落在块后 `ho` 上。 -/
theorem walkB (j : ℕ) (L post : List ΓH) :
    addTM.run (j + 1)
        (⟨3, L, hw, List.replicate j hw ++ (ho :: post)⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate (j + 1) hw ++ L, ho, post⟩ := by
  induction j generalizing L with
  | zero =>
    show addTM.step (⟨3, L, hw, ho :: post⟩ : Cfg ℕ ΓH) = _
    exact step_R 3 3 (by decide) hw hw L ho post addδ3_hw
  | succ k ih =>
    rw [show k + 1 + 1 = 1 + (k + 1) by omega, TM.run_add]
    have hone : addTM.run 1
        (⟨3, L, hw, List.replicate (k + 1) hw ++ (ho :: post)⟩ : Cfg ℕ ΓH)
        = ⟨3, hw :: L, hw, List.replicate k hw ++ (ho :: post)⟩ := by
      show addTM.step
        (⟨3, L, hw, List.replicate (k + 1) hw ++ (ho :: post)⟩ : Cfg ℕ ΓH) = _
      rw [List.replicate_succ]
      exact step_R 3 3 (by decide) hw hw L hw _ addδ3_hw
    rw [hone, ih (hw :: L), rep_cons (k + 1) hw L,
      show 1 + (k + 1) = k + 1 + 1 by omega]

/-! ## 6. 主定理：`hw^a ho hw^b → hw^(a+b)`，`a+b+3` 步 -/

/-- **一元加法**：入口 `⟨2, L, hw, hw^(a−1) ++ ho :: hw^b ++ ho :: T⟩`（`a,b ≥ 1`，读头压 a 块首格），
`a+b+3` 步后落在 `⟨0, hw^(a+b) ++ L, hz, ho :: T⟩`：块连成 `a+b` 格、右邻一格 `hz`，
b 块后的 `ho` 原样保留。 -/
theorem addTM_run (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (L T : List ΓH) :
    addTM.run (a + b + 3)
        (⟨2, L, hw,
          List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: T)))⟩
          : Cfg ℕ ΓH)
      = ⟨0, List.replicate (a + b) hw ++ L, hz, ho :: T⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  simp only [Nat.succ_sub_one]
  -- 段 1：扫 a 块（`k+1` 格）
  have s1 : addTM.run (k + 1)
      (⟨2, L, hw,
        List.replicate k hw ++ (ho :: (List.replicate (j + 1) hw ++ (ho :: T)))⟩
        : Cfg ℕ ΓH)
      = ⟨2, List.replicate (k + 1) hw ++ L, ho,
          List.replicate (j + 1) hw ++ (ho :: T)⟩ :=
    walkA k L (List.replicate (j + 1) hw ++ (ho :: T))
  -- 段 2：吃掉间隔 `ho ↦ hw`，进 b 块
  have s2 : addTM.run 1
      (⟨2, List.replicate (k + 1) hw ++ L, ho,
        List.replicate (j + 1) hw ++ (ho :: T)⟩ : Cfg ℕ ΓH)
      = ⟨3, hw :: (List.replicate (k + 1) hw ++ L), hw,
          List.replicate j hw ++ (ho :: T)⟩ := by
    show addTM.step
      (⟨2, List.replicate (k + 1) hw ++ L, ho,
        List.replicate (j + 1) hw ++ (ho :: T)⟩ : Cfg ℕ ΓH) = _
    rw [List.replicate_succ]
    exact step_R 2 3 (by decide) ho hw _ hw _ (addδ2_other ho ho_ne_hw)
  -- 段 3：扫 b 块（`j+1` 格）
  have s3 : addTM.run (j + 1)
      (⟨3, hw :: (List.replicate (k + 1) hw ++ L), hw,
        List.replicate j hw ++ (ho :: T)⟩ : Cfg ℕ ΓH)
      = ⟨3, List.replicate (j + 1) hw ++ (hw :: (List.replicate (k + 1) hw ++ L)),
          ho, T⟩ :=
    walkB j (hw :: (List.replicate (k + 1) hw ++ L)) T
  -- 段 4：左移一格到 b 块末格
  have s4 : addTM.run 1
      (⟨3, List.replicate (j + 1) hw ++ (hw :: (List.replicate (k + 1) hw ++ L)),
        ho, T⟩ : Cfg ℕ ΓH)
      = ⟨4, List.replicate j hw ++ (hw :: (List.replicate (k + 1) hw ++ L)), hw,
          ho :: T⟩ := by
    show addTM.step
      (⟨3, List.replicate (j + 1) hw ++ (hw :: (List.replicate (k + 1) hw ++ L)),
        ho, T⟩ : Cfg ℕ ΓH) = _
    rw [List.replicate_succ]
    exact step_L 3 4 (by decide) ho ho hw _ T (addδ3_other ho ho_ne_hw)
  -- 段 5：写 `hz` 停机
  have s5 : addTM.run 1
      (⟨4, List.replicate j hw ++ (hw :: (List.replicate (k + 1) hw ++ L)), hw, ho :: T⟩
        : Cfg ℕ ΓH)
      = ⟨0, List.replicate j hw ++ (hw :: (List.replicate (k + 1) hw ++ L)), hz,
          ho :: T⟩ := by
    show addTM.step
      (⟨4, List.replicate j hw ++ (hw :: (List.replicate (k + 1) hw ++ L)), hw, ho :: T⟩
        : Cfg ℕ ΓH) = _
    exact step_S 4 0 (by decide) hw hz _ _ (addδ4 hw)
  -- 指数收尾
  have hfin : List.replicate j hw ++ (hw :: (List.replicate (k + 1) hw ++ L))
      = List.replicate ((k + 1) + (j + 1)) hw ++ L := by
    rw [← List.cons_append, ← List.replicate_succ (n := k + 1) (a := hw),
      ← List.append_assoc, ← List.replicate_add (m := j) (n := k + 1 + 1),
      show j + (k + 1 + 1) = (k + 1) + (j + 1) by omega]
  -- 拼起来：`(k+1) + (1 + ((j+1) + 2))`
  have htot : (k + 1) + (j + 1) + 3 = (k + 1) + (1 + ((j + 1) + (1 + 1))) := by omega
  rw [htot, TM.run_add, s1, TM.run_add, s2, TM.run_add, s3]
  rw [show (1 + 1 : ℕ) = 1 + 1 from rfl, TM.run_add, s4, s5, hfin]

/-! ## 7. 步数的第二种说法 + 空间界 -/

/-- **空间界**：跑 `t ≤ T` 步，带长 `≤ 入口 + T`（通用 `totalLen` 界）。 -/
theorem addTM_space (T : ℕ) (e : Cfg ℕ ΓH) :
    ∀ t, t ≤ T → PvsNP.SpaceBound.totalLen (addTM.run t e)
      ≤ PvsNP.SpaceBound.totalLen e + T := by
  intro t ht
  have h := PvsNP.SpaceBound.run_totalLen_le addTM t e
  omega

/-! ## 8. `decide` 实例 -/

/-- `1+1 = 2`：入口 `[ho, hw, ho]`（a=1 ⇒ a−1=0），5 步后块变 `hw^2`。 -/
theorem addTM_demo_11 :
    addTM.run 5 (⟨2, [], hw, [ho, hw, ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [hw, hw], hz, [ho]⟩ := by decide

/-- `2+3 = 5`：8 步。 -/
theorem addTM_demo_23 :
    addTM.run 8 (⟨2, [], hw, [hw, ho, hw, hw, hw, ho]⟩ : Cfg ℕ ΓH)
      = ⟨0, [hw, hw, hw, hw, hw], hz, [ho]⟩ := by decide

/-- 参数化版实例（走主定理，不是 `decide`）：`a=2,b=3`。 -/
theorem addTM_demo_23_run :
    (addTM.run (2 + 3 + 3)
        (⟨2, [], hw,
          List.replicate (2 - 1) hw ++ (ho :: (List.replicate 3 hw ++ (ho :: [])))⟩
          : Cfg ℕ ΓH))
      = ⟨0, List.replicate (2 + 3) hw ++ [], hz, ho :: []⟩ :=
  addTM_run 2 3 (by omega) (by omega) [] []


/-! ## 9. 缺口 1：相位改名（出口 `inr(inr(inr halt))` → 入口 `inl(inl(inl 1))`，1 步）

对账更正：出口与入口**状态类型相同**（都是 `stepHTM` 的
`((ℕ⊕ℕ)⊕ℕ) ⊕ (ℕ⊕(ApplyTM.St⊕SetStateTM.St))`），所以「相位改名」真是一台
1 步机（不是类型重索引）；它把出口状态改写成入口状态，带子一字不动、
停在**接受态 = 入口状态**上（正好给 `seq` 交接用）。 -/

/-- 回合的状态类型（= `stepHTM` 的状态类型）。 -/
abbrev QT : Type := ((ℕ ⊕ ℕ) ⊕ ℕ) ⊕ (ℕ ⊕ (PvsNP.ApplyTM.St ⊕ PvsNP.SetStateTM.St))

/-- `stepHTM` 出口状态：`inr(inr(inr halt))`。 -/
def stExit : QT := Sum.inr (Sum.inr (Sum.inr PvsNP.SetStateTM.St.halt))

/-- `stepHTM` 入口状态：`inl(inl(inl 1))`（`fetch3H` 入口 / `cfgIn` 之「前」）。 -/
def stEntry : QT := Sum.inl (Sum.inl (Sum.inl 1))

theorem stExit_ne_entry : stExit ≠ stEntry := by decide

/-- 相位转移：出口状态 → 入口状态（带子不动）；其它一律不动。 -/
def phaseδ (q : QT) (g : ΓH) : QT × ΓH × Dir :=
  if q = stExit then (stEntry, g, Dir.stay) else (q, g, Dir.stay)

/-- 相位机：`start = 出口状态`、`accept = 入口状态`（跑到入口就「接受」= 可交接）。 -/
def phaseTM : TM QT ΓH where
  start := stExit
  accept := stEntry
  reject := Sum.inl (Sum.inl (Sum.inl 2))
  blank := hz
  inp := inpB
  δ := phaseδ

theorem phaseTM_not_halted_start (L : List ΓH) (g : ΓH) (R : List ΓH) :
    ¬ phaseTM.halted (⟨stExit, L, g, R⟩ : Cfg QT ΓH) := by
  simp [TM.halted, phaseTM, stExit, stEntry]

/-- **`phaseTM_run`：1 步改名**，带子逐字不动，停在接受态（= 入口状态）。 -/
theorem phaseTM_run (L : List ΓH) (g : ΓH) (R : List ΓH) :
    phaseTM.run 1 (⟨stExit, L, g, R⟩ : Cfg QT ΓH) = ⟨stEntry, L, g, R⟩ := by
  have h : ¬ phaseTM.halted (⟨stExit, L, g, R⟩ : Cfg QT ΓH) :=
    phaseTM_not_halted_start L g R
  show phaseTM.step (⟨stExit, L, g, R⟩ : Cfg QT ΓH) = _
  unfold TM.step
  rw [if_neg h]
  show TM.move (M := phaseTM) stEntry L g R Dir.stay = _
  rfl

/-- 交接就绪：相位机停在入口状态时是 halted（`seq` 的接受条件）。 -/
theorem phaseTM_halted_entry (L : List ΓH) (g : ΓH) (R : List ΓH) :
    phaseTM.halted (⟨stEntry, L, g, R⟩ : Cfg QT ΓH) := by
  exact Or.inl rfl

/-- 实例：`stepHTM` 出口的带子形状（`interpRound_run` 右端）过相位机 1 步
就变成 `cfgIn` 的入口态（状态改写、带子逐字保留）。 -/
theorem phaseTM_exit_to_entry (BL : List ΓH) (q q' W g' u : ℕ) (vsL vsR : List ℕ)
    (trace : List ΓH) (hd : ΓH) (rest : List ΓH) :
    phaseTM.run 1
        (⟨stExit,
          List.reverse (List.replicate (BL.length + q - q') hz
            ++ List.replicate (q' + 1) ho ++ [hz]), hs,
          PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
            ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR
            ++ hm :: (trace ++ hd :: rest)⟩ : Cfg QT ΓH)
      = ⟨stEntry,
          List.reverse (List.replicate (BL.length + q - q') hz
            ++ List.replicate (q' + 1) ho ++ [hz]), hs,
          PvsNP.ApplyTM.cellsOf W vsL ++ PvsNP.ApplyTM.cell W g'
            ++ PvsNP.ApplyTM.headcell W u ++ PvsNP.ApplyTM.cellsOf W vsR
            ++ hm :: (trace ++ hd :: rest)⟩ :=
  phaseTM_run _ _ _

end RoundH
end PvsNP

#print axioms PvsNP.RoundH.phaseTM_run
#print axioms PvsNP.RoundH.phaseTM_exit_to_entry

#print axioms PvsNP.RoundH.addTM_run
#print axioms PvsNP.RoundH.addTM_space
#print axioms PvsNP.RoundH.addTM_demo_11
#print axioms PvsNP.RoundH.addTM_demo_23
