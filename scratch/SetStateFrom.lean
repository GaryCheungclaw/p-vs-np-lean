import PvsNP.UniformState

/-!
# 洞#4 · B：`setStateFrom` 的落点桥（贴近形式 + 与定值版 `setStateTM` 的对照）

⚠️ **先说清事实**（`NOTES_H4B_SETSTATE.md` 有完整交代）：
`GAP_DECISION_1_20261129.md` §3 第 B 行要的「从带上 `hw^q'` 块取 `q'`、把状态段改写成
`ho^(q'+1) hz`」**已经在 `PvsNP/UniformState.lean`（commit `283f1f8`，同一文件 namespace
`PvsNP.UniformState.SetStateFrom`）落地并验证过**：`setStateFrom` 定义、`setStateFrom_run`
（步数 `2q' + 2q + 12`）、`setStateFrom_run_zero`、`setStateFrom_space` 全在，零 sorry；
全程不停机是 `PvsNP/PhaseNoHalt.lean` 的 `setStateFrom_noHalt`（上界 `2q'+2q+10`）。
本文件**不重证**任何东西（不复制那 596 行），只补三样下游真正缺的：

1. `setStateFrom_run_phys`：**贴近形式**（`left` 直接给「最近优先」表，不带 `List.reverse`），
   下游 `seq` 接线时不用每次自己 `simp [List.reverse_append]`；
2. `setStateFrom_tape_phys`：整条带子 `left ++ head :: right` 的闭式（喂 `TM.seq` 用）；
3. `setStateFrom_eq_setStateTM`：与定值版 `SetStateTM.setStateTM` 的**对照**——
   两台机出口**紧贴 `hs` 的状态段逐字相同**（都是 `hz :: ho^(q'+1)`），`head = hs`、
   `right = cells` 相同，停机的语义相同。⚠️ **如实说**：整条左带**不**相同——
   `setStateTM` 是「擦旧段、就地写新段」，`setStateFrom` 是「旧段保留、新段贴 `hs` 前插」，
   所以旧段之后的内容一个是纯 `hz` 填充、一个是旧段原文。因此对照只到「状态段 + 格区」
   这一层（`∃ rest` 形式），不写整带相等的假定理。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4000

namespace PvsNP
namespace SetStateFromBridge

open PvsNP.HeadTM3
open PvsNP.UniformState.SetStateFrom

/-! ## 1. 入口 / 出口的物理写法（左→右；`left` 里存的是它的 `reverse`） -/

/-- 入口物理左带：`hz^n | ho^(q+1) | hz | hw^q' | hz`（右面紧接 `hs`）。
`q'` 就是带上 `hw^q'` 块的格数——本机 δ 无参数，`q'` 只能从这里读。 -/
def entryL (n q q' : ℕ) : List ΓH :=
  List.replicate n hz ++ (List.replicate (q + 1) ho ++ ([hz] ++
    (List.replicate q' hw ++ [hz])))

/-- 出口物理左带：`hz^n | ho^(q+1) | hz^(q'+1) | ho^(q'+1) | hz`。
旧段 `ho^(q+1)` 原样保留；`hw^q'` 那一块被改写成新状态段 `ho^(q'+1)`（最近 `hs`）。 -/
def exitL (n q q' : ℕ) : List ΓH :=
  List.replicate n hz ++ (List.replicate (q + 1) ho ++ (List.replicate (q' + 1) hz ++
    (List.replicate (q' + 1) ho ++ [hz])))

/-- `left` 存的「最近优先」形：`hz :: ho^(q'+1) ++ hz^(q'+1) ++ ho^(q+1) ++ hz^n`。 -/
def exitNear (n q q' : ℕ) : List ΓH :=
  hz :: (List.replicate (q' + 1) ho ++ (List.replicate (q' + 1) hz ++
    (List.replicate (q + 1) ho ++ List.replicate n hz)))

theorem exitL_reverse (n q q' : ℕ) : (exitL n q q').reverse = exitNear n q q' := by
  simp [exitL, exitNear, List.reverse_append, List.reverse_replicate, List.append_assoc]

theorem entryL_eq (n q q' : ℕ) :
    entryL n q q'
      = List.replicate n hz ++ List.replicate (q + 1) ho ++ [hz]
        ++ List.replicate q' hw ++ [hz] := by
  simp [entryL, List.append_assoc]

/-! ## 2. 落点：贴近形式（无 `reverse`） -/

/-- **`setStateFrom_run_phys`**：入口 → 出口，`left` 直接是「最近优先」表。
步数 `2q' + 2q + 12`（其中末 1 步是停机后的 `donePad` 填充）。 -/
theorem setStateFrom_run_phys (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q') (cells : List ΓH) :
    setStateFrom.run (2 * q' + 2 * q + 12)
      ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩
    = ⟨SSt.done, exitNear n q q', hs, cells⟩ := by
  rw [entryL_eq,
    PvsNP.UniformState.SetStateFrom.setStateFrom_run n q q' hn hq' cells,
    exitL_reverse]

/-- **`setStateFrom_tape_phys`**：出口整条带子（`left ++ head :: right`）——
`hs` 后面就是进来的 `cells`，一格未动（喂 `TM.seq` 用）。 -/
theorem setStateFrom_tape_phys (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q') (cells : List ΓH) :
    (setStateFrom.run (2 * q' + 2 * q + 12)
        ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩).left
      ++ (setStateFrom.run (2 * q' + 2 * q + 12)
        ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩).head
      :: (setStateFrom.run (2 * q' + 2 * q + 12)
        ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩).right
    = exitNear n q q' ++ hs :: cells := by
  rw [setStateFrom_run_phys n q q' hn hq' cells]

/-! ## 3. 停机口径 -/

/-- **`setStateFrom_halted_iff`**：这台机只在 `done` 上停机（`accept = reject = done`）。 -/
theorem setStateFrom_halted_iff (c : Cfg SSt ΓH) :
    setStateFrom.halted c ↔ c.state = SSt.done := by
  cases c with
  | mk st l a r =>
    show (st = setStateFrom.accept ∨ st = setStateFrom.reject) ↔ st = SSt.done
    rw [show setStateFrom.accept = SSt.done from rfl,
      show setStateFrom.reject = SSt.done from rfl]
    exact ⟨fun h => h.elim id id, fun h => Or.inl h⟩

/-- 入口**没停机**（`seq` 起手条件；全程版本是 `PhaseNoHalt.setStateFrom_noHalt`）。 -/
theorem setStateFrom_notHalted_entry (n q q' : ℕ) (cells : List ΓH) :
    ¬ setStateFrom.halted ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩ := by
  rw [setStateFrom_halted_iff]
  intro h
  cases h

/-- **全程不停机（贴近形式）**：`t < 2q'+2q+10` 时没停机。
直接搬 `PhaseNoHalt.setStateFrom_noHalt`（那边已逐相位证完）的「未停机」结论，
这里只把它落到本条目的入口带上。 -/
theorem setStateFrom_notHalted (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q')
    (cells : List ΓH) :
    ∀ t, t < 2 * q' + 2 * q + 10 →
      ¬ setStateFrom.halted
        (setStateFrom.run t ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩) := by
  intro t ht
  rw [entryL_eq]
  exact PvsNP.PhaseNoHalt.setStateFrom_noHalt n q q' hn hq' cells t ht

/-! ## 4. 与定值版 `setStateTM` 的对照（只到「状态段 + 格区」这一层） -/

/-- 定值版入口：`BL = hz^(q'+1)`（`|BL| = q'+1 ≥ q'+1`，满足它的空位前提）。 -/
def tmEntry (q q' : ℕ) (cells : List ΓH) : Cfg PvsNP.SetStateTM.St ΓH :=
  ⟨PvsNP.SetStateTM.St.s0,
    List.reverse (List.replicate (q' + 1) hz ++ List.replicate (q + 1) ho ++ [hz]), hs, cells⟩

/-- **`setStateFrom_eq_setStateTM`**：（真推广 ⇒ 落点一致的那部分）

两台机在同一条带子上（同一个 `q`、同一个 `q'`）跑完：

* **紧贴 `hs` 的状态段逐字相同**：`left` 都以 `hz :: ho^(q'+1)` 开头（即物理上 `hs` 左边是
  `ho^(q'+1) hz`），下游读状态的机看到的是同一个段；
* **读头都回 `hs`**，**右侧 `cells` 一格未动**；
* **停机语义相同**（`done` / `halt` 都是 accept = reject）。

⚠️ 整条左带**不**相同：`setStateTM` 擦掉旧段、其后是纯 `hz` 填充；
`setStateFrom` 保留旧段、把新段前插。所以这里写成 `∃ rest` 形式，不假装整带相等。
（定值版步数 `2q + 2q' + 14`，值驱动版 `2q' + 2q + 12`——差 2 步因为它不擦旧段，
少一次 `seek`/回程，多一步块尾跨越。） -/
theorem setStateFrom_eq_setStateTM (n q q' : ℕ) (hn : 1 ≤ n) (hq' : 1 ≤ q')
    (cells : List ΓH) :
    ∃ restF restT : List ΓH,
      (setStateFrom.run (2 * q' + 2 * q + 12)
          ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩).left
        = (hz :: List.replicate (q' + 1) ho) ++ restF
      ∧ ((PvsNP.SetStateTM.setStateTM q').run (2 * q + 2 * q' + 14)
          (tmEntry q q' cells)).left
        = (hz :: List.replicate (q' + 1) ho) ++ restT
      ∧ (setStateFrom.run (2 * q' + 2 * q + 12)
          ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩).head = hs
      ∧ ((PvsNP.SetStateTM.setStateTM q').run (2 * q + 2 * q' + 14)
          (tmEntry q q' cells)).head = hs
      ∧ (setStateFrom.run (2 * q' + 2 * q + 12)
          ⟨SSt.s0, List.reverse (entryL n q q'), hs, cells⟩).right = cells
      ∧ ((PvsNP.SetStateTM.setStateTM q').run (2 * q + 2 * q' + 14)
          (tmEntry q q' cells)).right = cells := by
  refine ⟨List.replicate (q' + 1) hz ++ (List.replicate (q + 1) ho ++ List.replicate n hz),
    List.replicate (q + 1) hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setStateFrom_run_phys n q q' hn hq' cells]
    simp [exitNear, List.append_assoc]
  · rw [tmEntry,
      PvsNP.SetStateTM.setState_run q q' (List.replicate (q' + 1) hz)
        (fun b hb => by
          rcases List.mem_replicate.mp hb with ⟨-, rfl⟩
          rfl)
        (by simp) cells]
    simp [List.length_replicate]
  · rw [setStateFrom_run_phys n q q' hn hq' cells]
  · rw [tmEntry,
      PvsNP.SetStateTM.setState_run q q' (List.replicate (q' + 1) hz)
        (fun b hb => by
          rcases List.mem_replicate.mp hb with ⟨-, rfl⟩
          rfl)
        (by simp) cells]
  · rw [setStateFrom_run_phys n q q' hn hq' cells]
  · rw [tmEntry,
      PvsNP.SetStateTM.setState_run q q' (List.replicate (q' + 1) hz)
        (fun b hb => by
          rcases List.mem_replicate.mp hb with ⟨-, rfl⟩
          rfl)
        (by simp) cells]

end SetStateFromBridge
end PvsNP

#print axioms PvsNP.SetStateFromBridge.setStateFrom_run_phys
#print axioms PvsNP.SetStateFromBridge.setStateFrom_tape_phys
#print axioms PvsNP.SetStateFromBridge.setStateFrom_halted_iff
#print axioms PvsNP.SetStateFromBridge.setStateFrom_notHalted
#print axioms PvsNP.SetStateFromBridge.setStateFrom_eq_setStateTM
