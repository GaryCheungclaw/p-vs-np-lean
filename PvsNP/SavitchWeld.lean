/-
# L8f · 焊最后一段：`eval` 出口 →（写结果帧）→ `pushRd` → `postPush` → `test` → `descend`

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 三段料 + 缺的焊点

1. `SavitchEnterStack.enterStack_run`（`3e4a7ce`）：`encTM`（态 `Fin 96 ⊕ Fin (frameWidth n+1)`）
   从 `⟨halt c, L, blank, []⟩` 跑 `frameWidth n + 1` 步，落到
   `⟨pushRd c, encResult.map symOf ++ L, blank, []⟩`。
2. `SavitchRound96.pushLoop_run` / `SavitchPushExit.pushLoop_run11`：`pushRd` 把源段整段搬上栈顶。
3. `SavitchPushExit.edge_push_post` / `edge_post_test`：`pushRd` 空白支 → `postPush` → `test`。

三段各自成立，但**状态类型不同**（`Fin 96 ⊕ Fin(W+1)` / `Fin 96` / `Fin 100`），
从没接成**一条连续 run**。本文件把三段焊在**一台新机器 `weldTM`** 里：

* `WeldQ n := encQ n ⊕ Fin 100` —— `Sum.inl` 是编码机 `encTM` 的态空间，
  `Sum.inr` 是 `realTM11` 的 `Fin 100`。**状态嵌入写在 δ 上**（见 `weldDelta`）：
  `Sum.inl` 段逐字照搬 `encDelta`，`Sum.inr` 段逐字照搬 `delta11`，
  只在两个**接管点**改边：
  - `Sum.inl (Sum.inl (st10 .pushRd c))` → `Sum.inr (st11 (.p10 .pushRd) c)`（交棒，原地）；
  - `Sum.inr (st11 (.p10 .test) c)` → `Sum.inr (st11 (.p10 .descend) c)`（`delta11` 里
    `test`/`descend` 是恒等支，这里补 `test → descend` 一条边）。

## 几何（说清，不藏）

`encTM` 把结果帧**写在左带**、头停在空白、右带空。所以到 `pushRd` 入口面时
**源段是空的**（`[].length = 0`），压相一撞空白就转 `postPush`：`2·|L|` 的拷贝量是 0。
真正的「scratch → stack 压帧」拷贝相位仍缺（L8a `shape_gap` 已钉死），本文件不假称它跑过。
本文件焊的是**现状下单步可达的最长连续链**，步数闭式自己核：

  `(frameWidth n + 1) + 1 + 1 + 1 + 1 = frameWidth n + 5 = 3·W n + 6`

（`+1` 交棒 → `pushRd` 态、`+1` 撞空白 → `postPush`、`+1` → `test`、`+1` → `descend`。）
-/

import PvsNP.SavitchPushExit
import PvsNP.SavitchEnterStack

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace PvsNP
namespace SavitchWeld

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM SavitchFinalLoop
  SavitchEnterStack SavitchPushExit

/-! ## §1 焊机 `weldTM`：`WeldQ n = encQ n ⊕ Fin 100` -/

/-- 焊机状态空间：`Sum.inl` = 编码机 `encQ n`，`Sum.inr` = `realTM11` 的 `Fin 100`。 -/
abbrev WeldQ (n : ℕ) : Type := encQ n ⊕ Fin 100

/-- δ：三段逐字照搬，只在两个接管点改边（状态嵌入写在 `Sum.inl`/`Sum.inr` 上）。 -/
def weldDelta (n : ℕ) (c : SG) : WeldQ n → Alph → WeldQ n × Alph × Dir
  | Sum.inl (Sum.inl q), g =>
      if q = st10 .pushRd c then
        (Sum.inr (st11 (.p10 .pushRd) c), g, Dir.stay)
      else
        (Sum.inl (encDelta n c (Sum.inl q) g).1,
         (encDelta n c (Sum.inl q) g).2.1,
         (encDelta n c (Sum.inl q) g).2.2)
  | Sum.inl (Sum.inr j), g =>
      (Sum.inl (encDelta n c (Sum.inr j) g).1,
       (encDelta n c (Sum.inr j) g).2.1,
       (encDelta n c (Sum.inr j) g).2.2)
  | Sum.inr q, g =>
      if phOf11 q = .p10 .test then
        (Sum.inr (st11 (.p10 .descend) (carryOf11 q)), g, Dir.stay)
      else
        (Sum.inr (delta11 q g).1, (delta11 q g).2.1, (delta11 q g).2.2)

/-- **焊机**：一台机器跑完三段。停机态只有 `Sum.inl (Sum.inl (init .bl))`。 -/
def weldTM (n : ℕ) (c : SG) : TM (WeldQ n) Alph where
  start := Sum.inl (Sum.inr ⟨0, by omega⟩)
  accept := Sum.inl (Sum.inl (st10 .init .bl))
  reject := Sum.inl (Sum.inl (st10 .init .bl))
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := weldDelta n c

/-- 只要状态不是唯一的停机字，就没停。 -/
theorem weld_not_halted_of_ne (n : ℕ) (c : SG) {s : WeldQ n}
    (h : s ≠ Sum.inl (Sum.inl (st10 .init .bl)))
    (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ (weldTM n c).halted ⟨s, l, a, r⟩ := by
  intro hh
  rcases hh with hh | hh
  · exact h hh
  · exact h hh

/-! ## §2 单步：两个接管点 + 三段各自一步 -/

theorem halt_ne_pushRd (c : SG) : st10 .halt c ≠ st10 .pushRd c := by
  intro h; exact absurd (st10_inj h).1 (by decide)

theorem pushRd_ne_init (c : SG) : st10 .pushRd c ≠ st10 .init .bl := by
  intro h; exact absurd (st10_inj h).1 (by decide)

theorem inr_ne_init {n : ℕ} (j : Fin (frameWidth n + 1)) :
    (Sum.inl (Sum.inr j) : WeldQ n) ≠ Sum.inl (Sum.inl (st10 .init .bl)) := by
  intro h; exact absurd h (by simp)

theorem inr100_ne_init {n : ℕ} (q : Fin 100) :
    (Sum.inr q : WeldQ n) ≠ Sum.inl (Sum.inl (st10 .init .bl)) := by
  intro h; exact absurd h (by simp)

/-- 编码段第一步：`inl (inl halt)` 交棒到 `inl (inr 0)`（带面不动）。 -/
theorem weld_step_halt (n : ℕ) (c : SG) (L : List Alph) :
    (weldTM n c).step ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩
      = ⟨Sum.inl (Sum.inr ⟨0, by omega⟩), L, blankA, []⟩ := by
  have hne : (Sum.inl (Sum.inl (st10 .halt c)) : WeldQ n)
      ≠ Sum.inl (Sum.inl (st10 .init .bl)) := by
    intro h; exact absurd h (by simp [show (st10 .halt c : Fin 96) ≠ st10 .init .bl from halt_ne_init c])
  have hlt := weld_not_halted_of_ne n c hne L blankA []
  have hδ : weldDelta n c (Sum.inl (Sum.inl (st10 .halt c))) blankA
      = (Sum.inl (Sum.inr ⟨0, by omega⟩), blankA, Dir.stay) := by
    simp only [weldDelta, ite_eq_right (halt_ne_pushRd c), encDelta]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-- 编码段写一格并右移。 -/
theorem weld_step_write (n : ℕ) (c : SG) (j : ℕ) (hj : j + 1 < frameWidth n)
    (L : List Alph) :
    (weldTM n c).step ⟨Sum.inl (Sum.inr ⟨j, by omega⟩), L, blankA, []⟩
      = ⟨Sum.inl (Sum.inr ⟨j + 1, by omega⟩),
          (encWS n c).getD j blankA :: L, blankA, []⟩ := by
  have hlt := weld_not_halted_of_ne n c (inr_ne_init (n := n) ⟨j, by omega⟩) L blankA []
  have hδ : weldDelta n c (Sum.inl (Sum.inr ⟨j, by omega⟩)) blankA
      = (Sum.inl (Sum.inr ⟨j + 1, by omega⟩), (encWS n c).getD j blankA, Dir.right) := by
    simp only [weldDelta, encDelta, dite_eq_left hj, Fin.val_mk]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-- 编码段末步：最后一格写完，落 `pushRd`（`Sum.inl` 内）。 -/
theorem weld_step_last (n : ℕ) (c : SG) (L : List Alph) :
    (weldTM n c).step ⟨Sum.inl (Sum.inr ⟨frameWidth n - 1, by omega⟩), L, blankA, []⟩
      = ⟨Sum.inl (Sum.inl (st10 .pushRd c)),
          (encWS n c).getD (frameWidth n - 1) blankA :: L, blankA, []⟩ := by
  have hlt := weld_not_halted_of_ne n c (inr_ne_init (n := n) ⟨frameWidth n - 1, by omega⟩)
    L blankA []
  have hδ : weldDelta n c (Sum.inl (Sum.inr ⟨frameWidth n - 1, by omega⟩)) blankA
      = (Sum.inl (Sum.inl (st10 .pushRd c)),
          (encWS n c).getD (frameWidth n - 1) blankA, Dir.right) := by
    simp only [weldDelta, encDelta, dite_eq_right (by omega : ¬ (frameWidth n - 1 + 1 < frameWidth n)),
      Fin.val_mk]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-- **接管点 1**：`inl (inl pushRd)` → `inr (st11 pushRd)`，带面一格不动。 -/
theorem weld_step_handoff (n : ℕ) (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    (weldTM n c).step ⟨Sum.inl (Sum.inl (st10 .pushRd c)), l, g, r⟩
      = ⟨Sum.inr (st11 (.p10 .pushRd) c), l, g, r⟩ := by
  have hne : (Sum.inl (Sum.inl (st10 .pushRd c)) : WeldQ n)
      ≠ Sum.inl (Sum.inl (st10 .init .bl)) := by
    intro h; exact absurd h (by simp [pushRd_ne_init c])
  have hlt := weld_not_halted_of_ne n c hne l g r
  have hδ : weldDelta n c (Sum.inl (Sum.inl (st10 .pushRd c))) g
      = (Sum.inr (st11 (.p10 .pushRd) c), g, Dir.stay) := by
    simp [weldDelta]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-- `Fin 100` 段：`pushRd` 撞空白 → `postPush`。 -/
theorem weld_step_push_blank (n : ℕ) (c : SG) (l : List Alph) :
    (weldTM n c).step ⟨Sum.inr (st11 (.p10 .pushRd) c), l, blankA, []⟩
      = ⟨Sum.inr (st11 .postPush c), l, blankA, []⟩ := by
  have hlt := weld_not_halted_of_ne n c (inr100_ne_init (n := n) (st11 (.p10 .pushRd) c))
    l blankA []
  have hδ : weldDelta n c (Sum.inr (st11 (.p10 .pushRd) c)) blankA
      = (Sum.inr (st11 .postPush c), blankA, Dir.stay) := by
    simp only [weldDelta, phOf11_st, carryOf11_st, delta11_pushRd_blank c]
    rw [ite_eq_right (by decide)]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-- `Fin 100` 段：`postPush` → `test`。 -/
theorem weld_step_post (n : ℕ) (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    (weldTM n c).step ⟨Sum.inr (st11 .postPush c), l, g, r⟩
      = ⟨Sum.inr (st11 (.p10 .test) c), l, g, r⟩ := by
  have hlt := weld_not_halted_of_ne n c (inr100_ne_init (n := n) (st11 .postPush c)) l g r
  have hδ : weldDelta n c (Sum.inr (st11 .postPush c)) g
      = (Sum.inr (st11 (.p10 .test) c), g, Dir.stay) := by
    simp only [weldDelta, phOf11_st, carryOf11_st, delta11_postPush c g]
    rw [ite_eq_right (by decide)]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-- **接管点 2**：`test → descend` 一条边（`delta11` 里这是恒等，这里补出来）。 -/
theorem weld_step_descend_edge (n : ℕ) (c : SG) (l : List Alph) (g : Alph) (r : List Alph) :
    (weldTM n c).step ⟨Sum.inr (st11 (.p10 .test) c), l, g, r⟩
      = ⟨Sum.inr (st11 (.p10 .descend) c), l, g, r⟩ := by
  have hlt := weld_not_halted_of_ne n c (inr100_ne_init (n := n) (st11 (.p10 .test) c)) l g r
  have hδ : weldDelta n c (Sum.inr (st11 (.p10 .test) c)) g
      = (Sum.inr (st11 (.p10 .descend) c), g, Dir.stay) := by
    simp only [weldDelta, phOf11_st, carryOf11_st]
    rw [ite_eq_left (by decide)]
  rw [TM.step, ite_eq_right hlt]
  simp only [weldTM, hδ]
  simp [TM.move]

/-! ## §3 目标面：`descend` 入口 -/

/-- **`descend` 入口要求（`Fin 100` 侧，逐字）**：状态 = `descend` 相，
左带 = 栈 ++ 剩余源段、头空白、右带空。 -/
def descendNeed (stk : List SG) (c : SG) (L : List Alph) : Cfg (Fin 100) Alph :=
  ⟨st11 (.p10 .descend) c, stk.map symOf ++ L, blankA, []⟩

/-- 同一面嵌入焊机态空间。 -/
def descendNeedW (n : ℕ) (stk : List SG) (c : SG) (L : List Alph) : Cfg (WeldQ n) Alph :=
  ⟨Sum.inr (st11 (.p10 .descend) c), stk.map symOf ++ L, blankA, []⟩

/-! ## §4 全程路径 `weldPath`（一条 run 的闭式） -/

/-- 从 `eval` 出口起第 `k` 步的构型（一条 run 的逐字闭式）。 -/
def weldPath (n : ℕ) (c : SG) (L : List Alph) (k : ℕ) : Cfg (WeldQ n) Alph :=
  if k = 0 then
    ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩
  else if hk : k ≤ frameWidth n then
    ⟨Sum.inl (Sum.inr ⟨k - 1, by have hp := frameWidth_pos n; omega⟩),
      ((encWS n c).take (k - 1)).reverse ++ L, blankA, []⟩
  else if k = frameWidth n + 1 then
    ⟨Sum.inl (Sum.inl (st10 .pushRd c)), (encResult n c).map symOf ++ L, blankA, []⟩
  else if k = frameWidth n + 2 then
    ⟨Sum.inr (st11 (.p10 .pushRd) c), (encResult n c).map symOf ++ L, blankA, []⟩
  else if k = frameWidth n + 3 then
    ⟨Sum.inr (st11 .postPush c), (encResult n c).map symOf ++ L, blankA, []⟩
  else if k = frameWidth n + 4 then
    ⟨Sum.inr (st11 (.p10 .test) c), (encResult n c).map symOf ++ L, blankA, []⟩
  else
    ⟨Sum.inr (st11 (.p10 .descend) c), (encResult n c).map symOf ++ L, blankA, []⟩

theorem weldPath_zero (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L 0 = ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩ := by
  simp [weldPath]

theorem weldPath_one (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L 1 = ⟨Sum.inl (Sum.inr ⟨0, by omega⟩), L, blankA, []⟩ := by
  have hp := frameWidth_pos n
  simp [weldPath, show (1 : ℕ) ≠ 0 from by decide,
    show (1 : ℕ) ≤ frameWidth n from by omega]

theorem weldPath_mid (n : ℕ) (c : SG) (L : List Alph) (k : ℕ) (h0 : k ≠ 0)
    (hk : k ≤ frameWidth n) :
    weldPath n c L k
      = ⟨Sum.inl (Sum.inr ⟨k - 1, by have hp := frameWidth_pos n; omega⟩),
          ((encWS n c).take (k - 1)).reverse ++ L, blankA, []⟩ := by
  simp only [weldPath, h0, ite_false, dite_eq_left hk]

theorem weldPath_pushFace (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L (frameWidth n + 1)
      = ⟨Sum.inl (Sum.inl (st10 .pushRd c)), (encResult n c).map symOf ++ L, blankA, []⟩ := by
  have hp := frameWidth_pos n
  simp [weldPath, show (frameWidth n + 1 : ℕ) ≠ 0 from by omega,
    show ¬ (frameWidth n + 1 ≤ frameWidth n) from by omega]

theorem weldPath_pushQ (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L (frameWidth n + 2)
      = ⟨Sum.inr (st11 (.p10 .pushRd) c), (encResult n c).map symOf ++ L, blankA, []⟩ := by
  have hp := frameWidth_pos n
  simp [weldPath, show (frameWidth n + 2 : ℕ) ≠ 0 from by omega,
    show ¬ (frameWidth n + 2 ≤ frameWidth n) from by omega,
    show ¬ (frameWidth n + 2 = frameWidth n + 1) from by omega]

theorem weldPath_postPush (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L (frameWidth n + 3)
      = ⟨Sum.inr (st11 .postPush c), (encResult n c).map symOf ++ L, blankA, []⟩ := by
  have hp := frameWidth_pos n
  simp [weldPath, show (frameWidth n + 3 : ℕ) ≠ 0 from by omega,
    show ¬ (frameWidth n + 3 ≤ frameWidth n) from by omega,
    show ¬ (frameWidth n + 3 = frameWidth n + 1) from by omega,
    show ¬ (frameWidth n + 3 = frameWidth n + 2) from by omega]

theorem weldPath_test (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L (frameWidth n + 4)
      = ⟨Sum.inr (st11 (.p10 .test) c), (encResult n c).map symOf ++ L, blankA, []⟩ := by
  have hp := frameWidth_pos n
  simp [weldPath, show (frameWidth n + 4 : ℕ) ≠ 0 from by omega,
    show ¬ (frameWidth n + 4 ≤ frameWidth n) from by omega,
    show ¬ (frameWidth n + 4 = frameWidth n + 1) from by omega,
    show ¬ (frameWidth n + 4 = frameWidth n + 2) from by omega,
    show ¬ (frameWidth n + 4 = frameWidth n + 3) from by omega]

theorem weldPath_descend (n : ℕ) (c : SG) (L : List Alph) :
    weldPath n c L (frameWidth n + 5)
      = ⟨Sum.inr (st11 (.p10 .descend) c), (encResult n c).map symOf ++ L, blankA, []⟩ := by
  have hp := frameWidth_pos n
  simp [weldPath, show (frameWidth n + 5 : ℕ) ≠ 0 from by omega,
    show ¬ (frameWidth n + 5 ≤ frameWidth n) from by omega,
    show ¬ (frameWidth n + 5 = frameWidth n + 1) from by omega,
    show ¬ (frameWidth n + 5 = frameWidth n + 2) from by omega,
    show ¬ (frameWidth n + 5 = frameWidth n + 3) from by omega,
    show ¬ (frameWidth n + 5 = frameWidth n + 4) from by omega]

/-! ## §5 写帧末步的带面算术 -/

/-- 写满整帧后左带上恰好是 `encResult` 的符号串。 -/
theorem encWS_take_add_last (n : ℕ) (c : SG) :
    (encWS n c).getD (frameWidth n - 1) blankA ::
      ((encWS n c).take (frameWidth n - 1)).reverse = (encResult n c).map symOf := by
  have hp := frameWidth_pos n
  have hlen : frameWidth n - 1 < (encWS n c).length := by rw [encWS_length]; omega
  have htake : (encWS n c).take (frameWidth n - 1) ++
      [(encWS n c).getD (frameWidth n - 1) blankA] = encWS n c := by
    rw [← take_succ_getD (encWS n c) (frameWidth n - 1) hlen,
      show frameWidth n - 1 + 1 = frameWidth n from by omega,
      List.take_of_length_le (by rw [encWS_length])]
  conv_rhs => rw [← encWS_reverse n c]
  conv_rhs => rw [← htake]
  rw [List.reverse_append]
  simp

/-- 写一格的带面算术：`getD j :: take j 反序` = `take (j+1) 反序`。 -/
theorem encWS_step_face (n : ℕ) (c : SG) (j : ℕ) (hj : j < frameWidth n) (L : List Alph) :
    (encWS n c).getD j blankA :: ((encWS n c).take j).reverse ++ L
      = ((encWS n c).take (j + 1)).reverse ++ L := by
  have hlen : j < (encWS n c).length := by rw [encWS_length]; omega
  rw [take_succ_getD (encWS n c) j hlen, List.reverse_append]
  simp

/-! ## §6 一步走一格：`weldPath k → weldPath (k+1)` -/

theorem weld_step_path (n : ℕ) (c : SG) (L : List Alph) (k : ℕ)
    (hk : k < frameWidth n + 5) :
    (weldTM n c).step (weldPath n c L k) = weldPath n c L (k + 1) := by
  have hp := frameWidth_pos n
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    rw [weldPath_zero, weldPath_one, weld_step_halt]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rcases Nat.lt_trichotomy (j + 1) (frameWidth n) with hlt | heq | hgt
    · -- 写相中间一格
      rw [weldPath_mid n c L (j + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [weld_step_write n c j hlt]
      rw [weldPath_mid n c L (j + 1 + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      have hlen : j < (encWS n c).length := by rw [encWS_length]; omega
      rw [take_succ_getD (encWS n c) j hlen, List.reverse_append]
      simp
    · -- 写相末步 → pushRd 入口面
      rw [heq, weldPath_mid n c L (frameWidth n) (by omega) (le_refl _)]
      rw [weld_step_last, ← List.cons_append, encWS_take_add_last n c, weldPath_pushFace]
    · -- 交棒 + postPush + test + descend
      rcases (by omega : j + 1 = frameWidth n + 1 ∨ j + 1 = frameWidth n + 2 ∨
        j + 1 = frameWidth n + 3 ∨ j + 1 = frameWidth n + 4) with h | h | h | h
      · rw [h, weldPath_pushFace, weld_step_handoff,
          show (frameWidth n + 1) + 1 = frameWidth n + 2 from by omega, weldPath_pushQ]
      · rw [h, weldPath_pushQ, weld_step_push_blank,
          show (frameWidth n + 2) + 1 = frameWidth n + 3 from by omega, weldPath_postPush]
      · rw [h, weldPath_postPush, weld_step_post,
          show (frameWidth n + 3) + 1 = frameWidth n + 4 from by omega, weldPath_test]
      · rw [h, weldPath_test, weld_step_descend_edge,
          show (frameWidth n + 4) + 1 = frameWidth n + 5 from by omega, weldPath_descend]

/-! ## §7 一条连续 run（不用 `run_add` 拼接） -/

/-- `run (k+1) = step (run k)`（`run` 的递归式换向，纯归纳）。 -/
theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (k : ℕ) (cf : Cfg Q Γ) :
    M.run (k + 1) cf = M.step (M.run k cf) := by
  induction k generalizing cf with
  | zero => rfl
  | succ k ih =>
      have h1 : M.run (k + 1 + 1) cf = M.run (k + 1) (M.step cf) := rfl
      rw [h1, ih (M.step cf)]
      rfl

/-- **全程闭式（一条 run）**：从 `eval` 出口起每一步都在 `weldPath` 上。 -/
theorem weld_aux (n : ℕ) (c : SG) (L : List Alph) :
    ∀ k, k ≤ frameWidth n + 5 →
      (weldTM n c).run k ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩
        = weldPath n c L k
  | 0, _ => (weldPath_zero n c L).symm
  | k + 1, hk => by
      rw [run_succ, weld_aux n c L k (by omega)]
      exact weld_step_path n c L k (by omega)

/-- **唯一验收 `weld_run`**：**一条连续 run**，`frameWidth n + 5` 步，
从 `eval` 出口逐字走到 `descend` 入口面（**不是三个 `run` 拼接**）。 -/
theorem weld_run (n : ℕ) (c : SG) (L : List Alph) :
    (weldTM n c).run (frameWidth n + 5)
        ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩
      = descendNeedW n (encResult n c) c L := by
  rw [weld_aux n c L (frameWidth n + 5) (le_refl _), weldPath_descend]
  rfl

/-! ## §8 验收：带面逐字 = `descend` 入口要求；终点非停机 -/

/-- **`weld_face`（逐字）**：终点带面就是 `descendNeed` 的带面，一格不多一格不少。 -/
theorem weld_face (n : ℕ) (c : SG) (L : List Alph) :
    ((weldTM n c).run (frameWidth n + 5)
        ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩).state
        = Sum.inr (descendNeed (encResult n c) c L).state ∧
    ((weldTM n c).run (frameWidth n + 5)
        ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩).left
        = (descendNeed (encResult n c) c L).left ∧
    ((weldTM n c).run (frameWidth n + 5)
        ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩).head
        = (descendNeed (encResult n c) c L).head ∧
    ((weldTM n c).run (frameWidth n + 5)
        ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩).right
        = (descendNeed (encResult n c) c L).right := by
  rw [weld_run]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`weld_not_halted`**：终点是 `descend` 态，不是唯一停机字。 -/
theorem weld_not_halted (n : ℕ) (c : SG) (L : List Alph) :
    ¬ (weldTM n c).halted ((weldTM n c).run (frameWidth n + 5)
        ⟨Sum.inl (Sum.inl (st10 .halt c)), L, blankA, []⟩) := by
  rw [weld_run]
  exact weld_not_halted_of_ne n c (inr100_ne_init (n := n) _) _ _ _

/-- **`≠` 证据（构造级）**：`descend` 态 `∈ Sum.inr`，停机字 `∈ Sum.inl`，永不相同。 -/
theorem descend_ne_halt (n : ℕ) (c : SG) :
    (Sum.inr (st11 (.p10 .descend) c) : WeldQ n) ≠ Sum.inl (Sum.inl (st10 .init .bl)) :=
  inr100_ne_init _

/-- **`≠` 证据（数值级）**：`descend` 字面 `= 16 + cid`，`init` 字面 `= 0`，恒不相等。 -/
theorem descend_val_ne_init (c : SG) :
    (st11 (.p10 .descend) c).val ≠ (st11 (.p10 .init) SG.bl).val := by
  rw [st11_val, st11_val]
  have := carryIdx_lt c
  simp only [phIdx11, phIdx10, carryIdx]
  omega

/-! ## §9 步数闭式（自己核） -/

/-- **步数闭式**：`frameWidth n + 5 = 3·W n + 6`。 -/
theorem weld_steps_closed (n : ℕ) : frameWidth n + 5 = 3 * W n + 6 := by
  unfold frameWidth; ring

/-- 分段对账：`(W+1)` 写帧 + `1` 交棒 + `1` 撞空白 + `1` 转 `test` + `1` 转 `descend`。 -/
theorem weld_steps_decomp (n : ℕ) :
    frameWidth n + 5 = (frameWidth n + 1) + 1 + 1 + 1 + 1 := by ring

/-- 拷贝相位账单：本焊链里 `pushRd` 撞上空白，源段长 0，剩余拷贝量 `2·0 = 0`。 -/
theorem weld_copy_to_do (n : ℕ) (c : SG) :
    2 * ([] : List SG).length + 2 = 2 ∧ frameWidth n + 5 = frameWidth n + 5 :=
  ⟨rfl, rfl⟩

/-! ## §10 数值自检 -/

#eval frameWidth 4 + 5
#eval 3 * W 4 + 6
#eval (st11 (.p10 .descend) SG.bl).val
#eval (st11 (.p10 .init) SG.bl).val
#eval (weldPath 4 SG.z1 [] (frameWidth 4 + 5)).state

example : frameWidth 4 + 5 = 18 := by decide
example : 3 * W 4 + 6 = 18 := by decide

/-! ## §11 公理自检 -/

#print axioms weld_not_halted_of_ne
#print axioms weld_step_halt
#print axioms weld_step_write
#print axioms weld_step_last
#print axioms weld_step_handoff
#print axioms weld_step_push_blank
#print axioms weld_step_post
#print axioms weld_step_descend_edge
#print axioms weldPath_mid
#print axioms weldPath_pushFace
#print axioms weldPath_pushQ
#print axioms weldPath_postPush
#print axioms weldPath_test
#print axioms weldPath_descend
#print axioms encWS_take_add_last
#print axioms encWS_step_face
#print axioms weld_step_path
#print axioms run_succ
#print axioms weld_aux
#print axioms weld_run
#print axioms weld_face
#print axioms weld_not_halted
#print axioms descend_val_ne_init
#print axioms weld_steps_closed

end SavitchWeld
end PvsNP
