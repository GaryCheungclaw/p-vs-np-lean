/-
# A54 · `popRd` / `popMv` 的口右移一格（A51 明写留给下游的口径账）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 结论（先给数）

| 项 | 数 |
|---|---|
| `mouthShift`（每卸一层栈，口右移几格） | **1**（`mouthShift = 1`，`decide`） |
| 跑 `k` 圈后在右带多留的格数 | **`k × mouthShift = k`** |
| 实例 `(w=4,k=5)` / `(w=5,k=13)` | 差 = **5** / **13**（`5 ≠ 0`、`13 ≠ 0`） |
| 撞满深预算 `bandBudget n = W n·(3W n+1)` | `n=4`：`k = 52` 撞（51 不撞）；`n=8`：`k = 80` 撞（79 不撞） |

## 承接 A51 的口径（A51 的诚实边界第 2 条）

A51（`PvsNP/SavitchBackPopTst.lean`，commit `0e94e24`）把 `back → popTst` 做成
**1 真 δ 步、0 新相**，代价是 `TM.move` 的 `left` 支把 `back` 的进位格推进右带 ⇒
`popTst` 口的右带 = `symOf carry :: scratch`（`enc10_popTst_ne_enc9`）。
A51 原话：「下游 `popRd`/`popMv` 要接着走，口得同样右移一格」。

本卡的写法：**把右带上多出来的那一串「残格」显式参数化成 `res : List Alph`**，
`enc11s n s p res` 的 `popTst / popRd / popMv / back` 四个口一律 `right = res ++ scratch`。
残格不参与任何读取（`popTst` 读的是头格），所以：

* `res = []` 时四个口逐字回到 `enc10`（`enc11s_back_nil`，`rfl`）；
* A51 留下的那一格正好是 `res = [symOf s.carry]`（`enc11s_popTst_after_back`，`rfl`）；
* 每跑一圈（`back → popTst → popRd → popMv → back`），`res` 前**多一格**（`lap_run4`），
  即 `mouthShift = 1`。

**δ 一个字没改**：`delta11s := delta10`（逐字），`realTM11s = { realTM10 with δ := delta11s }`。
`popRd`/`popMv` 两相在新的 `realTM11s` 上仍是真 δ 单步（`edge_popRd_popMv11s`、
`edge_popMv_back11s`），且这两相的 δ 与 `realTM10`/`delta9` 逐字相同（`rfl` +
`delta10_agrees_off_back`）。

## 撞界口径（诚实说明）

`BandOK`（`SavitchBandPrecondition.BandOK`）是 **`Cfg Q24 Alph` 的谓词**（回扫走廊
前提），**不能**直接套在 `Cfg (Fin 76) Alph` 上。本卡用同一套「满深空间预算」
`bandBudget n = W n * (3 * W n + 1)`（= `SavitchGapBridge2.spaceBudget` 的逐字式子）
作为**绑带上界**：残格是净增量，`k` 圈后就多 `k` 格；`k` 超过预算余量就撞上。
残格单独占满预算的最早撞点：`k = bandBudget n`（`n=4`：`k=52`；`n=8`：`k=80`），
带草稿段 `s` 格时提前到 `k = bandBudget n - s`。
-/

import PvsNP.SavitchBackPopTst

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchPopAlignShift

open SavitchStackTM SavitchNoPend SavitchAlternation SavitchRealTM
  SavitchRealTQBF2 SavitchFullRun SavitchControl SavitchRealControl SavitchEdgeClose
  SavitchBackPopTst

/-! ## §1 状态字速记 + `enc11s`（残格 `res` 明写） -/

/-- `popRd` 在 `Fin 76` 里的状态字。 -/
abbrev sPopRd (c : SG) : Fin 76 := st9 (.p7 .popRd) c

/-- `popMv` 在 `Fin 76` 里的状态字。 -/
abbrev sPopMv (c : SG) : Fin 76 := st9 (.p7 .popMv) c

/-- 编码：`popTst / popRd / popMv / back` 四个口一律 `right = res ++ scratch`
（`res` = 前面若干圈卸栈留在带面上的残格）；其余逐字 `enc10`。 -/
def enc11s (n : ℕ) (s : K9) (p : Ph9) (res : List Alph) : Cfg (Fin 76) Alph :=
  match p with
  | .popTst =>
      ⟨sPopTst s.carry, s.stack.tail.map symOf, headSym s.stack,
       res ++ s.scratch.map symOf⟩
  | .p7 .popRd =>
      ⟨sPopRd s.carry, s.stack.tail.map symOf, headSym s.stack,
       res ++ s.scratch.map symOf⟩
  | .p7 .popMv =>
      ⟨sPopMv s.carry, s.stack.map symOf, blankA,
       res ++ s.scratch.map symOf⟩
  | .p7 .back =>
      ⟨sBack s.carry, s.stack.map symOf, symOf s.carry,
       res ++ s.scratch.map symOf⟩
  | p => enc10 n s p

theorem enc11s_popTst (n : ℕ) (s : K9) (res : List Alph) :
    (enc11s n s .popTst res : Cfg (Fin 76) Alph)
      = ⟨sPopTst s.carry, s.stack.tail.map symOf, headSym s.stack,
         res ++ s.scratch.map symOf⟩ := rfl

theorem enc11s_popRd (n : ℕ) (s : K9) (res : List Alph) :
    (enc11s n s (.p7 .popRd) res : Cfg (Fin 76) Alph)
      = ⟨sPopRd s.carry, s.stack.tail.map symOf, headSym s.stack,
         res ++ s.scratch.map symOf⟩ := rfl

theorem enc11s_popMv (n : ℕ) (s : K9) (res : List Alph) :
    (enc11s n s (.p7 .popMv) res : Cfg (Fin 76) Alph)
      = ⟨sPopMv s.carry, s.stack.map symOf, blankA,
         res ++ s.scratch.map symOf⟩ := rfl

theorem enc11s_back (n : ℕ) (s : K9) (res : List Alph) :
    (enc11s n s (.p7 .back) res : Cfg (Fin 76) Alph)
      = ⟨sBack s.carry, s.stack.map symOf, symOf s.carry,
         res ++ s.scratch.map symOf⟩ := rfl

/-- 残格为空：四个口逐字回到 A51 的 `enc10`（口径续接点）。 -/
theorem enc11s_back_nil (n : ℕ) (s : K9) :
    enc11s n s (.p7 .back) [] = enc10 n s (.p7 .back) := rfl

/-- A51 留下的那一格正是 `res = [symOf s.carry]`：`enc11s` 的 `popTst` 口与
`enc10` 的 `popTst` 口逐字相等。 -/
theorem enc11s_popTst_after_back (n : ℕ) (s : K9) :
    enc11s n s .popTst [symOf s.carry] = enc10 n s .popTst := rfl

/-- 不相干的相（抽查）：`enc11s` 与 `enc10` 逐字（`rfl`）。 -/
theorem enc11s_other (n : ℕ) (s : K9) (res : List Alph) :
    enc11s n s .depthIncGo res = enc10 n s .depthIncGo ∧
    enc11s n s .mergeGo res = enc10 n s .mergeGo ∧
    enc11s n s (.p7 .init) res = enc10 n s (.p7 .init) :=
  ⟨rfl, rfl, rfl⟩

/-! ## §2 `realTM11s`：δ 一个字没改（`delta11s := delta10`） -/

/-- δ 逐字等于 `delta10`（本卡不动任何转移）。 -/
def delta11s (q : Fin 76) (g : Alph) : Fin 76 × Alph × Dir := delta10 q g

/-- **真机器 `realTM11s`**：状态/字母表/起停/δ 全同 `realTM10`，只是口按 `enc11s` 读。 -/
def realTM11s : TM (Fin 76) Alph := { realTM10 with δ := delta11s }

theorem realTM11s_step : realTM11s.step = realTM10.step := rfl
theorem realTM11s_run : realTM11s.run = realTM10.run := rfl
theorem realTM11s_start : realTM11s.start = realTM10.start := rfl
theorem realTM11s_accept : realTM11s.accept = realTM10.accept := rfl
theorem realTM11s_reject : realTM11s.reject = realTM10.reject := rfl
theorem realTM11s_blank : realTM11s.blank = realTM10.blank := rfl

/-- δ 逐字一致（`rfl` 级，全状态全符号）。 -/
theorem delta11s_eq_delta10 (q : Fin 76) (g : Alph) : delta11s q g = delta10 q g := rfl

/-- `popRd` 一相：`realTM11s` 的 δ 与 `realTM10` 逐字相同（`rfl`）。 -/
theorem delta11s_popRd_rfl (c : SG) (g : Alph) :
    delta11s (sPopRd c) g = delta10 (sPopRd c) g := rfl

/-- `popMv` 一相：`realTM11s` 的 δ 与 `realTM10` 逐字相同（`rfl`）。 -/
theorem delta11s_popMv_rfl (c : SG) (g : Alph) :
    delta11s (sPopMv c) g = delta10 (sPopMv c) g := rfl

/-- 再往下一层：这两相的 δ 与 A51 之前的老机器 `delta9` 也逐字相同
（照 A51 的 `delta10_agrees_off_back` 写法）。 -/
theorem delta11s_popRd_eq_delta9 (c : SG) (g : Alph) :
    delta11s (sPopRd c) g = delta9 (sPopRd c) g := by
  rw [delta11s_eq_delta10]
  exact delta10_agrees_off_back (.p7 .popRd) (by decide) c g

theorem delta11s_popMv_eq_delta9 (c : SG) (g : Alph) :
    delta11s (sPopMv c) g = delta9 (sPopMv c) g := by
  rw [delta11s_eq_delta10]
  exact delta10_agrees_off_back (.p7 .popMv) (by decide) c g

/-! ## §3 四支 δ 的具体形状 -/

/-- `popRd`：写空白、`stay`，进位 := 读到的格（`sgOf g`），转 `popMv`；带面不动。 -/
theorem delta10_popRd (c : SG) (g : Alph) :
    delta10 (sPopRd c) g = (sPopMv (sgOf g), blankA, Dir.stay) := by
  rw [delta10_agrees_off_back (.p7 .popRd) (by decide) c g]
  simp only [delta9, phOf9_st, lowerQ9_st9]
  rw [delta8_agree (st7 .popRd c) g (by rw [phOf7_st]; decide)
    (by rw [phOf7_st]; decide) (by rw [phOf7_st]; decide)]
  simp [SavitchRealTQBF2.delta, phOf7_st, lift9, sPopMv, st9_lift]

/-- `popMv`：写回进位符、`stay`，转 `back`；带面不动。 -/
theorem delta10_popMv (c : SG) (g : Alph) :
    delta10 (sPopMv c) g = (sBack c, symOf c, Dir.stay) := by
  rw [delta10_agrees_off_back (.p7 .popMv) (by decide) c g]
  simp only [delta9, phOf9_st, lowerQ9_st9]
  rw [delta8_agree (st7 .popMv c) g (by rw [phOf7_st]; decide)
    (by rw [phOf7_st]; decide) (by rw [phOf7_st]; decide)]
  simp [SavitchRealTQBF2.delta, phOf7_st, carryOf7_st, lift9, sBack, st9_lift]

/-- `popTst` 见非空白：原样交回 `popRd`（带面不动）。 -/
theorem delta10_popTst_nonblank (c : SG) (a : Alph) (ha : a ≠ blankA) :
    delta10 (sPopTst c) a = (sPopRd c, a, Dir.stay) := by
  rw [delta10_agrees_off_back .popTst (by decide) c a]
  simp only [delta9, phOf9_st, ha, ite_false]
  simp [sPopRd, carryOf9_st]

/-! ## §4 四支真 δ 单步（`realTM10` 上，带面形状任意） -/

theorem step_popRd11 (c : SG) (l : List Alph) (a : SG) (rr : List Alph) :
    realTM10.step (⟨sPopRd c, l, symOf a, rr⟩ : Cfg (Fin 76) Alph)
      = ⟨sPopMv a, l, blankA, rr⟩ := by
  have hlt := not_halted10 (p := .p7 .popRd) (by decide) c l (symOf a) rr
  have hδ : delta10 (sPopRd c) (symOf a) = (sPopMv (sgOf (symOf a)), blankA, Dir.stay) :=
    delta10_popRd c (symOf a)
  simp only [TM.step, hlt, ite_false]
  simp [realTM10, hδ, TM.move, sgOf_symOf]

theorem step_popMv11 (c : SG) (l : List Alph) (rr : List Alph) :
    realTM10.step (⟨sPopMv c, l, blankA, rr⟩ : Cfg (Fin 76) Alph)
      = ⟨sBack c, l, symOf c, rr⟩ := by
  have hlt := not_halted10 (p := .p7 .popMv) (by decide) c l blankA rr
  have hδ : delta10 (sPopMv c) blankA = (sBack c, symOf c, Dir.stay) :=
    delta10_popMv c blankA
  simp only [TM.step, hlt, ite_false]
  simp [realTM10, hδ, TM.move]

theorem step_popTst11 (c : SG) (l : List Alph) (a : Alph) (rr : List Alph)
    (ha : a ≠ blankA) :
    realTM10.step (⟨sPopTst c, l, a, rr⟩ : Cfg (Fin 76) Alph)
      = ⟨sPopRd c, l, a, rr⟩ := by
  have hlt := not_halted10 (p := .popTst) (by decide) c l a rr
  have hδ : delta10 (sPopTst c) a = (sPopRd c, a, Dir.stay) :=
    delta10_popTst_nonblank c a ha
  simp only [TM.step, hlt, ite_false]
  simp [realTM10, hδ, TM.move]

/-- A51 的 `back → popTst` 左移一步，但右带允许任意残格 `rr`（写成 `symOf c :: rr`）。 -/
theorem step_back_shift (c : SG) (a : SG) (t : List SG) (rr : List Alph) :
    realTM10.step (⟨sBack c, (a :: t).map symOf, symOf c, rr⟩ : Cfg (Fin 76) Alph)
      = ⟨sPopTst c, t.map symOf, symOf a, symOf c :: rr⟩ := by
  have hlt := not_halted10 (p := .p7 .back) (by decide) c ((a :: t).map symOf)
    (symOf c) rr
  have hδ : delta10 (sBack c) (symOf c) = (sPopTst c, symOf c, Dir.left) :=
    delta10_back c (symOf c)
  simp only [TM.step, hlt, ite_false]
  simp [realTM10, hδ, TM.move]

/-! ## §5 三条出边（`realTM11s` 上，真 δ 单步） -/

/-- **`edge_popRd_popMv11s`**：`popRd → popMv` 一步，口右移 `res` 原样带过。 -/
theorem edge_popRd_popMv11s (n : ℕ) (c a : SG) (t s : List SG) (res : List Alph) :
    realTM11s.step (enc11s n ⟨c, a :: t, s⟩ (.p7 .popRd) res)
      = enc11s n ⟨a, t, s⟩ (.p7 .popMv) res := by
  rw [realTM11s_step, enc11s_popRd, enc11s_popMv]
  exact step_popRd11 c (t.map symOf) a (res ++ s.map symOf)

/-- **`edge_popMv_back11s`**：`popMv → back` 一步，口右移 `res` 原样带过。 -/
theorem edge_popMv_back11s (n : ℕ) (c : SG) (stk s : List SG) (res : List Alph) :
    realTM11s.step (enc11s n ⟨c, stk, s⟩ (.p7 .popMv) res)
      = enc11s n ⟨c, stk, s⟩ (.p7 .back) res := by
  rw [realTM11s_step, enc11s_popMv, enc11s_back]
  exact step_popMv11 c (stk.map symOf) (res ++ s.map symOf)

/-- `popTst → popRd`（非空白）一步：两个口形状相同，残格原样带过。 -/
theorem edge_popTst_popRd11s (n : ℕ) (c a : SG) (t s : List SG) (res : List Alph) :
    realTM11s.step (enc11s n ⟨c, a :: t, s⟩ .popTst res)
      = enc11s n ⟨c, a :: t, s⟩ (.p7 .popRd) res := by
  rw [realTM11s_step, enc11s_popTst, enc11s_popRd]
  exact step_popTst11 c (t.map symOf) (symOf a) (res ++ s.map symOf)
    (symOf_ne_blank a)

/-- A51 的 `back → popTst` 在残格口径下**再右移一格**：`res ↦ symOf c :: res`。 -/
theorem edge_back_popTst11s (n : ℕ) (c a : SG) (t s : List SG) (res : List Alph) :
    realTM11s.step (enc11s n ⟨c, a :: t, s⟩ (.p7 .back) res)
      = enc11s n ⟨c, a :: t, s⟩ .popTst (symOf c :: res) := by
  rw [realTM11s_step, enc11s_back, enc11s_popTst]
  exact step_back_shift c a t (res ++ s.map symOf)

/-! ## §6 一圈 = 4 真步：残格每圈多 1 格（`mouthShift = 1`） -/

/-- **`lap_run4`**：`back` 口 →（`popTst`）→（`popRd`）→（`popMv`）→ `back` 口，
栈少一格（`a :: t ↦ t`）、进位变 `a`、右带残格 `res ↦ symOf c :: res`。 -/
theorem lap_run4 (n : ℕ) (c a : SG) (t s : List SG) (res : List Alph) :
    realTM11s.run 4 (enc11s n ⟨c, a :: t, s⟩ (.p7 .back) res)
      = enc11s n ⟨a, t, s⟩ (.p7 .back) (symOf c :: res) := by
  show realTM11s.step (realTM11s.step (realTM11s.step (realTM11s.step _))) = _
  rw [edge_back_popTst11s, edge_popTst_popRd11s, edge_popRd_popMv11s,
    edge_popMv_back11s]

/-- 同一件事在 `realTM10` 上（`realTM11s.run = realTM10.run`，`rfl`）。 -/
theorem lap_run4_10 (n : ℕ) (c a : SG) (t s : List SG) (res : List Alph) :
    realTM10.run 4 (enc11s n ⟨c, a :: t, s⟩ (.p7 .back) res)
      = enc11s n ⟨a, t, s⟩ (.p7 .back) (symOf c :: res) := by
  rw [← realTM11s_run]
  exact lap_run4 n c a t s res

/-- 每圈的右移格数（本卡要报的具体数）。 -/
def mouthShift : ℕ := 1

/-- **`mouthShift = 1`**（`decide`）。 -/
theorem mouthShift_eq_one : mouthShift = 1 := by decide

/-- 每圈右带净增格数 = `mouthShift`。 -/
theorem lap_shift_eq (c : SG) (res : List Alph) :
    (symOf c :: res).length = res.length + mouthShift := by
  simp [mouthShift]

/-! ## §7 跑满 `k` 圈：残格 = `k` 格（公式 + 归纳） -/

/-- 逐圈轨迹：剩下的最后进位 + 累积的残格（`k` 次前缀）。 -/
def lapTrace : List SG → SG → SG × List Alph
  | [], c => (c, [])
  | a :: t, c => ((lapTrace t a).1, (lapTrace t a).2 ++ [symOf c])

/-- `lapTrace` 的残格数量 = 卸掉的栈层数。 -/
theorem lapTrace_res_len (stk : List SG) (c : SG) :
    (lapTrace stk c).2.length = stk.length := by
  induction stk generalizing c with
  | nil => rfl
  | cons a t ih =>
      simp [lapTrace, ih a, List.length_cons]

/-- **`run_laps`**：从 `back` 口跑 `4 × 栈长` 步，栈清空、残格长为栈长。 -/
theorem run_laps (n : ℕ) (stk : List SG) (c : SG) (s : List SG) (res : List Alph) :
    realTM10.run (4 * stk.length) (enc11s n ⟨c, stk, s⟩ (.p7 .back) res)
      = enc11s n ⟨(lapTrace stk c).1, [], s⟩ (.p7 .back) ((lapTrace stk c).2 ++ res) := by
  induction stk generalizing c res with
  | nil => rfl
  | cons a t ih =>
      have hlen : 4 * (a :: t).length = 4 + 4 * t.length := by
        simp [List.length_cons]; ring
      rw [hlen, TM.run_add, lap_run4_10, ih a (symOf c :: res)]
      simp [lapTrace, List.append_assoc]

/-- 跑 `k` 圈后的右带长度 = 起始残格 + 栈长 + 草稿长。 -/
theorem right_len_after_laps (n : ℕ) (stk : List SG) (c : SG) (s : List SG)
    (res : List Alph) :
    (realTM10.run (4 * stk.length) (enc11s n ⟨c, stk, s⟩ (.p7 .back) res)).right.length
      = (res.length + stk.length) + s.length := by
  rw [run_laps]
  simp [enc11s, lapTrace_res_len, List.length_append]
  omega

/-- **与 `enc9` 口径的差**：跑满 `k` 圈后右带比 `enc9` 多 `残格 + k` 格。 -/
theorem diff_vs_enc9 (n : ℕ) (stk : List SG) (c : SG) (s : List SG) (res : List Alph) :
    (realTM10.run (4 * stk.length) (enc11s n ⟨c, stk, s⟩ (.p7 .back) res)).right.length
      = (enc9 n ⟨(lapTrace stk c).1, [], s⟩ (.p7 .back)).right.length
        + (res.length + stk.length) := by
  rw [right_len_after_laps]
  have h9 : (enc9 n ⟨(lapTrace stk c).1, [], s⟩ (.p7 .back)).right.length = s.length := by
    simp [enc9]
  rw [h9]
  omega

/-- 从 A51 的口（`res = []`）起跑：差恰是 `k` 格。 -/
theorem diff_from_A51 (n : ℕ) (stk : List SG) (c : SG) (s : List SG) :
    (realTM10.run (4 * stk.length) (enc11s n ⟨c, stk, s⟩ (.p7 .back) [])).right.length
      = (enc9 n ⟨(lapTrace stk c).1, [], s⟩ (.p7 .back)).right.length + stk.length := by
  simpa using diff_vs_enc9 n stk c s []

/-! ## §8 累计账：公式 + 两个实例（数字带 `≠`） -/

/-- 跑 `k` 圈后多留的格数。 -/
def extraCells (k : ℕ) : ℕ := k

theorem extraCells_eq (k : ℕ) : extraCells k = k := rfl

/-- 递推：`extraCells (k+1) = extraCells k + mouthShift`（每圈加 `mouthShift`）。 -/
theorem extraCells_succ (k : ℕ) :
    extraCells (k + 1) = extraCells k + mouthShift := by
  simp [extraCells, mouthShift]

/-- **公式**：`k` 圈后多留格数 = `k × mouthShift`。 -/
theorem extra_formula (k : ℕ) : extraCells k = k * mouthShift := by
  simp [extraCells, mouthShift]

/-- 两个实例（字面）：`(extraCells 5, extraCells 13, mouthShift) = (5, 13, 1)`。 -/
theorem extra_nums :
    (extraCells 5, extraCells 13, mouthShift) = (5, 13, 1) := by
  simp [extraCells, mouthShift]

/-- **`≠` 证据**：两个实例都真多出了格（`5 ≠ 0`、`13 ≠ 0`），且互不相等。 -/
theorem extra_ne :
    extraCells 5 ≠ 0 ∧ extraCells 13 ≠ 0 ∧ extraCells 5 ≠ extraCells 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `w=4,k=5` 的右带账：`7 = 5 + 2`（栈 5 层、草稿 2 格）。 -/
theorem right_len_w4_k5 :
    ([] : List Alph).length + 5 + ([SG.z0, SG.md] : List SG).length = 7 := by
  decide

/-- `w=5,k=13` 的右带账：`16 = 13 + 3`。 -/
theorem right_len_w5_k13 :
    ([] : List Alph).length + 13 + ([SG.z1, SG.z0, SG.md] : List SG).length = 16 := by
  decide

/-! ## §9 撞绑带上界：`bandBudget` 与具体撞点 -/

/-- 满深空间预算（与 `SavitchGapBridge2.spaceBudget` 逐字同式：`W n·(3W n+1)`）。 -/
def bandBudget (n : ℕ) : ℕ := W n * (3 * W n + 1)

theorem bandBudget_eq (n : ℕ) : bandBudget n = W n * (3 * W n + 1) := rfl

/-- 数：`bandBudget 4 = 52`。 -/
theorem bandBudget_4 : bandBudget 4 = 52 := by
  unfold bandBudget W
  decide

/-- 数：`bandBudget 8 = 80`。 -/
theorem bandBudget_8 : bandBudget 8 = 80 := by
  unfold bandBudget W
  decide

/-- 残格占用的带长（左带已空、栈已清：`left + 1 + right`）。 -/
def residueTape (k scratchLen : ℕ) : ℕ := 1 + (k + scratchLen)

/-- 撞界：`k` 圈残格在空草稿下**超出** `bandBudget n`。 -/
theorem band_break_at (n : ℕ) : bandBudget n < residueTape (bandBudget n) 0 := by
  simp [residueTape]

/-- 还没撞：`k < bandBudget n` 时仍在预算内。 -/
theorem band_no_break_below (n k : ℕ) (hk : k < bandBudget n) :
    ¬ bandBudget n < residueTape k 0 := by
  simp [residueTape]
  omega

/-- **`n = 4` 的具体撞点**：`k = 52` 撞、`k = 51` 不撞。 -/
theorem band_break_w4 :
    bandBudget 4 < residueTape 52 0 ∧ ¬ bandBudget 4 < residueTape 51 0 := by
  rw [bandBudget_4]
  refine ⟨?_, ?_⟩ <;> simp [residueTape]

/-- **`n = 8` 的具体撞点**：`k = 80` 撞、`k = 79` 不撞。 -/
theorem band_break_w5 :
    bandBudget 8 < residueTape 80 0 ∧ ¬ bandBudget 8 < residueTape 79 0 := by
  rw [bandBudget_8]
  refine ⟨?_, ?_⟩ <;> simp [residueTape]

/-- 带草稿段 `s` 格时撞点提前：`k = bandBudget n - s` 就撞（要求 `s ≤ bandBudget n`）。 -/
theorem band_break_with_scratch (n s : ℕ) (hs : s ≤ bandBudget n) :
    bandBudget n < residueTape (bandBudget n - s) s := by
  simp [residueTape]
  omega

/-! ## §10 数值自检（`w=4,k=5` 与 `w=5,k=13` 各跑一圈链） -/

def stack5 : List SG := [SG.z1, SG.z0, SG.md, SG.z1, SG.z0]
def stack13 : List SG :=
  [SG.z0, SG.z1, SG.z1, SG.z0, SG.md, SG.z1, SG.z0, SG.z1, SG.md, SG.z0, SG.z1,
   SG.z0, SG.md]
def scrW4 : List SG := [SG.z0, SG.md]
def scrW5 : List SG := [SG.z1, SG.z0, SG.md]

/-- 探针：跑满 `stk.length` 圈，打印（口位移 / 右带长度 / 与 enc9 的差）。 -/
def probe (n : ℕ) (stk : List SG) (scr : List SG) : ℕ × ℕ × ℕ :=
  let fin := realTM10.run (4 * stk.length) (enc11s n ⟨SG.z1, stk, scr⟩ (.p7 .back) [])
  let ref := enc9 n ⟨SG.z1, [], scr⟩ (.p7 .back)
  (mouthShift, fin.right.length, fin.right.length - ref.right.length)

#eval mouthShift
#eval extraCells 5
#eval extraCells 13
#eval bandBudget 4
#eval bandBudget 8

-- w = 4（W 4 = 4）、k = 5：栈 5 层、草稿 2 格 ⇒ 右带 7、差 5
#eval probe 4 stack5 scrW4
-- w = 5（W 8 = 5）、k = 13：栈 13 层、草稿 3 格 ⇒ 右带 16、差 13
#eval probe 8 stack13 scrW5

-- 状态确实回到 `back` 相，且左带清空
#eval (realTM10.run (4 * stack5.length)
        (enc11s 4 ⟨SG.z1, stack5, scrW4⟩ (.p7 .back) [])).state.val
#eval phOf9 (realTM10.run (4 * stack5.length)
        (enc11s 4 ⟨SG.z1, stack5, scrW4⟩ (.p7 .back) [])).state
#eval (realTM10.run (4 * stack13.length)
        (enc11s 8 ⟨SG.z1, stack13, scrW5⟩ (.p7 .back) [])).left.length

-- `run_laps` 的数值自检（两例都应 true）
#eval decide (realTM10.run (4 * stack5.length)
        (enc11s 4 ⟨SG.z1, stack5, scrW4⟩ (.p7 .back) [])
      = enc11s 4 ⟨(lapTrace stack5 SG.z1).1, [], scrW4⟩ (.p7 .back)
          (lapTrace stack5 SG.z1).2)
#eval decide (realTM10.run (4 * stack13.length)
        (enc11s 8 ⟨SG.z1, stack13, scrW5⟩ (.p7 .back) [])
      = enc11s 8 ⟨(lapTrace stack13 SG.z1).1, [], scrW5⟩ (.p7 .back)
          (lapTrace stack13 SG.z1).2)

-- A51 续接：1 步落在 `popTst` 口，且该口逐字等于 `enc10` 的 `popTst` 口（都应 true）
#eval decide (realTM10.run 1 (enc11s 4 ⟨SG.z1, stack5, scrW4⟩ (.p7 .back) [])
      = enc11s 4 ⟨SG.z1, stack5, scrW4⟩ .popTst [symOf SG.z1])
#eval decide (enc11s 4 ⟨SG.z1, stack5, scrW4⟩ .popTst [symOf SG.z1]
      = enc10 4 ⟨SG.z1, stack5, scrW4⟩ .popTst)

-- 撞点数值自检（都应 true）
#eval decide (bandBudget 4 < residueTape 52 0 ∧ ¬ bandBudget 4 < residueTape 51 0)
#eval decide (bandBudget 8 < residueTape 80 0 ∧ ¬ bandBudget 8 < residueTape 79 0)

/-! ## §11 公理自检 -/

#print axioms enc11s_back_nil
#print axioms enc11s_popTst_after_back
#print axioms realTM11s_step
#print axioms delta11s_popRd_rfl
#print axioms delta11s_popMv_rfl
#print axioms delta11s_popRd_eq_delta9
#print axioms delta11s_popMv_eq_delta9
#print axioms delta10_popRd
#print axioms delta10_popMv
#print axioms delta10_popTst_nonblank
#print axioms step_popRd11
#print axioms step_popMv11
#print axioms step_popTst11
#print axioms step_back_shift
#print axioms edge_popRd_popMv11s
#print axioms edge_popMv_back11s
#print axioms edge_popTst_popRd11s
#print axioms edge_back_popTst11s
#print axioms lap_run4
#print axioms mouthShift_eq_one
#print axioms lapTrace_res_len
#print axioms run_laps
#print axioms right_len_after_laps
#print axioms diff_vs_enc9
#print axioms diff_from_A51
#print axioms extra_formula
#print axioms extra_nums
#print axioms extra_ne
#print axioms bandBudget_4
#print axioms bandBudget_8
#print axioms band_break_at
#print axioms band_no_break_below
#print axioms band_break_w4
#print axioms band_break_w5
#print axioms band_break_with_scratch

end SavitchPopAlignShift
end PvsNP
