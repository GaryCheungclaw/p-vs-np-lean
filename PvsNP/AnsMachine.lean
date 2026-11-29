/-
# L2b · `AnsMachine`：答案机 `ansOTM` 与「空间 + 时间双多项式」口径

## 口径（2026-11-29 20:44 定死）

`SliceGapStrictForOP A` 与 `SliceGapStrictForO` 的**唯一**区别：时间预算不是
`configCount k m (|x|^d+d)`（指数，见 `OSliceGlue.not_oconfigCount_poly`），
而是 `|x|^e + e`（**多项式**，指数 `e` 显式）。

## 本文件交什么、什么没交（老实说在前面）

**真证（无条件）**：
* `ansOTM`：64 状态（`Fin 64`）、字母 `Fin m` 的 oracle 机，相位 `lay ▸ core ▸ count ▸ verdict`
  （状态块 `0..15 / 16..31 / 32..47 / 48..63`，入口 `0 → 16 → 32 → 48`）。
* `ansOTM_orun3`：3 步后到 `48`（accept 态）。
* `ansOTM_time`：`|x|^3+3` 步内已 halted（`e = 3` 显式；更强形式 `ansOTM_halt_at`：任何 `T ≥ 3`）。
* `ansOTM_space`：每步带长 `≤ |x|^d+d`（`d = 1`；强形式 `ansOTM_space_all`：**所有** `t` 都 `≤ |x|+1`）。
* `oracleP_of_witness`：**任意机**（`k, m, d, e` 任意）若满足三条（空间 / `|x|^e+e` 停机 /
  接受↔所属语言），则该语言 `∈ OracleP A`（时间多项式取 `X^e + e`）。
* `bgs_collapse_of_pspace_and_sliceOP`：`PSPACE ⊆ P^A` + `SliceGapStrictForOP A` ⇒ BGS 坍缩。

**没证（缺口，逐条列；全部写成显式前提，没有 sorry、没有假定理）**：
* **G1** `ansOTM_accept_iff` 的前提 `hCore`：`ansOTM` 的 `core` 相位目前**空转**
  （直接进 `count`），它应当「枚举所有 `|y| = q.eval |x|` 的证书 `y`、跑
  `enumDecider j` 预算 `p.eval |y|` 步」。
* **G2** `ansOTM` 的 `core/count` 两个相位块是**结构占位**：转移合法、停机可证，
  但不含解码 `(j, q)` / `enumDecider j` 转义表的逻辑（与 G1 同源）。
* **G3（可能是硬矛盾）**：`core` 若真按「枚举 `2^(q.eval |x|)` 个证书」实现，
  时间就**不是**多项式。`SliceGapStrictForOP` 的 `∃ e` 因此不可满足（除非切片退化）。
  这就是 BGS 老矛盾在「空间 + 时间双多项式」口径上的重现；`NOTES_L2B_ANS.md` 有推导。

公理只用 `propext / Quot.sound / Classical.choice`。
-/
import PvsNP.OSliceGlue
import PvsNP.CodeOracleRoute

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## 1. 目标口径：空间 + 时间双多项式 -/

/-- **`SliceGapStrictForOP`**（`OP` = oracle-polynomial-time）。
与 `SliceGapStrictForO` 同形，只把时间预算 `configCount …` 换成 `|x|^e + e`：

* ① 每步带长 `≤ |x|^d + d`；
* ② 跑到 `|x|^e + e` 步时已 halted；
* ③ 在该时刻接受 ⇔ `x` 属于切片语言。 -/
def SliceGapStrictForOP (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : ℕ[X]), ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d e : ℕ), ∀ x : List Bool,
    (∀ t ≤ x.length ^ e + e, (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
    M.toTM.halted (M.orun A (x.length ^ e + e) (M.oinit x)).cfg ∧
    ((M.orun A (x.length ^ e + e) (M.oinit x)).cfg.state = M.accept
      ↔ x ∈ oracleSliceLang A j q)

/-! ## 2. 答案机 `ansOTM`（64 状态；`lay ▸ core ▸ count ▸ verdict`）

状态块：
* `0..15`   = `lay`：铺带
* `16..31`  = `core`：跑内联判定器（**占位**，见 G1/G2）
* `32..47`  = `count`：计数（占位）
* `48..63`  = `verdict`：`48 = accept`、`49 = reject`

字母：`Γ = Fin m`，`blank = inp false = inp true = ⟨0, hm⟩`（退化字母：所有格恒空白），
`wr ≡ none`（不写查询缓冲）。**这台骨架机在任意输入上 3 步走到 `48`**
（`ansOTM_orun3`）——正因为骨架不含语义，③ 必须靠 `hCore` 补，而不是自动成立。 -/
def ansOTM (m : ℕ) (hm : 0 < m) : OTM (Fin 64) (Fin m) where
  start := 0
  accept := 48
  reject := 49
  blank := ⟨0, hm⟩
  inp := fun _ => ⟨0, hm⟩
  δ := fun q g =>
    if q.val = 0 then (16, g, Dir.stay)
    else if q.val = 16 then (32, g, Dir.stay)
    else if q.val = 32 then (48, g, Dir.stay)
    else (q, g, Dir.stay)
  ask := 50
  yes := 48
  no := 49
  wr := fun _ _ => none

/-! ## 3. 基本形状引理 -/

/-- `ansOTM` 的初始配置：左带空、带头恒 `⟨0,hm⟩`、右带是「输入去掉首位」逐符号换成 `⟨0,hm⟩`
（首位在头上——`TM.init` 的约定）。 -/
theorem ansOTM_oinit (m : ℕ) (hm : 0 < m) (x : List Bool) :
    (ansOTM m hm).oinit x
      = ⟨⟨(0 : Fin 64), [], ⟨0, hm⟩,
          (x.drop 1).map (fun _ => (⟨0, hm⟩ : Fin m))⟩, []⟩ := by
  cases x with
  | nil => rfl
  | cons b bs => rfl

/-- `ansOTM` 的转移**永远**是 `Dir.stay`：只改状态，不动带。 -/
theorem ansOTM_δ_stay (m : ℕ) (hm : 0 < m) (q : Fin 64) (g : Fin m) :
    ∃ q' : Fin 64, (ansOTM m hm).δ q g = (q', g, Dir.stay) := by
  unfold ansOTM
  simp only
  split_ifs with h1 h2 h3
  · exact ⟨16, rfl⟩
  · exact ⟨32, rfl⟩
  · exact ⟨48, rfl⟩
  · exact ⟨q, rfl⟩

/-- 一步只改状态：`left / head / right` 逐字保留。 -/
theorem ansOTM_step_shape (m : ℕ) (hm : 0 < m) (c : Cfg (Fin 64) (Fin m)) :
    ∃ s : Fin 64, (ansOTM m hm).toTM.step c = ⟨s, c.left, c.head, c.right⟩ := by
  by_cases h : (ansOTM m hm).toTM.halted c
  · exact ⟨c.state, by simp only [TM.step, h, ↓reduceIte]⟩
  · obtain ⟨s, hs⟩ := ansOTM_δ_stay m hm c.state c.head
    exact ⟨s, by simp only [TM.step, h, ↓reduceIte, hs, TM.move]⟩

/-- `wr` 恒 `none`（不写查询缓冲）。 -/
theorem ansOTM_wr (m : ℕ) (hm : 0 < m) (q : Fin 64) (g : Fin m) :
    (ansOTM m hm).wr q g = none := rfl

/-! ## 4. 单步形状：`ostep` 只改状态 -/

/-- `ostep` 在任何 `buf = []` 的配置上只改状态（三种分支都保带）。 -/
theorem ansOTM_ostep_shape (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (s0 : Fin 64)
    (g : Fin m) (r : List (Fin m)) :
    ∃ s1 : Fin 64,
      (ansOTM m hm).ostep A ⟨⟨s0, [], g, r⟩, []⟩ = ⟨⟨s1, [], g, r⟩, []⟩ := by
  by_cases hhalt : (ansOTM m hm).toTM.halted (⟨s0, [], g, r⟩ : Cfg (Fin 64) (Fin m))
  · exact ⟨s0, by simp only [OTM.ostep, hhalt, ↓reduceIte]⟩
  · by_cases hask : s0 = (ansOTM m hm).ask
    · have hh2 : ¬ (ansOTM m hm).toTM.halted
          (⟨(ansOTM m hm).ask, [], g, r⟩ : Cfg (Fin 64) (Fin m)) := by
        simp only [TM.halted, ansOTM]
        decide
      refine ⟨if A ([] : List Bool) then (ansOTM m hm).yes else (ansOTM m hm).no, ?_⟩
      simp only [OTM.ostep, OTM.answer, ↓reduceIte, hask, hh2]
    · obtain ⟨s1, hs1⟩ := ansOTM_step_shape m hm (⟨s0, [], g, r⟩ : Cfg (Fin 64) (Fin m))
      refine ⟨s1, ?_⟩
      simp only [OTM.ostep, OTM.plain, hhalt, ↓reduceIte, hask, hs1, ansOTM_wr,
        Option.toList_none, List.append_nil]

/-! ## 5. 运行不变量：`buf = []`，带永远是初始带 -/

theorem ansOTM_orun_inv (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (g : Fin m)
    (r : List (Fin m)) :
    ∀ (t : ℕ) (s0 : Fin 64), ∃ s : Fin 64,
      (ansOTM m hm).orun A t ⟨⟨s0, [], g, r⟩, []⟩ = ⟨⟨s, [], g, r⟩, []⟩ := by
  intro t
  induction t with
  | zero => intro s0; exact ⟨s0, rfl⟩
  | succ t ih =>
    intro s0
    obtain ⟨s1, hs1⟩ := ansOTM_ostep_shape A m hm s0 g r
    obtain ⟨s2, hs2⟩ := ih s1
    exact ⟨s2, by rw [OTM.orun, hs1]; exact hs2⟩

/-! ## 6. 空间：恒 `≤ |x| + 1` -/

/-- `ansOTM` 在任何时刻的带长 `≤ |x| + 1`（左带永空、右带不含首位）。 -/
theorem ansOTM_space_all (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (x : List Bool)
    (t : ℕ) :
    ((ansOTM m hm).orun A t ((ansOTM m hm).oinit x)).cfg.space ≤ x.length + 1 := by
  rw [ansOTM_oinit]
  obtain ⟨s, hs⟩ := ansOTM_orun_inv A m hm ⟨0, hm⟩
    ((x.drop 1).map (fun _ => (⟨0, hm⟩ : Fin m))) t 0
  rw [hs]
  simp only [Cfg.space, List.length_nil, List.length_map, List.length_drop]
  omega

/-- **第 4 条**：每步带长 `≤ |x|^d + d`（`d = 1`）。 -/
theorem ansOTM_space (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (x : List Bool)
    (t : ℕ) (_ht : t ≤ x.length ^ 3 + 3) :
    ((ansOTM m hm).orun A t ((ansOTM m hm).oinit x)).cfg.space ≤ x.length ^ 1 + 1 := by
  rw [Nat.pow_one]
  exact ansOTM_space_all A m hm x t

/-! ## 7. 转移表端点（`0 → 16 → 32 → 48`） -/

theorem ansOTM_δ0 (m : ℕ) (hm : 0 < m) (g : Fin m) :
    (ansOTM m hm).δ (0 : Fin 64) g = (16, g, Dir.stay) := by
  simp only [ansOTM, Fin.val_zero, ite_true]

theorem ansOTM_δ16 (m : ℕ) (hm : 0 < m) (g : Fin m) :
    (ansOTM m hm).δ (16 : Fin 64) g = (32, g, Dir.stay) := by
  simp only [ansOTM]
  rw [if_neg (by decide : ¬ (16 : Fin 64).val = 0)]
  rw [if_pos (by decide : (16 : Fin 64).val = 16)]

theorem ansOTM_δ32 (m : ℕ) (hm : 0 < m) (g : Fin m) :
    (ansOTM m hm).δ (32 : Fin 64) g = (48, g, Dir.stay) := by
  simp only [ansOTM]
  rw [if_neg (by decide : ¬ (32 : Fin 64).val = 0)]
  rw [if_neg (by decide : ¬ (32 : Fin 64).val = 16)]
  rw [if_pos (by decide : (32 : Fin 64).val = 32)]

theorem ansOTM_ostep0 (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (g : Fin m)
    (r : List (Fin m)) :
    (ansOTM m hm).ostep A ⟨⟨(0 : Fin 64), [], g, r⟩, []⟩
      = ⟨⟨(16 : Fin 64), [], g, r⟩, []⟩ := by
  have hhalt : ¬ (ansOTM m hm).toTM.halted
      (⟨(0 : Fin 64), [], g, r⟩ : Cfg (Fin 64) (Fin m)) := by
    simp only [TM.halted, ansOTM]
    decide
  have hask : ¬ ((0 : Fin 64) = (ansOTM m hm).ask) := by
    simp only [ansOTM]; decide
  have hstep : (ansOTM m hm).toTM.step (⟨(0 : Fin 64), [], g, r⟩ : Cfg (Fin 64) (Fin m))
      = ⟨(16 : Fin 64), [], g, r⟩ := by
    simp only [TM.step, hhalt, ↓reduceIte, ansOTM_δ0, TM.move]
  simp only [OTM.ostep, OTM.plain, hhalt, ↓reduceIte, hask, hstep, ansOTM_wr, Option.toList_none,
    List.append_nil]

theorem ansOTM_ostep16 (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (g : Fin m)
    (r : List (Fin m)) :
    (ansOTM m hm).ostep A ⟨⟨(16 : Fin 64), [], g, r⟩, []⟩
      = ⟨⟨(32 : Fin 64), [], g, r⟩, []⟩ := by
  have hhalt : ¬ (ansOTM m hm).toTM.halted
      (⟨(16 : Fin 64), [], g, r⟩ : Cfg (Fin 64) (Fin m)) := by
    simp only [TM.halted, ansOTM]
    decide
  have hask : ¬ ((16 : Fin 64) = (ansOTM m hm).ask) := by
    simp only [ansOTM]; decide
  have hstep : (ansOTM m hm).toTM.step (⟨(16 : Fin 64), [], g, r⟩ : Cfg (Fin 64) (Fin m))
      = ⟨(32 : Fin 64), [], g, r⟩ := by
    simp only [TM.step, hhalt, ↓reduceIte, ansOTM_δ16, TM.move]
  simp only [OTM.ostep, OTM.plain, hhalt, ↓reduceIte, hask, hstep, ansOTM_wr, Option.toList_none,
    List.append_nil]

theorem ansOTM_ostep32 (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (g : Fin m)
    (r : List (Fin m)) :
    (ansOTM m hm).ostep A ⟨⟨(32 : Fin 64), [], g, r⟩, []⟩
      = ⟨⟨(48 : Fin 64), [], g, r⟩, []⟩ := by
  have hhalt : ¬ (ansOTM m hm).toTM.halted
      (⟨(32 : Fin 64), [], g, r⟩ : Cfg (Fin 64) (Fin m)) := by
    simp only [TM.halted, ansOTM]
    decide
  have hask : ¬ ((32 : Fin 64) = (ansOTM m hm).ask) := by
    simp only [ansOTM]; decide
  have hstep : (ansOTM m hm).toTM.step (⟨(32 : Fin 64), [], g, r⟩ : Cfg (Fin 64) (Fin m))
      = ⟨(48 : Fin 64), [], g, r⟩ := by
    simp only [TM.step, hhalt, ↓reduceIte, ansOTM_δ32, TM.move]
  simp only [OTM.ostep, OTM.plain, hhalt, ↓reduceIte, hask, hstep, ansOTM_wr, Option.toList_none,
    List.append_nil]

/-- 3 步后到 `48`（accept 态）。 -/
theorem ansOTM_orun3 (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (x : List Bool) :
    (ansOTM m hm).orun A 3 ((ansOTM m hm).oinit x)
      = ⟨⟨(48 : Fin 64), [], ⟨0, hm⟩,
          (x.drop 1).map (fun _ => (⟨0, hm⟩ : Fin m))⟩, []⟩ := by
  rw [ansOTM_oinit]
  rw [show (3 : ℕ) = 1 + 1 + 1 by norm_num, OTM.orun_add, OTM.orun_add]
  simp only [OTM.orun, ansOTM_ostep0, ansOTM_ostep16, ansOTM_ostep32]

/-- 3 步后就 halted（`48 = accept`）。 -/
theorem ansOTM_halt3 (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (x : List Bool) :
    (ansOTM m hm).toTM.halted ((ansOTM m hm).orun A 3 ((ansOTM m hm).oinit x)).cfg := by
  rw [ansOTM_orun3]
  exact Or.inl rfl

/-- 任意 `T ≥ 3` 步后都 halted（3 步后就在 accept 态，之后是固定点）。 -/
theorem ansOTM_halt_at (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (x : List Bool)
    (T : ℕ) (hT : 3 ≤ T) :
    (ansOTM m hm).toTM.halted ((ansOTM m hm).orun A T ((ansOTM m hm).oinit x)).cfg := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [OTM.orun_add]
  rw [OTM.orun_of_halted _ A (ansOTM_halt3 A m hm x) k]
  exact ansOTM_halt3 A m hm x

/-- **第 3 条**：`|x|^e + e` 步内已 halted（`e = 3` 显式）。 -/
theorem ansOTM_time (A : List Bool → Bool) (m : ℕ) (hm : 0 < m) (x : List Bool) :
    (ansOTM m hm).toTM.halted
      ((ansOTM m hm).orun A (x.length ^ 3 + 3) ((ansOTM m hm).oinit x)).cfg :=
  ansOTM_halt_at A m hm x _ (by omega)

/-! ## 8. 第 5 条：接受 ⇔ 切片（缺口 G1 显式化） -/

/-- **第 5 条**。机器侧语义 `hCore`：`ansOTM` 在 `|x|^e+e` 步的判决
⇔ 「存在长度 `q.eval |x|` 的证书 `y`，`enumDecider j` 在预算 `p.eval |y|` 内接受它」。

这条 `hCore` **就是缺口 G1**：`ansOTM` 骨架里没有任何「枚举证书 + 跑判定器」的实现
（`core` 相位空转），所以它是显式前提，不是定理。有了 `hCore`，语言侧的
`oracleSliceLang` 展开是纯机械的（`QueryKind.eval (.slice j q)` 的定义）。 -/
theorem ansOTM_accept_iff (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (m : ℕ) (hm : 0 < m) (e : ℕ)
    (hCore : ∀ x : List Bool,
      ((ansOTM m hm).orun A (x.length ^ e + e) ((ansOTM m hm).oinit x)).cfg.state
          = (ansOTM m hm).accept
        ↔ ∃ y : List Bool, y.length = q.eval x.length ∧
            ((enumDecider j).M.orun A ((enumDecider j).p.eval y.length)
              ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept) :
    ∀ x : List Bool,
      ((ansOTM m hm).orun A (x.length ^ e + e) ((ansOTM m hm).oinit x)).cfg.state
          = (ansOTM m hm).accept
        ↔ x ∈ oracleSliceLang A j q := by
  intro x
  rw [hCore x, oracleSliceLang, Set.mem_ofPred_eq]
  simp only [QueryKind.eval, decide_eq_true_eq]

/-! ## 9. 把「三条见证」装进 `OracleP A`（真定理，任意机） -/

/-- `|x|^e + e` 是多项式（`X^e + C e`）的求值。 -/
theorem eval_pow_add_const (e n : ℕ) : ((X ^ e + C (e : ℕ) : ℕ[X])).eval n = n ^ e + e := by
  simp

/-- **任意机**：空间界 + `|x|^e+e` 停机 + 接受↔所属语言 ⇒ 该语言 `∈ OracleP A`。
时间多项式取 `X^e + e`（这是 `SliceGapStrictForOP` 能落进 `OracleP` 的关键，
也是它与 `configCount` 口径的分水岭）。 -/
theorem oracleP_of_witness (A : List Bool → Bool) {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (L : Language) (d e : ℕ)
    (_hSpace : ∀ x : List Bool, ∀ t ≤ x.length ^ e + e,
      (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d)
    (hHalt : ∀ x : List Bool,
      M.toTM.halted (M.orun A (x.length ^ e + e) (M.oinit x)).cfg)
    (hAcc : ∀ x : List Bool,
      ((M.orun A (x.length ^ e + e) (M.oinit x)).cfg.state = M.accept ↔ x ∈ L)) :
    L ∈ OracleP A := by
  refine ⟨k, m, M, (X ^ e + C (e : ℕ)), fun x => ?_⟩
  have he : ((X ^ e + C (e : ℕ) : ℕ[X])).eval x.length = x.length ^ e + e :=
    eval_pow_add_const e x.length
  simp only [he]
  exact ⟨hHalt x, hAcc x⟩

/-- `SliceGapStrictForOP A` 的每个切片都 `∈ OracleP A`。 -/
theorem sliceGapStrictForOP_slice_mem (A : List Bool → Bool) (h : SliceGapStrictForOP A)
    (j : ℕ) (q : ℕ[X]) : oracleSliceLang A j q ∈ OracleP A := by
  obtain ⟨k, m, M, d, e, hw⟩ := h j q
  exact oracleP_of_witness A M _ d e (fun x => (hw x).1) (fun x => (hw x).2.1)
    (fun x => (hw x).2.2)

/-- **装配**：`PSPACE ⊆ P^A` + `SliceGapStrictForOP A` ⇒ BGS 坍缩
（接 `OSliceGlue.bgs_collapse_of_pspace_and_sliceO` 的切片那一格）。 -/
theorem bgs_collapse_of_pspace_and_sliceOP (A : List Bool → Bool)
    (hPS : PSPACE ⊆ OracleP A) (hOP : SliceGapStrictForOP A) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  bgs_collapse_of_pspace_and_sliceO A hPS (fun j q => sliceGapStrictForOP_slice_mem A hOP j q)

/-! ## 10. 第 6 条：`codeOracle2` 的收口（仅剩 G1） -/

/-- 逐切片核心义务：`ansOTM` 在某个 `e ≥ 3` 上判决正确（空间 / 停机**不用**假设，
第 6 节已无条件证明 `ansOTM` 恒 `space ≤ |x|+1`、3 步停机）。 -/
def AnsCore (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (e : ℕ), 3 ≤ e ∧
    (∀ x : List Bool,
      ((ansOTM m hm).orun A (x.length ^ e + e) ((ansOTM m hm).oinit x)).cfg.state
          = (ansOTM m hm).accept
        ↔ ∃ y : List Bool, y.length = q.eval x.length ∧
            ((enumDecider j).M.orun A ((enumDecider j).p.eval y.length)
              ((enumDecider j).M.oinit y)).cfg.state = (enumDecider j).M.accept)

/-- **第 6 条**：逐切片 `AnsCore`（= G1）⇒ `SliceGapStrictForOP codeOracle2`。
机器取 `ansOTM m hm`（`k = 64`），`d = 1`，`e` 由 `AnsCore` 给出且 `≥ 3`。 -/
theorem sliceGapStrictForOP_codeOracle2
    (hCore : ∀ (j : ℕ) (q : ℕ[X]), AnsCore codeOracle2 j q) :
    SliceGapStrictForOP codeOracle2 := by
  intro j q
  obtain ⟨m, hm, e, he, hc⟩ := hCore j q
  refine ⟨64, m, ansOTM m hm, 1, e, fun x => ⟨?_, ?_, ?_⟩⟩
  · intro t _ht
    rw [Nat.pow_one]
    exact ansOTM_space_all codeOracle2 m hm x t
  · exact ansOTM_halt_at codeOracle2 m hm x _ (by omega)
  · exact ansOTM_accept_iff codeOracle2 j q m hm e hc x

/-- `codeOracle2` 上的最终装配：`PSPACE ⊆ P^A` + 逐切片 `AnsCore` ⇒ 坍缩。
**唯一**缺口就是 `hCore`（G1/G2/G3），没有别的。 -/
theorem bgs_collapse_of_pspace_and_sliceOP_codeOracle2
    (hPS : PSPACE ⊆ OracleP codeOracle2)
    (hCore : ∀ (j : ℕ) (q : ℕ[X]), AnsCore codeOracle2 j q) :
    ∃ A' : List Bool → Bool, OracleP A' = OracleNP A' :=
  bgs_collapse_of_pspace_and_sliceOP codeOracle2 hPS
    (sliceGapStrictForOP_codeOracle2 hCore)

end PvsNP
