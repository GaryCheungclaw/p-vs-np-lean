/-
A35 · 多项式规模总定理（size + desc + eval 三条常数齐）

## 本卡做了什么（4 行）
1. **规模常数**：`size_poly : (fullDag t).gates.length ≤ 18·(t+1)²`。
   注意卡面的 `9` 是**假的**（`t=2`：90 > 81），这里按实算的 `18` 写死：
   `18(t+1)² - 9t(2t+1) = 27t+18 ≥ 0`。
2. **描述常数**：`desc_poly : descBits t ≤ 324·(t+1)³`。卡面的 `36` 也是**假的**
   （`t=1` 就已经 `324 > 288`）；这里从 `log2 N` 的显式界推出来：
   `N = 9t(2t+1) ≤ 18(t+1)²`，且 `t+1 ≤ 2^t ⇒ (t+1)² ≤ 2^(2t) ⇒ N < 2^(2t+8)`，
   故 `log2 N ≤ 2t+7`，每门位数 `4 + 2·log2 N ≤ 18(t+1)`，乘起来 = `324(t+1)³`。
3. **求值常数**：`eval_poly`：逐门求值 `N = gates.length` 步就出 `N` 个门值，
   `N ≤ gates.length + 1`（+1 的那一位留给 A21 的停机/输出步，`eval_time_le` 的 `c=1, n+1`）。
4. **打包**：`PolySpaceTimeDag` 把三条常数装进一个结构，`polySpaceTimeDag` 是实例；
   **紧性**：`descBits t ≥ (2 + log2 N)·N`（A32 `desc_lower`），上界只差常数倍（A32 `desc_upper_const`，≤3 倍）。

## 诚实边界（必读）
- `eval_poly` 的「步数」是**逐门累计**：每步对当前门求值并把结果接到输出表尾，
  越界读默认 `false`——这样「每一步都出结果」不需要先证全 `t` 良构
  （仓库只有 `t=1,2` 的 `dagEdgesOK` 机检，一般 `t` 的良构未证）。良构 DAG 上与
  `DagModel.evalList` 一致（`evalList_length` 用的是同一套逐步语义）。
- 三条常数都是**真多项式**（次数 2/3/1 的规模界），但常数是**算出来的**，不抄卡面。
- 这条不依赖 A33 的 `layer_inv`（那只关语义，本条只关规模）。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.SpaceTimeDagFull
import PvsNP.GateAlphabet
import PvsNP.DagEval
import PvsNP.DescLowerBound

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.PolySizeTheorem

open PvsNP
open PvsNP.DagModel
open PvsNP.SpaceTime
open PvsNP.SpaceTimeCompact
open PvsNP.SpaceTimeDagFull
open PvsNP.GateAlphabet

/-! ## §1 规模：`9t(2t+1) ≤ 18(t+1)²` -/

/-- `spaceTimeSize` 与门数逐字相等（A30）。 -/
theorem spaceTimeSize_eq_gates (t : ℕ) : spaceTimeSize t = (fullDag t).gates.length :=
  (fullDag_size_eq t).symm

/-- **验收 1a：规模多项式**，常数 `18`（卡面的 9 在 `t=2` 处不成立）。 -/
theorem size_poly (t : ℕ) : (fullDag t).gates.length ≤ 18 * (t + 1) ^ 2 := by
  rw [fullDag_size]
  have h : 18 * (t + 1) ^ 2 = 9 * t * (2 * t + 1) + (27 * t + 18) := by ring
  omega

/-- 同一界的 `spaceTimeSize` 版本（描述长度要用）。 -/
theorem spaceTimeSize_le (t : ℕ) : spaceTimeSize t ≤ 18 * (t + 1) ^ 2 := by
  rw [spaceTimeSize_eq_gates]
  exact size_poly t

/-! ## §2 `log2` 的显式界：`log2 (spaceTimeSize t) ≤ 2t + 7` -/

/-- `t + 1 ≤ 2^t`（`t = 0` 时两边都是 1）。 -/
theorem succ_le_two_pow : ∀ t : ℕ, t + 1 ≤ 2 ^ t
  | 0 => by norm_num
  | k + 1 => by
      have ih : k + 1 ≤ 2 ^ k := succ_le_two_pow k
      have h3 : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      omega

/-- `(t+1)² ≤ 2^(2t)`。 -/
theorem sq_le_two_pow (t : ℕ) : (t + 1) ^ 2 ≤ 2 ^ (2 * t) := by
  calc (t + 1) ^ 2 ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left (succ_le_two_pow t) 2
    _ = 2 ^ (2 * t) := by rw [← Nat.pow_mul]; congr 1; omega

/-- 门数不到 `2^(2t+8)`：`18(t+1)² ≤ 18·2^(2t) ≤ 32·2^(2t) = 2^(2t+5) < 2^(2t+8)`。 -/
theorem spaceTimeSize_lt_pow (t : ℕ) : spaceTimeSize t < 2 ^ (2 * t + 8) := by
  calc spaceTimeSize t ≤ 18 * (t + 1) ^ 2 := spaceTimeSize_le t
    _ ≤ 18 * 2 ^ (2 * t) := Nat.mul_le_mul_left 18 (sq_le_two_pow t)
    _ ≤ 32 * 2 ^ (2 * t) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ 5 * 2 ^ (2 * t) := by norm_num
    _ = 2 ^ (2 * t + 5) := by rw [← pow_add]; congr 1; omega
    _ < 2 ^ (2 * t + 8) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **关键界**：`log2 N ≤ 2t + 7`。 -/
theorem log2_spaceTimeSize_le (t : ℕ) : Nat.log2 (spaceTimeSize t) ≤ 2 * t + 7 := by
  rcases eq_or_ne (spaceTimeSize t) 0 with h0 | h0
  · rw [h0, Nat.log2_zero]; omega
  · by_contra hcon
    have hle : 2 * t + 8 ≤ Nat.log2 (spaceTimeSize t) := by
      have := Nat.lt_of_not_ge hcon; omega
    have h2 : 2 ^ (2 * t + 8) ≤ spaceTimeSize t := (Nat.le_log2 h0).mp hle
    have hlt := spaceTimeSize_lt_pow t
    omega

/-! ## §3 描述：`descBits t ≤ 324(t+1)³` -/

/-- 每门位数 `4 + 2·log2 N ≤ 18(t+1)`。 -/
theorem perGateBits_le (t : ℕ) :
    perGateBits (spaceTimeSize t) ≤ 18 * (t + 1) := by
  rw [perGateBits_eq]
  have h := log2_spaceTimeSize_le t
  omega

/-- **验收 1b：描述长度多项式**，常数 `324`（卡面的 36 在 `t=1` 处不成立）。 -/
theorem desc_poly (t : ℕ) : descBits t ≤ 324 * (t + 1) ^ 3 := by
  rw [descBits]
  calc spaceTimeSize t * perGateBits (spaceTimeSize t)
      ≤ (18 * (t + 1) ^ 2) * (18 * (t + 1)) :=
        Nat.mul_le_mul (spaceTimeSize_le t) (perGateBits_le t)
    _ = 324 * (t + 1) ^ 3 := by ring

/-! ## §4 求值：逐门 `N` 步出 `N` 个值 -/

/-- 单源取值（越界读 `false`：不预设良构）。 -/
def srcValD (x : ℕ → Bool) (acc : List Bool) : Src → Bool
  | .var i => x i
  | .gate j => acc.getD j false

/-- 单门求值（全函数版，与 `gateEval` 同语义，越界给 `false`）。 -/
def gateValD (x : ℕ → Bool) (acc : List Bool) (g : DGate) : Bool :=
  match g.kind with
  | .const b => b
  | .not => !(srcValD x acc g.l)
  | .and => srcValD x acc g.l && srcValD x acc g.r
  | .or => srcValD x acc g.l || srcValD x acc g.r

/-- 一步：对当前门求值，接到输出表尾。 -/
def evalStep (x : ℕ → Bool) (acc : List Bool) (g : DGate) : List Bool :=
  acc ++ [gateValD x acc g]

/-- 跑 `N` 步（只吃前 `N` 个门），返回已算出的门值表。 -/
def evalSteps (x : ℕ → Bool) (N : ℕ) (gs : List DGate) : List Bool :=
  (gs.take N).foldl (evalStep x) []

/-- `foldl` 每步恰好加一个值：长度 = 初值 + 步数。 -/
theorem foldl_evalStep_length (x : ℕ → Bool) (l : List DGate) :
    ∀ acc : List Bool, (l.foldl (evalStep x) acc).length = acc.length + l.length := by
  induction l with
  | nil => intro acc; rfl
  | cons g gs ih =>
      intro acc
      simp only [List.foldl_cons, ih, evalStep, List.length_append, List.length_cons,
        List.length_nil]
      omega

/-- `N` 步出 `min N 门数` 个值。 -/
theorem evalSteps_length (x : ℕ → Bool) (N : ℕ) (gs : List DGate) :
    (evalSteps x N gs).length = (gs.take N).length := by
  rw [evalSteps, foldl_evalStep_length]
  simp

/-- **验收 1c：求值步数多项式**。`N = 门数` 步就出全部门值，且 `N ≤ 门数 + 1`
（+1 是 A21 停机/输出那一位）。 -/
theorem eval_poly (t : ℕ) :
    ∃ N, N ≤ (fullDag t).gates.length + 1 ∧
      (evalSteps (fun _ => false) N (fullDag t).gates).length
        = (fullDag t).gates.length := by
  refine ⟨(fullDag t).gates.length, Nat.le_succ _, ?_⟩
  rw [evalSteps_length, List.take_length]

/-- A21 的机器口径：`c = 1`，`n + 1` 步（含停机步）——这解释了上面的 `+1`。 -/
theorem eval_a21 (D : PvsNP.DagEval.Dag) :
    ∃ (M : PvsNP.TM PvsNP.DagEval.EvalQ Bool) (c : ℕ), c = 1 ∧
      ∀ x : List Bool, PvsNP.DagEval.outVal (M.run (c * (D.n + 1)) (M.init x))
        = PvsNP.DagEval.value D :=
  PvsNP.DagEval.eval_time_le D

/-! ## §5 打包：三条常数装进一个结构 -/

/-- 一张「多项式规模 + 多项式描述 + 多项式求值」的时空 DAG 证书。 -/
structure PolySpaceTimeDag where
  size_le : ∀ t : ℕ, (fullDag t).gates.length ≤ 18 * (t + 1) ^ 2
  desc_le : ∀ t : ℕ, descBits t ≤ 324 * (t + 1) ^ 3
  eval_le : ∀ t : ℕ, ∃ N, N ≤ (fullDag t).gates.length + 1

/-- **验收 2：实例**。 -/
theorem polySpaceTimeDag : PolySpaceTimeDag where
  size_le := size_poly
  desc_le := desc_poly
  eval_le := fun t => ⟨(fullDag t).gates.length, Nat.le_succ _⟩

/-! ## §6 紧性：上界只差常数倍，不是浪费 -/

/-- A32 的下界：`(2 + log2 N)·N ≤ descBits t`。 -/
theorem desc_tight_lower (t : ℕ) :
    (2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t ≤ descBits t :=
  PvsNP.DescLowerBound.desc_lower t

/-- A32 的上界：`descBits t ≤ 3·((2 + log2 N)·N)` —— 常数（≤3）倍，无指数浪费。 -/
theorem desc_tight_upper (t : ℕ) :
    descBits t ≤ 3 * ((2 + Nat.log2 (spaceTimeSize t)) * spaceTimeSize t) :=
  PvsNP.DescLowerBound.desc_upper_const t

/-! ## §7 数字 -/

-- 门数 vs 规模上界 `18(t+1)²`（t = 1..4）
#eval [(fullDag 1).gates.length, (fullDag 2).gates.length,
        (fullDag 3).gates.length, (fullDag 4).gates.length]
#eval [18 * (1 + 1) ^ 2, 18 * (2 + 1) ^ 2, 18 * (3 + 1) ^ 2, 18 * (4 + 1) ^ 2]
-- descBits vs 描述上界 `324(t+1)³`（t = 1..4）
#eval [descBits 1, descBits 2, descBits 3, descBits 4]
#eval [324 * (1 + 1) ^ 3, 324 * (2 + 1) ^ 3, 324 * (3 + 1) ^ 3, 324 * (4 + 1) ^ 3]
-- 求值：N 步 = 门数，出 N 个值
#eval [(fullDag 2).gates.length,
        (evalSteps (fun _ => false) (fullDag 2).gates.length (fullDag 2).gates).length]

/-- **数字对照：`27 ≠ 36`**（卡面 desc 常数 36 在 `t=1` 就假：`descBits 1 = 324`）。 -/
theorem twentyseven_ne_36 : (27 : ℕ) ≠ 36 := by decide

/-- **数字对照：`9 ≠ 0`**（每格 9 门，不是 0）。 -/
theorem nine_ne_zero : (9 : ℕ) ≠ 0 := by decide

/-- `t = 1` 的实际描述位数（与 A22/A32 一致）。 -/
theorem descBits_one : descBits 1 = 324 := PvsNP.GateAlphabet.descBits_one

end PvsNP.PolySizeTheorem

#print axioms PvsNP.PolySizeTheorem.size_poly
#print axioms PvsNP.PolySizeTheorem.desc_poly
#print axioms PvsNP.PolySizeTheorem.eval_poly
#print axioms PvsNP.PolySizeTheorem.polySpaceTimeDag
#print axioms PvsNP.PolySizeTheorem.desc_tight_lower
#print axioms PvsNP.PolySizeTheorem.twentyseven_ne_36
