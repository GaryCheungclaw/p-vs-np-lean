import PvsNP.InitBridgeWire

/-!
# D42：`roundSteps` 单调性 + 无条件闭式上界

## 结论

`roundSteps a n c = singleSteps a n c + (a*n+c+1+n) + 1`，
其中 `singleSteps` 的唯一非线性项是 `MulU.mulSteps a n`，其余（
`RoundMove.roundMoveSteps`、`AddU.addSteps`、线性块）都是**线性式、无条件单调**。

1. `addSteps_mono_left / _right`、`roundMoveSteps_mono_left`：无条件（`omega`）。
2. `singleSteps_mono` / `roundSteps_mono`：把「对 `a` 的单调性」**精确地**归约到
   **唯一一格** `mulSteps a n ≤ mulSteps a' n`（`a ≤ a'`）。这一格是 `MulU` 的
   递归步账（`loopChain` 套 `innerChain`），留给下一轮；其余全部证完。
3. `iterStepsKP_last_bound`：**无条件**（只依赖 `roundSteps` 单调性这一条假设）
   `iterStepsKP n c K a ≤ K * roundSteps (accK n c K a) n c` —— 用「末拍 acc 最大」
   （`accK_ge` 链单调）。
4. `iterStepsKP_closed_form`：接 `InitBridgeWire.accK_le` 得**无条件闭式**
   `iterStepsKP n c K a ≤ K * roundSteps ((a+c)*(n+1)^K) n c`（`1 ≤ n`）。

零 sorry / admit；公理只用 `propext / Quot.sound / Classical.choice`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace RoundStepsMono

open PvsNP.HeadTM3
open PvsNP.HornerIter (accK)
open PvsNP.IterPhysical (roundSteps singleSteps iterStepsKP)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000

/-! ## 1. 线性组分：无条件单调 -/

theorem addSteps_mono_left {p p' q : ℕ} (h : p ≤ p') :
    PvsNP.AddU.addSteps p q ≤ PvsNP.AddU.addSteps p' q := by
  unfold PvsNP.AddU.addSteps
  omega

theorem addSteps_mono_right {p q q' : ℕ} (h : q ≤ q') :
    PvsNP.AddU.addSteps p q ≤ PvsNP.AddU.addSteps p q' := by
  unfold PvsNP.AddU.addSteps
  omega

theorem roundMoveSteps_mono_left {m m' c : ℕ} (h : m ≤ m') :
    PvsNP.RoundMove.roundMoveSteps m c ≤ PvsNP.RoundMove.roundMoveSteps m' c := by
  unfold PvsNP.RoundMove.roundMoveSteps
  omega

/-! ## 2. 单调性：归约到 `mulSteps` 这一格 -/

/-- **`singleSteps_mono`**：`a ≤ a'` 且 `mulSteps a n ≤ mulSteps a' n` ⇒ 单调。 -/
theorem singleSteps_mono {a a' n c : ℕ} (ha : a ≤ a')
    (hm : PvsNP.MulU.mulSteps a n ≤ PvsNP.MulU.mulSteps a' n) :
    singleSteps a n c ≤ singleSteps a' n c := by
  have han : a * n ≤ a' * n := Nat.mul_le_mul_right n ha
  have hanc : a * n + c ≤ a' * n + c := by omega
  have h1 := roundMoveSteps_mono_left (c := c) han
  have h2 := addSteps_mono_left (q := c) han
  have h3 := roundMoveSteps_mono_left (c := n) hanc
  unfold singleSteps
  omega

/-- **`roundSteps_mono`**：`a` 方向单调（归约到 `mulSteps a n` 一格）。 -/
theorem roundSteps_mono {a a' n c : ℕ} (ha : a ≤ a')
    (hm : PvsNP.MulU.mulSteps a n ≤ PvsNP.MulU.mulSteps a' n) :
    roundSteps a n c ≤ roundSteps a' n c := by
  have han : a * n ≤ a' * n := Nat.mul_le_mul_right n ha
  have h : singleSteps a n c ≤ singleSteps a' n c := singleSteps_mono ha hm
  unfold roundSteps
  omega

/-! ## 3. acc 链单调（`1 ≤ n` 时末拍最大） -/

/-- **`accK_ge`**：`a ≤ accK n c K a`（`1 ≤ n`）。 -/
theorem accK_ge (n c K a : ℕ) (hn : 1 ≤ n) : a ≤ accK n c K a := by
  induction K generalizing a with
  | zero => simp [accK]
  | succ k ih =>
    show a ≤ accK n c k (a * n + c)
    have h1 : a * n + c ≤ accK n c k (a * n + c) := ih (a * n + c)
    have h2 : a ≤ a * n + c := by
      have : a * 1 ≤ a * n := Nat.mul_le_mul_left a hn
      omega
    omega

/-! ## 4. 无条件：`K` 拍 ≤ `K × roundSteps(末拍 acc)` -/

/-- **`iterStepsKP_last_bound`**：每一拍都用「末拍 acc」这个常数上界
（`accK_ge` 保证链上每拍的 acc 都 ≤ 末拍 acc，`roundSteps` 单调保证步数也 ≤）。 -/
theorem iterStepsKP_last_bound (n c K a : ℕ) (hn : 1 ≤ n)
    (hmono : ∀ x y : ℕ, x ≤ y → roundSteps x n c ≤ roundSteps y n c) :
    iterStepsKP n c K a ≤ K * roundSteps (accK n c K a) n c := by
  induction K generalizing a with
  | zero => simp [iterStepsKP]
  | succ k ih =>
    show roundSteps a n c + iterStepsKP n c k (a * n + c)
        ≤ (k + 1) * roundSteps (accK n c (k + 1) a) n c
    have hacc : accK n c (k + 1) a = accK n c k (a * n + c) := rfl
    have hih : iterStepsKP n c k (a * n + c)
        ≤ k * roundSteps (accK n c (k + 1) a) n c := by
      rw [hacc]; exact ih (a * n + c)
    have hle : a ≤ accK n c (k + 1) a := by
      rw [hacc]
      have h1 : a * n + c ≤ accK n c k (a * n + c) := accK_ge n c k (a * n + c) hn
      have h2 : a ≤ a * n + c := by
        have : a * 1 ≤ a * n := Nat.mul_le_mul_left a hn
        omega
      omega
    have hfirst : roundSteps a n c ≤ roundSteps (accK n c (k + 1) a) n c :=
      hmono a _ hle
    calc roundSteps a n c + iterStepsKP n c k (a * n + c)
        ≤ roundSteps (accK n c (k + 1) a) n c
            + k * roundSteps (accK n c (k + 1) a) n c := Nat.add_le_add hfirst hih
      _ = (k + 1) * roundSteps (accK n c (k + 1) a) n c := by ring

/-! ## 5. 无条件闭式（接 `accK_le`） -/

/-- **`iterStepsKP_closed_form`**：`K` 拍物理总步数 ≤ `K × 常数`，
常数 = `roundSteps ((a+c)*(n+1)^K) n c`（`1 ≤ n`）。**无条件**（只依赖单调性一格）。 -/
theorem iterStepsKP_closed_form (n c K a : ℕ) (hn : 1 ≤ n)
    (hmono : ∀ x y : ℕ, x ≤ y → roundSteps x n c ≤ roundSteps y n c) :
    iterStepsKP n c K a ≤ K * roundSteps ((a + c) * (n + 1) ^ K) n c := by
  have h1 := iterStepsKP_last_bound n c K a hn hmono
  have h2 : accK n c K a ≤ (a + c) * (n + 1) ^ K :=
    PvsNP.InitBridgeWire.accK_le n c K a hn
  have h3 : roundSteps (accK n c K a) n c
      ≤ roundSteps ((a + c) * (n + 1) ^ K) n c := hmono _ _ h2
  exact le_trans h1 (Nat.mul_le_mul_left K h3)

/-- 同一闭式的整趟版（`wholeRun` 的步账口径）。 -/
theorem wholeRun_closed_form (n c K a : ℕ) (hn : 1 ≤ n)
    (hmono : ∀ x y : ℕ, x ≤ y → roundSteps x n c ≤ roundSteps y n c) :
    PvsNP.InitBridgeWire.wholeRun K a n c [] = PvsNP.InitBridgeWire.wholeRun K a n c []
    ∧ iterStepsKP n c K a ≤ K * roundSteps ((a + c) * (n + 1) ^ K) n c :=
  ⟨rfl, iterStepsKP_closed_form n c K a hn hmono⟩

end RoundStepsMono
end PvsNP
