import PvsNP.IterPhysical
import PvsNP.InitBridge

/-!
# D41：入口桥串进整趟 + `K` 拍步数上界

## 现场（D40 已绿）

`iterStep_physical` / `runKP_run` / `iterStepsFK_physical` 把 D39 的 `singleTM4` 接成
物理 `K` 拍：每拍 `roundSteps a n c = singleSteps a n c + (a*n+c+1+n) + 1`，
落点 = `roundIn (accK K a) n (hzPrefixK K a ++ L)`。

## 本文件（零新机器、零 sorry）

1. **入口桥串进取数**（`entryWire_run`）：D13 的 `initTM` 把 `roundIn a n L` 转成
   `o/z` 流（`2*(a+n)+3` 步），D12 的 `coeffTM` 再从流首块读出一个系数
   （`a+1` 步）。两段接起来 = 「入口桥 + 首块取数」，步账
   `entryTotal a n = (2*(a+n)+3) + (a+1)`（线性、与 `L` 无关）。
   这一步**只是复用** `InitBridge.pipeline_run_one`，不造机。
2. **`accK` 放大**（`accK_le`）：`accK n c K a ≤ (a+c)*(n+1)^K` —— 只需 `n ≥ 1`，
   纯算术归纳（这是「要常数上界先放大 accK」那一格）。
3. **`K` 拍步数显式**（`iterStepsKP_eq_sum`）：
   `iterStepsKP n c K a = Σ_{x ∈ stepAccs K a} roundSteps x n c`，
   即 `Σ_k roundSteps a_k`（`a_{k+1} = a_k*n+c`）。
4. **常数上界**（`iterStepsKP_le_uniform`）：若 `roundSteps` 在这条 acc 链上
   一致有界 `Cs`，则 `iterStepsKP n c K a ≤ K * Cs` —— `K × 常数`。
   （`roundSteps` 对 `a` 的单调性尚未证，见 NOTES_D41 §4。）
5. **`wholeRun_physical`**：`K` 拍整趟（从 `roundIn a n L` 到末轮 `roundIn`）
   端点 + 显式步账。

零 sorry / admit；公理只沿用 `[propext, Quot.sound, Classical.choice]`；
未改任何已存在 `.lean`。
-/

namespace PvsNP
namespace InitBridgeWire

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)
open PvsNP.HornerIter (accK hzPrefixK)
open PvsNP.IterPhysical (runKP iterStepsKP roundSteps singleSteps)

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000

/-! ## 1. 入口桥 + 首块取数（复用 `pipeline_run_one`，不造机） -/

/-- 入口桥 + 首块取数的总步数：`initTM` 的 `2*(a+n)+3` + `coeffTM` 的 `a+1`。 -/
def entryTotal (a n : ℕ) : ℕ := (2 * (a + n) + 3) + (a + 1)

/-- 展开：`entryTotal` 就是两段步数的和（线性于 `a+n`）。 -/
theorem entryTotal_eq (a n : ℕ) :
    entryTotal a n = 2 * (a + n) + 3 + (a + 1) := rfl

/-- **`entryWire_run`**：从第一拍入口 `roundIn a n L` 出发，入口桥把寄存器布局
转成取数流（`2*(a+n)+3` 步），`coeffTM` 再读首块 `o^a`（`a+1` 步），
落到「工作区 `L` + 左带 `hread :: hw^a`」，流余下 `o^n z` 未动。 -/
theorem entryWire_run (a n : ℕ) (L : List ΓH) :
    PvsNP.CoeffStream.coeffTM.run (a + 1)
        (PvsNP.InitBridge.initTM.run (2 * (a + n) + 3) (roundIn a n L))
      = cfH 2 (PvsNP.CoeffStream.hread :: (List.replicate a hw ++ L))
          (List.replicate n ho ++ [hz]) :=
  PvsNP.InitBridge.pipeline_run_one a n L

/-- 同上，写成 `entryTotal` 口径（`initTM` 段用 `entryTotal - (a+1)` 展开版）。 -/
theorem entryWire_steps (a n : ℕ) (L : List ΓH) :
    PvsNP.CoeffStream.coeffTM.run (a + 1)
        (PvsNP.InitBridge.initTM.run (entryTotal a n - (a + 1)) (roundIn a n L))
      = cfH 2 (PvsNP.CoeffStream.hread :: (List.replicate a hw ++ L))
          (List.replicate n ho ++ [hz]) := by
  rw [entryTotal_eq, Nat.add_sub_cancel]
  exact entryWire_run a n L

/-! ## 2. `accK` 放大：`accK n c K a ≤ (a+c)*(n+1)^K` -/

/-- 单步放大（`n ≥ 1`）：`a*n + c + c ≤ (a+c)*(n+1)`。 -/
theorem accK_step_le (a n c : ℕ) (hn : 1 ≤ n) : a * n + c + c ≤ (a + c) * (n + 1) := by
  have hcn : c ≤ c * n := by
    calc c = c * 1 := by ring
      _ ≤ c * n := Nat.mul_le_mul_left c hn
  nlinarith

/-- **`accK_le`**（`n ≥ 1`）：`K` 拍后的 acc 不超过 `(a+c)*(n+1)^K`。 -/
theorem accK_le_add (n c K a : ℕ) (hn : 1 ≤ n) :
    accK n c K a + c ≤ (a + c) * (n + 1) ^ K := by
  induction K generalizing a with
  | zero =>
    show a + c ≤ (a + c) * (n + 1) ^ 0
    simp
  | succ k ih =>
    have h := ih (a * n + c)
    have hstep : (a * n + c) + c ≤ (a + c) * (n + 1) := accK_step_le a n c hn
    calc accK n c k (a * n + c) + c
        ≤ ((a * n + c) + c) * (n + 1) ^ k := h
      _ ≤ ((a + c) * (n + 1)) * (n + 1) ^ k := Nat.mul_le_mul_right _ hstep
      _ = (a + c) * (n + 1) ^ (k + 1) := by rw [pow_succ]; ring

/-- **`accK_le`**：`accK n c K a ≤ (a+c)*(n+1)^K`（`n ≥ 1` 时；无其他假设）。 -/
theorem accK_le (n c K a : ℕ) (hn : 1 ≤ n) : accK n c K a ≤ (a + c) * (n + 1) ^ K := by
  have h := accK_le_add n c K a hn
  omega

/-! ## 3. `K` 拍步数写成显式和 `Σ_k roundSteps a_k` -/

/-- 逐拍的 acc 序列（长度 `K`）：`a, a*n+c, (a*n+c)*n+c, …`。 -/
def stepAccs (n c : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, a => a :: stepAccs n c k (a * n + c)

/-- **`iterStepsKP_eq_sum`**：`K` 拍物理步数 = `Σ_{x ∈ stepAccs} roundSteps x`。 -/
theorem iterStepsKP_eq_sum (n c K a : ℕ) :
    iterStepsKP n c K a = List.sum ((stepAccs n c K a).map (fun x => roundSteps x n c)) := by
  induction K generalizing a with
  | zero => simp [iterStepsKP, stepAccs]
  | succ k ih =>
    show roundSteps a n c + iterStepsKP n c k (a * n + c)
        = List.sum ((stepAccs n c (k + 1) a).map (fun x => roundSteps x n c))
    rw [ih (a * n + c)]
    simp [stepAccs, List.map_cons, List.sum_cons]

/-- 推论：`iterStepsKP` 就是 `Σ_k roundSteps (a_k)`，长度 `K`。 -/
theorem iterStepsKP_eq_sum_len (n c K a : ℕ) :
    iterStepsKP n c K a = List.sum ((stepAccs n c K a).map (fun x => roundSteps x n c))
      ∧ (stepAccs n c K a).length = K :=
  ⟨iterStepsKP_eq_sum n c K a, by
    induction K generalizing a with
    | zero => simp [stepAccs]
    | succ k ih => simp [stepAccs, ih (a * n + c)]⟩

/-! ## 4. 常数上界：`K × 常数` -/

/-- **`iterStepsKP_le_uniform`**：若每拍的 `roundSteps` 一致 ≤ `Cs`，则 `K` 拍 ≤ `K*Cs`。 -/
theorem iterStepsKP_le_uniform (n c K a Cs : ℕ)
    (hCs : ∀ x, roundSteps x n c ≤ Cs) :
    iterStepsKP n c K a ≤ K * Cs := by
  induction K generalizing a with
  | zero => simp [iterStepsKP]
  | succ k ih =>
    show roundSteps a n c + iterStepsKP n c k (a * n + c) ≤ (k + 1) * Cs
    have h1 : roundSteps a n c ≤ Cs := hCs a
    have h2 : iterStepsKP n c k (a * n + c) ≤ k * Cs := ih (a * n + c)
    calc roundSteps a n c + iterStepsKP n c k (a * n + c)
        ≤ Cs + k * Cs := Nat.add_le_add h1 h2
      _ = (k + 1) * Cs := by ring

/-! ## 5. `wholeRun_physical`：整趟端点 + 显式步账 -/

/-- 整趟（`K` 拍物理）从第一拍入口出发的落点。 -/
def wholeRun (K a n c : ℕ) (L : List ΓH) : Cfg ℕ ΓH := runKP n c K a (roundIn a n L)

/-- **`wholeRun_physical`**：整趟端点 = `roundIn (accK K a) n (hzPrefixK K a ++ L)`，
步账 `iterStepsKP n c K a = Σ_k roundSteps a_k`，且 `K+1` 拍 = 一拍 + 余下 `K` 拍。 -/
theorem wholeRun_physical (K a n c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (L : List ΓH) :
    wholeRun K a n c L
        = roundIn (accK n c K a) n (hzPrefixK n c K a ++ L)
      ∧ iterStepsKP n c K a = List.sum ((stepAccs n c K a).map (fun x => roundSteps x n c))
      ∧ iterStepsKP n c (K + 1) a = roundSteps a n c + iterStepsKP n c K (a * n + c) :=
  ⟨PvsNP.IterPhysical.runKP_run K a n c ha hc hn L,
   iterStepsKP_eq_sum n c K a, rfl⟩

/-- 整趟的 `K × 常数` 上界（`hCs` 一致界版）。 -/
theorem wholeRun_steps_le (K a n c Cs : ℕ) (hCs : ∀ x, roundSteps x n c ≤ Cs) :
    iterStepsKP n c K a ≤ K * Cs :=
  iterStepsKP_le_uniform n c K a Cs hCs

/-! ## 6. `decide` 小例（`n = c = 1`，`a = 2`） -/

example : entryTotal 2 1 = 12 := by decide

example : accK 1 1 3 2 = 5 := by decide

example : stepAccs 1 1 3 2 = [2, 3, 4] := by decide

end InitBridgeWire
end PvsNP
