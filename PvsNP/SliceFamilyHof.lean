import PvsNP.SliceFamilyH

/-!
# L71 · 泛 `q` 的前端机 `Hof`：**接口 + 归约 + 已覆盖区间 + 证否**

`SliceFamilyH.lean` 只把 `coeffs = [c₀, c₁]`（`polyEval [c₀,c₁] n = c₀+c₁n`）物化成
`HTM c₀ c₁`（`HStation`，状态数 `c₀+c₁+35`，**不依赖 `n`**）。
L69 的 `sliceFamilyCorrect_final_of_slots` 的 `hPsp` 槽要**泛 `q`**（任意系数表）的真机。
本文件对它做四件事，全部是真命题 / 真定义：

1. **代数层**（§1）：`polyEval` 的分段规律（`polyEval_append`）、单项/二次项显式值、
   `|cs| ≤ 2` 已由 `HTM` 覆盖的桥。
2. **证否层**（§2）：**一次多项式机不可能算 `n²`**——
   `¬ ∃ c₀ c₁, ∀ n, polyEval [0,0,1] n = polyEval [c₀,c₁] n`。
   即 `HTM` 这台机**不能**当 `Hof [0,0,1]` 用；泛 `q` 必须新机。
3. **账目层**（§3–§4）：把「`|cs|` 层 Horner 折叠」的计划状态数 `hofK` 与步数 `hofCost`
   写成显式递归，并**证掉其算术**（`hofK_succ` / `hofK_closed` / `hofCost_succ`），
   使「`Kof` 只依赖 `cs`、乘数次数」有可引用公式。
4. **接口层**（§5）：缺的原语用 `MvSpec` / `RoundSpec` 两个 `Prop` 精确定义收口。

## 本文件不做什么（如实）

**`mvTM`（乘变数一元块 `1^a Z 1^b ↦ 1^a Z 1^{ab}`，有限状态）未造。**
原因与精确估计见 `NOTES_L71_HOF.md` §3：
* 仓里唯一现成的一元乘法是 `MulU.mulU : TM ℕ ΓH`（`MulU.lean` 1208 行），
  状态类型是 `ℕ`（**无限状态**）、字母表 `ΓH = Fin 10`；
  而 `Station` 要 `TM Q (Option Bool)`（3 符号）且 `Q` 有限（`sliceChainFront` 的 `K'` = 状态数）。
  两处都对不上，**不能移植**。
* 重造量级按 `MulU.lean` 估：3 符号重设计 ≈ 700–1000 行；折叠还要
  「插栅栏 / 去前缀压缩」两台搬移机 ≈ 200–400 行；折叠管线 ≈ 150 行。合计 ≈ 1100–1650 行。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace SliceFamilyHof

open PvsNP.SliceFamilyFront (Station oneEntry polyEntry)
open PvsNP.SliceFamilyH (HTM HStation hHSteps KHh)
open PvsNP.EnumChainFull (PaddedTape)
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-! ## 1. 代数层：`polyEval` 的分段与显式值 -/

theorem polyEval_nil' (n : ℕ) : polyEval [] n = 0 := by simp [polyEval]

theorem polyEval_cons' (c : ℕ) (cs : List ℕ) (n : ℕ) :
    polyEval (c :: cs) n = polyEval cs n * n + c := by simp [polyEval]

/-- **分段规律**（低次在前）：`polyEval (cs ++ ds) n = polyEval cs n + n^|cs| · polyEval ds n`。
这是「逐层 Horner 折叠」的算术根据：每多折一层，后面部分整体升一次幂。 -/
theorem polyEval_append : ∀ (cs ds : List ℕ) (n : ℕ),
    polyEval (cs ++ ds) n = polyEval cs n + n ^ cs.length * polyEval ds n
  | [], ds, n => by simp [polyEval]
  | c :: cs, ds, n => by
    have ih := polyEval_append cs ds n
    simp only [List.cons_append, polyEval_cons', List.length_cons, ih, Nat.pow_succ]
    ring

/-- 单项式：`polyEval [c] n = c`（零次多项式，与 `n` 无关）。 -/
theorem polyEval_singleton (c n : ℕ) : polyEval [c] n = c := by simp [polyEval]

/-- 两项：`polyEval [c₀,c₁] n = c₀ + c₁·n`（与 `HStation` 里同一式）。 -/
theorem polyEval_pair' (c0 c1 n : ℕ) : polyEval [c0, c1] n = c0 + c1 * n := by
  simp [polyEval, Nat.add_comm, Nat.mul_comm]

/-- 二次项：`polyEval [0,0,1] n = n·n`。 -/
theorem polyEval_quadratic (n : ℕ) : polyEval [0, 0, 1] n = n * n := by
  simp [polyEval]

/-- `|cs| = 1` 也在 `HTM` 射程里：`polyEval [c] n = polyEval [c,0] n`。 -/
theorem polyEval_singleton_as_deg1 (c n : ℕ) : polyEval [c] n = polyEval [c, 0] n := by
  rw [polyEval_singleton, polyEval_pair']
  omega

/-- **`|cs| ≤ 2` 区间已被 `HStation` 覆盖**（两系数就是泛 `q` 的特例，逐字复用）。 -/
theorem hofStation_deg_le_one (c0 c1 : ℕ) :
    Station (HTM c0 c1) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval [c0, c1] n)) (fun n => hHSteps c0 c1 n) :=
  HStation c0 c1

/-- 常数项（`cs = [c]`）的对外契约为 `HTM c 0`：`oneEntry n ↦ oneEntry (polyEval [c] n)`。 -/
theorem hofStation_deg_zero (c : ℕ) :
    Station (HTM c 0) (fun n => oneEntry n)
      (fun n => oneEntry (polyEval [c] n)) (fun n => hHSteps c 0 n) := by
  have h := HStation c 0
  refine ⟨h.blank_none, ?_, h.safe⟩
  intro n
  obtain ⟨L, a, R, hr, hp⟩ := h.exit n
  exact ⟨L, a, R, hr, by simpa [polyEval_singleton_as_deg1 c n] using hp⟩

/-! ## 2. 证否层：一次多项式机**不能**算 `n²`

`HTM` 的输出永远是 `c₀+c₁n`，而 `q = X²` 要 `n²`，两者作为 `n` 的函数**不同**，
所以任何 `c₀,c₁` 都失败。这把「泛 `q` 只补个空间账」掐掉。 -/

/-- **不存在** `c₀,c₁` 使一次多项式逐点等于 `n²`（故 `HTM` 不能冒充 `Hof [0,0,1]`）。 -/
theorem no_deg1_equals_quadratic :
    ¬ ∃ c0 c1 : ℕ, ∀ n : ℕ, polyEval [0, 0, 1] n = polyEval [c0, c1] n := by
  rintro ⟨c0, c1, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [polyEval_quadratic, polyEval_pair'] at h0 h1 h2
  omega

/-! ## 3. 账目层：`hofK` —— `|cs|` 层折叠的计划状态数（只依赖 `cs`，不依赖 `n`）

每层 = `mv`（乘变数，`kmv` 态）▸ 交接 1 步 ▸ `addC c`（`c+7` 态）▸ 交接 1 步 ▸ 回栅（`kref` 态）。
首尾 = `markTM`（5 态）与 `cleanTM`（10 态）。于是

  `hofK cs = 5 + Σ_{c∈cs}(kmv + (c+7) + kref + 2) + 10`。

「状态数只依赖 `cs`」在这里是恒等式级别的：式子中没有 `n`，`hofK_succ` / `hofK_closed` 钉死。 -/

/-- 计划状态数（`kmv` = 乘变数机状态数，`kref` = 回栅机状态数；都是 `cs` 的一部分）。 -/
def hofK (kmv kref : ℕ) (cs : List ℕ) : ℕ :=
  5 + (cs.map (fun c => kmv + (c + 7) + kref + 2)).sum + 10

/-- 逐层递推：多一个系数 `c` 就多 `kmv + c + kref + 9` 个状态。 -/
theorem hofK_succ (kmv kref : ℕ) (c : ℕ) (cs : List ℕ) :
    hofK kmv kref (c :: cs) = hofK kmv kref cs + (kmv + c + kref + 9) := by
  simp [hofK, List.map_cons, List.sum_cons]
  omega

/-- 闭式：`15 + |cs|·(kmv+kref+9) + Σ_{c∈cs} c`。 -/
theorem hofK_closed (kmv kref : ℕ) (cs : List ℕ) :
    hofK kmv kref cs = 5 + (cs.length * (kmv + kref + 9) + cs.sum) + 10 := by
  induction cs with
  | nil => simp [hofK]
  | cons c cs ih =>
    rw [hofK_succ, ih]
    simp only [List.length_cons, List.sum_cons]
    ring

/-- `Kof`：`Hof cs` 的计划状态数（对某组 `kmv,kref`），记法别名。 -/
def Kof (kmv kref : ℕ) (cs : List ℕ) : ℕ := hofK kmv kref cs

/-- `Kof` 的闭式（`Kof` 只依赖 `cs` 与两个机器常数，**不依赖 `n`**）。 -/
theorem Kof_closed (kmv kref : ℕ) (cs : List ℕ) :
    Kof kmv kref cs = 15 + cs.length * (kmv + kref + 9) + cs.sum := by
  rw [Kof, hofK_closed]
  ring

/-! ## 4. 账目层：`hofCost` —— 计划步数（Horner 逐层累加）

`hofCost` 的定义就是「从低层往上折」：第 `j` 层把当前累积值 `A` 乘上 `n`（`mv A n` 步），
再加常数 `c`（`2*(A*n)+3*c+5` 步，即 `addTM` 的账）。 -/

/-- 一层的步数：`mv` 段 + `addC` 段。 -/
def layerCost (mv : ℕ → ℕ → ℕ) (c A n : ℕ) : ℕ :=
  mv A n + (2 * (A * n) + 3 * c + 5)

/-- 折叠步数（不含首尾 `mark`/`clean`；那两段另计）。 -/
def hofCost (mv : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => hofCost mv cs n + (layerCost mv c (polyEval cs n) n + 2)

/-- 递推式（多一层 = 该层账 + 2 步交接）。 -/
theorem hofCost_succ (mv : ℕ → ℕ → ℕ) (c : ℕ) (cs : List ℕ) (n : ℕ) :
    hofCost mv (c :: cs) n
      = layerCost mv c (polyEval cs n) n + 2 + hofCost mv cs n := by
  simp [hofCost, Nat.add_comm, Nat.add_left_comm]

/-- `hofCost` 的空表值。 -/
theorem hofCost_nil_eq (mv : ℕ → ℕ → ℕ) (n : ℕ) : hofCost mv [] n = 0 := rfl

/-- **乘数次数下界**：`hofCost ≥ 2·|cs|`——每层至少 2 步交接，故层数（= 系数个数）
就是乘数次数。 -/
theorem hofCost_ge_two_mul_length (mv : ℕ → ℕ → ℕ) :
    ∀ (cs : List ℕ) (n : ℕ), 2 * cs.length ≤ hofCost mv cs n
  | [], n => by simp [hofCost]
  | c :: cs, n => by
    have ih := hofCost_ge_two_mul_length mv cs n
    rw [hofCost_succ, List.length_cons]
    omega

/-- `hofCost` 在 `[c₀,c₁]` 上的显式值（两层折叠）。 -/
theorem hofCost_pair (mv : ℕ → ℕ → ℕ) (c0 c1 n : ℕ) :
    hofCost mv [c0, c1] n
      = layerCost mv c0 (polyEval [c1] n) n + 2
        + (layerCost mv c1 0 n + 2) := by
  simp [hofCost, polyEval]
  ring

/-! ## 5. 接口层：缺的原语 `mv` 与「一层」`RoundSpec` 的精确陈述

两个 `Prop` 是**规格**（不是定理）：任何未来把 `mv` 造出来的文件，
给出这两个结构的一个 inhabitant，`hofK` / `hofCost` 的账就能直接接上。 -/

/-- **乘变数原语规格**：`1^a Z 1^b ↦ 1^a Z 1^{ab}`（`a` 保留、`b` 消耗），
状态数 `Fin kmv`（不依赖 `a,b`），步数上界 `κ·(a+1)·(b+1)²`（`O(a·b²)`）。 -/
structure MvSpec (kmv κ : ℕ) : Prop where
  machine : ∃ (mv : TM (Fin kmv) (Option Bool)),
    mv.blank = none ∧
    (∀ a b : ℕ, ∃ L a' R,
      mv.run (κ * (a + 1) * (b + 1) ^ 2 + 8)
        ⟨mv.start, [], some false,
          List.replicate a (some true) ++ [some false] ++ List.replicate b (some true) ++ [none]⟩
        = ⟨mv.accept, L, a', R⟩ ∧
      PaddedTape ⟨[], some false,
          List.replicate a (some true) ++ [some false] ++ List.replicate (a * b) (some true) ++ [none]⟩
        ⟨L, a', R⟩)

/-- **一层规格**：`⟨1^{A} Z 1^{n} ␣⟩ ↦ ⟨1^{A·n+c} Z 1^{n} ␣⟩`（乘变数 + 补常数 + 回栅，一次成型）。
`|cs|` 层摞起来就是 `Hof cs`，`hofK` / `hofCost` 的形状照此计。 -/
structure RoundSpec (kmv kref κ : ℕ) : Prop where
  round : ∀ c : ℕ, ∃ (R : TM (Fin (kmv + (c + 7) + kref)) (Option Bool)),
    R.blank = none ∧
    (∀ A n : ℕ, ∃ L a' Rd,
      R.run (κ * (A + 1) * (n + 1) ^ 2 + 2 * (A * n) + 3 * c + 9)
        ⟨R.start, [], some false,
          List.replicate A (some true) ++ [some false] ++ List.replicate n (some true) ++ [none]⟩
        = ⟨R.accept, L, a', Rd⟩ ∧
      PaddedTape ⟨[], some false,
          List.replicate (A * n + c) (some true) ++ [some false] ++
            List.replicate n (some true) ++ [none]⟩
        ⟨L, a', Rd⟩)

/-! ## 6. 与 `HStation` 的记账对照（`|cs| ≤ 2` 的常数差，如实记）

`HStation` 的机器 `HTM c₀ c₁` 状态数 `KHh c₀ c₁ = c₀+c₁+35`。
§3 的 `hofK` 若取 `kmv = 8`、`kref = 0`，对 `[c₀,c₁]` 给出 `c₀+c₁+49`，
比 `KHh` 多常数 14：`HTM` 靠「常数乘 + push 寄存器」省掉了通用变数乘的件，两套账各自自洽。 -/

/-- `KHh` 的显式式：`c₀+c₁+35`。 -/
theorem KHh_closed (c0 c1 : ℕ) : KHh c0 c1 = c0 + c1 + 35 :=
  PvsNP.SliceFamilyH.KHh_eq c0 c1

/-- `hofK` 在 `[c₀,c₁]` 上的显式值。 -/
theorem hofK_pair (kmv kref c0 c1 : ℕ) :
    hofK kmv kref [c0, c1] = 15 + 2 * (kmv + kref + 9) + (c0 + c1) := by
  rw [hofK_closed]
  simp
  ring

/-- 差值是常数 14（`kmv = 8, kref = 0`）：记账口径差，不是矛盾。 -/
theorem hofK_pair_vs_HTM (c0 c1 : ℕ) :
    hofK 8 0 [c0, c1] = KHh c0 c1 + 14 := by
  rw [hofK_pair, KHh_closed]
  ring

end SliceFamilyHof
end PvsNP
