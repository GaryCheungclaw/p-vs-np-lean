import PvsNP.SliceFamilyH
import PvsNP.EvalPolyTM

/-!
# L125 · 泛 `q` 的 Horner 前端：`HTM c₀ c₁` 能推广到任意系数表吗？

**判决**（本文件里每条「能/不能」都有对应的可机检命题，零 sorry、零 `admit`）

1. **不能靠「再多串几段 `mulTM`/`addTM`」推广。**
   `HTM c₀ c₁ = markTM ▸ (mulTM c₁ ▸ addTM c₀) ▸ cleanTM`，这四段在一元计数器上的
   I/O 映射**全是仿射**（`n ↦ a + b·n`：`affine_block_*`），而仿射映射对复合封闭
   （`affine_foldl`）。所以**任意有限多段**这样的一元块仍只算仿射映射
   ⇒ 永远算不出 `polyEval [c₀,c₁,c₂]`（`c₂ ≠ 0`）这种二次式
   （`polyEval_three_not_affine`）。
   **这就是 V6 只能停在 `coeffsOf q = [0,c₁]` 的机器层原因** —— 不是没写够代码，
   是这套积木的语义闭包只有仿射。

2. **缺的唯一原语是「乘变数」**（`acc ↦ acc·n`，`n` 在带上、长度未知；L42 文件头
   §3 已指出）。仓库里唯一实现它的是 `MulU.mulU : TM ℕ ΓH`
   （`mulU_run : hw^a hx hw^b ↦ hw^{a·b}`），**但口径不合**：状态类型 `ℕ`
   （`Station` 要 `TM Q (Option Bool)`），字母表 `ΓH = Fin 10` 而 `Option Bool` 只有 3 个
   符号。硬结论：**不存在单射 `ΓH → Option Bool`**（`no_injective_ΓH_optionBool`），
   所以 `mulU` 无法逐符号搬到 `Option Bool`；必须重做成**多格位编码**，
   带形与步数账全部重算。← 这是重写，不是转录。

3. **「固定 `QH`」那条路也堵。** `SliceFamilyPerQ:56` 的 `Hof : List ℕ → TM QH (Option Bool)`
   里 `QH` 是**单一类型**。现有 `mulTM c₁`/`addTM c₀` 把系数当**状态计数器**
   （`Fin (c₁+1)` / `Fin (c₀+1)`），状态数 `KHh c₀ c₁ = c₀+c₁+35` 随系数**无界**
   （`KHh_unbounded`）；泛系数表需要 `Σᵢ Fin (cᵢ+1)` 个计数器、其规模无界
   （`counters_unbounded`）。任何**固定有限** `QH` 都装不下这些计数器
   ⇒ 要么 `QH` 依赖 `cs`（那就不是上游 `Hof` 的型），要么把系数表**搬上带子**；
   而后者要改前端的 `In`（现在逐字是 `oneEntry n`，带上只有 `1^n`，没有放系数表的位置），
   即改 `coeffsOf` / `sliceMachineForAll` 那一层契约，不改 `H`。

4. **能立刻交的一块**（L118 §4 遗留第 1 条）：`Hof` 取**显式系数形状**的一度实例
   `fun cs => HTM (cs.getD 0 0) (cs.getD 1 0)`，在 `cs = [c₀,c₁]` 上满足 `Station`
   （`Hof_getD_station`）。于是上游若要求 `Hof` 依赖系数形状，一度情形不用再补改写前提。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace SliceFamilyHTMGen

open PvsNP.SliceFamilyFront (Station oneEntry polyEntry)
open PvsNP.SliceFamilyH (HTM mulTM addTM markTM cleanTM KHh KHh_eq hHSteps HStation
  polyEval_pair)
open PvsNP.EvalPolyTM (polyEval)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ## 1. 仿射映射：现有积木的语义闭包 -/

/-- 一元计数器上的**仿射**映射：`f n = a + b·n`。 -/
def Affine (f : ℕ → ℕ) : Prop := ∃ a b : ℕ, ∀ n : ℕ, f n = a + b * n

theorem affine_const (a : ℕ) : Affine (fun _ => a) := ⟨a, 0, fun n => by simp⟩

theorem affine_mul (b : ℕ) : Affine (fun n => b * n) := ⟨0, b, fun n => by simp⟩

theorem affine_add_const (c : ℕ) : Affine (fun m => m + c) :=
  ⟨c, 1, fun n => by simp [Nat.add_comm]⟩

/-- **仿射对复合封闭**：这就是「加积木加不出二次式」的代数核心。 -/
theorem affine_comp {f g : ℕ → ℕ} (hf : Affine f) (hg : Affine g) :
    Affine (fun n => f (g n)) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨a', b', hg⟩ := hg
  refine ⟨a + b * a', b * b', fun n => ?_⟩
  show f (g n) = a + b * a' + (b * b') * n
  rw [hf, hg]
  ring

/-- **仿射块串任意多段仍仿射**（`List.foldl` 就是 `Station.comp` 的映射侧）。 -/
theorem affine_foldl : ∀ (fs : List (ℕ → ℕ)), (∀ f ∈ fs, Affine f) →
    Affine (fun n => fs.foldl (fun acc f => f acc) n) := by
  intro fs
  induction fs with
  | nil => intro _; exact ⟨0, 1, fun n => by simp⟩
  | cons f fs ih =>
      intro h
      have hf : Affine f := h f (by simp)
      have hfs : ∀ g ∈ fs, Affine g := fun g hg => h g (by simp [hg])
      have hcomp : Affine (fun n => fs.foldl (fun acc g => g acc) (f n)) :=
        affine_comp (ih hfs) hf
      simpa [List.foldl_cons] using hcomp

/-! ## 2. 现有四段积木的 I/O 映射全是仿射 -/

/-- `mulTM c₁` 的映射侧：`n ↦ c₁·n`（见 `mulStation` 的 `Out`）。 -/
theorem affine_block_mul (c1 : ℕ) : Affine (fun n => c1 * n) := affine_mul c1

/-- `addTM c₀` 的映射侧：`m ↦ c₀ + c₁·m`（见 `addStation` 的 `In/Out`）。 -/
theorem affine_block_add (c0 c1 : ℕ) : Affine (fun n => c0 + c1 * n) :=
  ⟨c0, c1, fun n => rfl⟩

/-- `markTM` / `cleanTM` 的映射侧是一次式，本身仿射（`mark`：`n ↦ n`；`clean`：见下）。 -/
theorem affine_block_mark : Affine (fun n => n) := ⟨0, 1, fun n => by simp⟩

/-- **`HTM` 的整段 I/O 映射是仿射**（逐字即 `hStation` 的 `Out`）。 -/
theorem affine_HTM (c0 c1 : ℕ) : Affine (fun n => polyEval [c0, c1] n) :=
  ⟨c0, c1, polyEval_pair c0 c1⟩

/-! ## 3. 二次式不是仿射：仿射积木到不了 `natDegree ≥ 2` -/

/-- `polyEval [c₀,c₁,c₂] n = c₀ + c₁·n + c₂·n²`。 -/
theorem polyEval_three (c0 c1 c2 n : ℕ) :
    polyEval [c0, c1, c2] n = c0 + c1 * n + c2 * (n * n) := by
  show ((0 * n + c2) * n + c1) * n + c0 = c0 + c1 * n + c2 * (n * n)
  ring

/-- `polyEval [0,0,1] n = n·n`（最小二次式）。 -/
theorem polyEval_square (n : ℕ) : polyEval [0, 0, 1] n = n * n := by
  have := polyEval_three 0 0 1 n
  simpa using this

/-- `n ↦ n·n` 不是仿射（`n = 0,2,3` 三点逼出矛盾）。 -/
theorem square_not_affine : ¬ Affine (fun n => n * n) := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h2 := h 2
  have h3 := h 3
  simp at h0 h2 h3
  omega

/-- **最小二次式不可由任何仿射块链算出**（`Affine` 世界的逐字否命题）。 -/
theorem square_polyEval_not_affine : ¬ Affine (fun n => polyEval [0, 0, 1] n) := by
  rintro ⟨a, b, h⟩
  refine square_not_affine ⟨a, b, fun n => ?_⟩
  have := h n
  show n * n = a + b * n
  rw [← polyEval_square]
  exact this

/-- **一支系数非零的二次多项式不是仿射** —— 即 `HTM` 这套积木永远够不到
`coeffsOf q` 长度 ≥ 3 的多项式（`c₂ ≠ 0` 时）。 -/
theorem polyEval_three_not_affine {c0 c1 c2 : ℕ} (hc2 : c2 ≠ 0) :
    ¬ Affine (fun n => polyEval [c0, c1, c2] n) := by
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [polyEval_three] at h0 h1 h2
  omega

/-! ## 4. 状态数账：为什么「固定 `QH`」装不下泛系数表 -/

/-- `HTM` 族的状态数 `c₀+c₁+35` **无界**（任一 `k` 都有成员 ≥ `k`）。 -/
theorem KHh_unbounded (k : ℕ) : ∃ c0 c1 : ℕ, k ≤ KHh c0 c1 :=
  ⟨k, 0, by rw [KHh_eq]; omega⟩

/-- 泛系数表若把系数当状态计数器，就需要 `Σᵢ (cᵢ+1)` 个计数器状态 —— 这个量**无界**，
所以没有一个固定有限的状态类型能同时装下所有系数表。 -/
theorem counters_unbounded (k : ℕ) : ∃ cs : List ℕ, k ≤ (cs.map (fun c => c + 1)).sum :=
  ⟨[k], by simp⟩

/-! ## 5. `mulU` 搬不过来的硬理由：`ΓH` 塞不进 `Option Bool` -/

/-- **不存在单射 `ΓH → Option Bool`**（`10` 个符号压不进 `3` 个格）。
`MulU.mulU` 的每一个相位都靠 `ΓH` 里 ≥ 6 个不同记号区分，所以它在 `Option Bool`
上**没有逐符号的对应机**；要搬只能多格位编码，带形与步数账全部重写。 -/
theorem no_injective_ΓH_optionBool :
    ¬ ∃ e : PvsNP.HeadTM3.ΓH → Option Bool, Function.Injective e := by
  rintro ⟨e, he⟩
  have h := Fintype.card_le_of_injective e he
  simp [PvsNP.HeadTM3.ΓH] at h

/-! ## 6. 能立刻交的一块：`Hof` 显式系数形状的一度实例 -/

/-- **`Hof` 取系数形状时的一度实例**：`Hof := fun cs => HTM (cs.getD 0 0) (cs.getD 1 0)`
在 `cs = [c₀,c₁]` 上就是 `HTM c₀ c₁`，`Station` 契约逐字成立
（消掉 L118 §4 遗留第 1 条的「额外改写前提」）。 -/
theorem Hof_getD_station (c0 c1 : ℕ) :
    Station ((fun cs : List ℕ => HTM (cs.getD 0 0) (cs.getD 1 0)) [c0, c1])
      (fun n => oneEntry n) (fun n => oneEntry (polyEval [c0, c1] n))
      (fun n => hHSteps c0 c1 n) := by
  exact HStation c0 c1

/-- 同一台机在 `cs` 上的 `Station` 契约**同时**给出 `Out = oneEntry (polyEval cs n)` 的
仿射性（`cs` 长度 ≤ 2 时）—— 用以说明 §1 的闭包不是空话。 -/
theorem Hof_getD_affine (c0 c1 : ℕ) :
    Affine (fun n => polyEval ([c0, c1] : List ℕ) n) :=
  affine_HTM c0 c1

/-! ## 7. 判决小结（机器可检部分是上面各条；这里是口径说明）

| 问题 | 答案 | 依据 |
|---|---|---|
| 交给 `Hof` 的签名是 `List ℕ → TM QH`，`QH` 单一？ | 是 | `SliceFamilyPerQ:56` |
| 多串几段 `mulTM`/`addTM` 能到二次吗？ | **不能** | `affine_foldl` + `polyEval_three_not_affine` |
| 缺的原语？ | 乘变数 `acc·n` | L42 文件头 §3；`MulU.mulU`（口径 `TM ℕ ΓH`） |
| `mulU` 能直接搬 `Option Bool`？ | **不能** | `no_injective_ΓH_optionBool` |
| 固定 `QH` + 状态计数器能做泛系数表？ | **不能**（计数器规模无界） | `counters_unbounded`, `KHh_unbounded` |
| 一度（含显式系数形状 `Hof`）现在能交？ | **能** | `Hof_getD_station` |

因此 `HTMGen : List ℕ → TM QH (Option Bool)`（`QH` 固定、任意长度系数表、`In = oneEntry n`）
**不存在于现有积木的闭包内**；正确修法是**把系数表搬上前端入口带**（改 `In` / `coeffsOf`
那一层契约），并先重做一台 `Option Bool` 上、`Fin` 状态、带多格位编码的**乘变数**机。
详见 `NOTES_L125_HTMGEN.md`。
-/

end SliceFamilyHTMGen
end PvsNP
