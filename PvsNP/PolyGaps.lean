import PvsNP.PolySteps
import PvsNP.EnumTable

/-!
# G1：规模参数 ↔ 输入长度（`PolyGaps`）

`PolySteps` 把六段步数证成了多项式，但每一条都以「规模量本身是多项式」为前提
（`hW : PolyStep W`、`hL : PolyStep (|A|)`、`hm : PolyStep m` …）。本文件回答
「这些前提能不能变成定理」，结论是**分三档**，三档都在这里落成定理：

| 档 | 参数 | 本文件的结论 | 依据 |
|---|---|---|---|
| **A** | `m`（候选长度）、`s.k`、`s.m`、`W := max k m + 1` | `≤ |x|`（即 `≤ |x| + 1` 线性） | 输入编码本身（一元段 / 表段）的长度账 |
| **B** | `q`、`a`、`v`（状态号 / 格值） | 被 `W` 压住 ⇒ `≤ |x|` | `stepA_run_aux` 的四条几何前提 |
| **C** | `k`（抄写源长）、`npad`、`u`、`pad2`、`kk` | **无界**（`∀ N, ∃ k, N ≤ stepAsteps …`） | `stepAsteps_unbounded`，机器检查的反证 |

## 必须先说清的三件事（比定理重要）

1. **`W` 在仓库里没有定义。** `CfgCodec.encCellW W v` 的 `W` 是**调用方传进来的自由参数**
   （只要求 `v + 2 ≤ W`，见 `encCellW_length`）。本文件给出唯一自然的选择
   `W := max s.k s.m + 1`（**最小合法格宽**，`s.k`/`s.m` 是被模拟机器的状态数/符号数），
   并证明它 `≤ |x| + 1`。**这一步是「补定义」，不是「发现已有定理」。**
2. **`StepA` 的 `A` 不是 `tableList s`。** 两个东西名字像、类型不同：
   `tableList s : List (ℕ × ℕ × ℕ)` 是**转移表**（在输入带上，`|tableList s| = s.k · s.m`）；
   `StepA.stepAsteps` 的 `A : List (ℕ × Bool)` 是**被模拟配置的格区**（运行时对象，
   `encCfgW W q (A ++ (a,true) :: …)` 里的那一串）。所以「`|A|` ≤ `|x|`」**不成立**，
   也不能由输入长度推出：`|A|` 是被模拟机器**跑起来之后**占的格数（G5 / 路线 B 的 `S`）。
3. **`k`、`npad`、`u`、`pad2`、`kk` 是段长，仓库里既无定义也无约束**：
   `stepAIn W q k a v A L R6` 的 `L`、`R6` 是任意表串，`k` 只是「源段 `o^(k+1)` 的长度」。
   下面 `stepAsteps_unbounded` 把「无约束 ⇒ 步数无界」钉死。**在给出布局定义之前，
   G1 不可能收口**；这不是措辞问题，是上面这条定理的直接推论。

判据：零 sorry / 零 admit，公理只有 propext / Classical.choice / Quot.sound。
-/

namespace PvsNP
namespace G1

open PvsNP (PolyStep)

/-! ## 0. 输入层面的多项式：`StepsOnInput` / `BoundedByInput`

`PolyStep` 是 `ℕ → ℕ` 的；步数是 `List Bool → ℕ` 的（`x` 是**输入带**，不只是长度）。
两个概念用一个「支配函数」接起来：`f x ≤ g x.length`，`g` 是多项式。 -/

/-- 输入层面的多项式界：`C · (|x| + 1)^D`。 -/
def StepsOnInput (f : List Bool → ℕ) : Prop := ∃ C D : ℕ, ∀ x, f x ≤ C * (x.length + 1) ^ D

/-- `f` 被一个**只依赖输入长度**的多项式支配。 -/
def BoundedByInput (f : List Bool → ℕ) : Prop :=
  ∃ g : ℕ → ℕ, PolyStep g ∧ ∀ x, f x ≤ g x.length

theorem stepsOnInput_of_boundedByInput {f : List Bool → ℕ} (h : BoundedByInput f) :
    StepsOnInput f := by
  obtain ⟨g, ⟨C, D, hg⟩, hf⟩ := h
  exact ⟨C, D, fun x => le_trans (hf x) (hg x.length)⟩

/-- 长度账的直接入口：`f x ≤ |x| + c` ⇒ 多项式。 -/
theorem boundedByInput_of_le_len {f : List Bool → ℕ} (c : ℕ)
    (h : ∀ x, f x ≤ x.length + c) : BoundedByInput f := by
  refine ⟨fun n => n + c, ?_, h⟩
  simpa using PolyStep.add (PolyStep.id) (PolyStep.const c)

namespace BoundedByInput

theorem const (c : ℕ) : BoundedByInput (fun _ => c) :=
  ⟨fun _ => c, PolyStep.const c, fun _ => le_rfl⟩

theorem len : BoundedByInput (fun x => x.length) :=
  ⟨fun n => n, PolyStep.id, fun _ => le_rfl⟩

theorem mono {f g : List Bool → ℕ} (hg : BoundedByInput g) (h : ∀ x, f x ≤ g x) :
    BoundedByInput f := by
  obtain ⟨g', hg', hle⟩ := hg
  exact ⟨g', hg', fun x => le_trans (h x) (hle x)⟩

theorem add {f g : List Bool → ℕ} (hf : BoundedByInput f) (hg : BoundedByInput g) :
    BoundedByInput (fun x => f x + g x) := by
  obtain ⟨gf, hpf, hlef⟩ := hf
  obtain ⟨gg, hpg, hleg⟩ := hg
  exact ⟨fun n => gf n + gg n, PolyStep.add hpf hpg, fun x =>
    Nat.add_le_add (hlef x) (hleg x)⟩

theorem mul {f g : List Bool → ℕ} (hf : BoundedByInput f) (hg : BoundedByInput g) :
    BoundedByInput (fun x => f x * g x) := by
  obtain ⟨gf, hpf, hlef⟩ := hf
  obtain ⟨gg, hpg, hleg⟩ := hg
  exact ⟨fun n => gf n * gg n, PolyStep.mul hpf hpg, fun x =>
    Nat.mul_le_mul (hlef x) (hleg x)⟩

theorem of_le_len_add (c : ℕ) {f : List Bool → ℕ} (h : ∀ x, f x ≤ x.length + c) :
    BoundedByInput f := boundedByInput_of_le_len c h

end BoundedByInput

theorem stepsOnInput_add {f g : List Bool → ℕ} (hf : StepsOnInput f) (hg : StepsOnInput g) :
    StepsOnInput (fun x => f x + g x) := by
  obtain ⟨C1, D1, h1⟩ := hf
  obtain ⟨C2, D2, h2⟩ := hg
  refine ⟨C1 + C2, max D1 D2, fun x => ?_⟩
  have hx : 1 ≤ x.length + 1 := by omega
  have hp1 : (x.length + 1) ^ D1 ≤ (x.length + 1) ^ max D1 D2 :=
    Nat.pow_le_pow_right hx (le_max_left _ _)
  have hp2 : (x.length + 1) ^ D2 ≤ (x.length + 1) ^ max D1 D2 :=
    Nat.pow_le_pow_right hx (le_max_right _ _)
  have e1 : C1 * (x.length + 1) ^ D1 ≤ C1 * (x.length + 1) ^ max D1 D2 :=
    Nat.mul_le_mul_left _ hp1
  have e2 : C2 * (x.length + 1) ^ D2 ≤ C2 * (x.length + 1) ^ max D1 D2 :=
    Nat.mul_le_mul_left _ hp2
  calc f x + g x ≤ C1 * (x.length + 1) ^ D1 + C2 * (x.length + 1) ^ D2 :=
        Nat.add_le_add (h1 x) (h2 x)
    _ ≤ C1 * (x.length + 1) ^ max D1 D2 + C2 * (x.length + 1) ^ max D1 D2 :=
        Nat.add_le_add e1 e2
    _ = (C1 + C2) * (x.length + 1) ^ max D1 D2 := by ring

theorem stepsOnInput_mul {f g : List Bool → ℕ} (hf : StepsOnInput f) (hg : StepsOnInput g) :
    StepsOnInput (fun x => f x * g x) := by
  obtain ⟨C1, D1, h1⟩ := hf
  obtain ⟨C2, D2, h2⟩ := hg
  refine ⟨C1 * C2, D1 + D2, fun x => ?_⟩
  calc f x * g x ≤ (C1 * (x.length + 1) ^ D1) * (C2 * (x.length + 1) ^ D2) :=
        Nat.mul_le_mul (h1 x) (h2 x)
    _ = (C1 * C2) * (x.length + 1) ^ (D1 + D2) := by ring

theorem stepsOnInput_mono {f g : List Bool → ℕ} (hg : StepsOnInput g) (h : ∀ x, f x ≤ g x) :
    StepsOnInput f := by
  obtain ⟨C, D, hCD⟩ := hg
  exact ⟨C, D, fun x => le_trans (h x) (hCD x)⟩

/-- **二次转移**：只要 `Nf` 是输入长度的多项式，`C·(Nf+1)²` 也是。
这是把 `PolyAssemble` 的 `*_le_quad` 从「参数的多项式」搬到「输入长度的多项式」的唯一工具。 -/
theorem stepsOnInput_quad {Nf : List Bool → ℕ} (C : ℕ) (hN : StepsOnInput Nf) :
    StepsOnInput (fun x => C * (Nf x + 1) * (Nf x + 1)) := by
  obtain ⟨C0, D0, h0⟩ := hN
  refine ⟨C * (C0 + 1) ^ 2, 2 * D0, fun x => ?_⟩
  have hx : 1 ≤ x.length + 1 := by omega
  have hp : 1 ≤ (x.length + 1) ^ D0 := Nat.one_le_pow _ _ hx
  have hNx : Nf x + 1 ≤ (C0 + 1) * (x.length + 1) ^ D0 := by
    have h1 : Nf x + 1 ≤ C0 * (x.length + 1) ^ D0 + 1 := Nat.add_le_add_right (h0 x) 1
    have h2 : C0 * (x.length + 1) ^ D0 + 1 ≤ C0 * (x.length + 1) ^ D0 + (x.length + 1) ^ D0 :=
      Nat.add_le_add_left hp _
    have h3 : C0 * (x.length + 1) ^ D0 + (x.length + 1) ^ D0
        = (C0 + 1) * (x.length + 1) ^ D0 := by ring
    omega
  have hsq : (Nf x + 1) * (Nf x + 1)
      ≤ ((C0 + 1) * (x.length + 1) ^ D0) * ((C0 + 1) * (x.length + 1) ^ D0) :=
    Nat.mul_le_mul hNx hNx
  have hrhs : ((C0 + 1) * (x.length + 1) ^ D0) * ((C0 + 1) * (x.length + 1) ^ D0)
      = (C0 + 1) ^ 2 * (x.length + 1) ^ (2 * D0) := by
    rw [show 2 * D0 = D0 + D0 by omega, pow_add]
    ring
  calc C * (Nf x + 1) * (Nf x + 1) = C * ((Nf x + 1) * (Nf x + 1)) := by ring
    _ ≤ C * (((C0 + 1) * (x.length + 1) ^ D0) * ((C0 + 1) * (x.length + 1) ^ D0)) :=
        Nat.mul_le_mul_left _ hsq
    _ = C * ((C0 + 1) ^ 2 * (x.length + 1) ^ (2 * D0)) := by rw [hrhs]
    _ = (C * (C0 + 1) ^ 2) * (x.length + 1) ^ (2 * D0) := by ring

/-! ## 1. 通用工具：一串值的最小合法格宽

`CfgCodec` 要求 `v + 2 ≤ W` 对每个要写的值成立；最小的那个 `W` 就是 `2 + max`。 -/

/-- 一串值的最小合法格宽：`2 + max`。 -/
def cellW (xs : List ℕ) : ℕ := 2 + xs.foldr (fun x acc => max x acc) 0

/-- 每个元素都 ≤ `foldr max 0`。 -/
theorem le_foldr_max : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs →
    x ≤ xs.foldr (fun a b => max a b) 0
  | [], x, hx => by simp at hx
  | a :: t, x, hx => by
    have hrec : x ≤ t.foldr (fun a b => max a b) 0 ∨ x = a := by
      rcases List.mem_cons.1 hx with h | h
      · exact Or.inr h
      · exact Or.inl (le_foldr_max t x h)
    rcases hrec with h | hax
    · show x ≤ max a (t.foldr (fun a b => max a b) 0)
      exact le_trans h (le_max_right _ _)
    · rw [hax]
      show a ≤ max a (t.foldr (fun a b => max a b) 0)
      exact le_max_left _ _

/-- **格宽合法性**：`cellW` 压得住每个要写的值（`v + 2 ≤ W`）。 -/
theorem cellW_ge {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x + 2 ≤ cellW xs := by
  have := le_foldr_max xs x hx
  unfold cellW
  omega

/-- `foldr max 0 ≤ sum`。 -/
theorem foldr_max_le_sum (xs : List ℕ) :
    xs.foldr (fun a b => max a b) 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have h1 : a ≤ a + t.sum := Nat.le_add_right a t.sum
    have h2 : max a (t.foldr (fun a b => max a b) 0) ≤ a + t.sum :=
      Nat.max_le.2 ⟨h1, le_trans ih (Nat.le_add_left _ _)⟩
    simpa using h2

/-- **格宽的线性账（通用版）**：`cellW xs ≤ 2 + |encNats xs|`（每项在带上占 `x + 1` 位）。 -/
theorem cellW_le_encNats (xs : List ℕ) : cellW xs ≤ 2 + (CodeBits.encNats xs).length := by
  have h := foldr_max_le_sum xs
  rw [EnumLoop.encNats_length]
  unfold cellW
  omega

/-- 表里任何一个值 ≤ 表段长度（`encNats` 是 `x + 1` 位一元）。 -/
theorem le_encNats_length {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ (CodeBits.encNats l).length := by
  have h1 := le_foldr_max l x hx
  have h2 := foldr_max_le_sum l
  rw [EnumLoop.encNats_length]
  omega

/-! ## 2. A 档：输入里真有的量

输入 `x = encInput m tab y` 的三段是**一元位**，长度账直接给上界：
`m ≤ |x|`、表段每一项 `≤ |x|`、`|tableList s| = s.k·s.m ≤ |x|`。 -/

/-- **G1-A1（候选长度 ≤ 输入长度）**：`m` 就是输入头上那段一元位。 -/
theorem candLen_le_input (m : ℕ) (tab y : List Bool) :
    m ≤ (EnumLoop.encInput m tab y).length := by
  rw [EnumLoop.encInput_length]; omega

/-- **G1-A2（转移表的行数 ≤ 输入长度）**：`|tableList s| = k·m ≤ 表段长度`。 -/
theorem tableRows_le_input (s : SpaceDecider) (m : ℕ) (y : List Bool) :
    (tableList s).length ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length := by
  have h1 : (tableList s).length = s.k * s.m := tableList_length s
  have h2 : s.k * s.m ≤ (EnumLoop.tabBits s).length := by
    have h3 : (EnumLoop.tabBits s).length
        = (tableFlat s).sum + 3 * (s.k * s.m) := EnumLoop.tabBits_length s
    omega
  have h4 : (EnumLoop.tabBits s).length
      ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length := by
    rw [EnumLoop.encInput_length]; omega
  omega

/-- **G1-A3（状态数、符号数 ≤ 输入长度）**：`k, m ≤ 3·k·m ≤ 表段长度`。
需要 `1 ≤ k`、`1 ≤ m`（真机器；`k = 0` 或 `m = 0` 的机器不读任何东西，退化情形见文档）。 -/
theorem stateSym_le_input (s : SpaceDecider) (m : ℕ) (y : List Bool)
    (sk : 1 ≤ s.k) (sm : 1 ≤ s.m) :
    s.k ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length
      ∧ s.m ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length := by
  have h3 : (EnumLoop.tabBits s).length
      = (tableFlat s).sum + 3 * (s.k * s.m) := EnumLoop.tabBits_length s
  have h4 : (EnumLoop.tabBits s).length
      ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length := by
    rw [EnumLoop.encInput_length]; omega
  have hk3 : s.k ≤ 3 * (s.k * s.m) := by
    have h : s.k * 1 ≤ s.k * (3 * s.m) := Nat.mul_le_mul_left _ (by omega)
    have e : s.k * (3 * s.m) = 3 * (s.k * s.m) := by ring
    omega
  have hm3 : s.m ≤ 3 * (s.k * s.m) := by
    have h : s.m * 1 ≤ s.m * (3 * s.k) := Nat.mul_le_mul_left _ (by omega)
    have e : s.m * (3 * s.k) = 3 * (s.k * s.m) := by ring
    omega
  exact ⟨by omega, by omega⟩

/-- **G1-A4（最小合法格宽 `W := max k m + 1` 是输入长度的线性函数）**。 -/
theorem cfgWidth_le_input (s : SpaceDecider) (m : ℕ) (y : List Bool)
    (sk : 1 ≤ s.k) (sm : 1 ≤ s.m) :
    max s.k s.m + 1 ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1 := by
  obtain ⟨h1, h2⟩ := stateSym_le_input s m y sk sm
  omega

/-! ## 3. B 档：`q`、`a`、`v` 被几何前提压住（不是「已证多项式」，是「已证有上界」） -/

/-- `stepA_run_aux` 的四条几何前提 ⇒ 状态号与格值都 ≤ 格宽。 -/
theorem qav_le_width {W q a v : ℕ}
    (hq : q + 2 ≤ W) (ha : a + 2 = W) (hv : v + 2 ≤ W) :
    q ≤ W ∧ a ≤ W ∧ v ≤ W := by
  omega

/-! ## 4. C 档：无约束的段长 ⇒ 步数无界（机器检查的反证）

先说清两个不同的情形（这决定了 C 档到底指谁）：

* `stepAsteps` 的 `k`：**几何前提 `k + 2 ≤ W - 1`（`stepA_run_aux` 要的）把 `k` 压住了**
  ⇒ 真跑起来的每一趟里 `k ≤ W - 3`。所以 `k` 不是自由的；它缺的是「布局真的长这样」的证明
  （布局定义），不是长度界。
* `tail3steps` 的 `npad`、`u`：`tail3_run` 的**唯一**前提是 `kk + 2 ≤ pad2`，`npad`/`u`
  **一个前提都没有**，而 `tail3steps` 的公式是 `(npad + u + 3) + …`。**这两个是真自由的。**

下面两条定理把「无界」钉死：`stepAsteps` 在 `k` 上无界（说明几何前提是必要的、
不能省），`tail3steps` 在 `npad` 上无界（说明 C 档不是措辞问题）。 -/

theorem stepAsteps_mono_k (W q a v : ℕ) (A : List (ℕ × Bool)) {k k' : ℕ} (h : k ≤ k') :
    StepA.stepAsteps W q k a v A ≤ StepA.stepAsteps W q k' a v A := by
  have h1 : k + 1 ≤ k' + 1 := by omega
  have h2 : 2 * k ≤ 2 * k' := by omega
  have hm : (k + 1) * (2 * (W - 1) + 8) ≤ (k' + 1) * (2 * (W - 1) + 8) :=
    Nat.mul_le_mul_right _ h1
  unfold StepA.stepAsteps
  omega

/-- **C 档（`k`）**：`stepAsteps` 在 `k` 上无界。取 `k := N` 即可 ——
即「几何前提 `k + 2 ≤ W - 1` 是必需的」，不能省。 -/
theorem stepAsteps_unbounded (W q a v : ℕ) (A : List (ℕ × Bool)) :
    ∀ N, ∃ k, N ≤ StepA.stepAsteps W q k a v A := by
  intro N
  refine ⟨N, ?_⟩
  have h8 : 8 ≤ 2 * (W - 1) + 8 := by omega
  have hbig : (N + 1) * 8 ≤ (N + 1) * (2 * (W - 1) + 8) := Nat.mul_le_mul_left _ h8
  have hsmall : N ≤ (N + 1) * 8 := by omega
  unfold StepA.stepAsteps
  omega

/-- **C 档（`npad`）**：`tail3steps` 在 `npad` 上无界 —— 而 `tail3_run` 对 `npad` 没有前提。
这就是「不给布局定义，G1 收不了口」的机器检查版。 -/
theorem tail3steps_unbounded (u pad2 kk : ℕ) :
    ∀ N, ∃ npad, N ≤ StepB.tail3steps npad u pad2 kk := by
  intro N
  refine ⟨N, ?_⟩
  unfold StepB.tail3steps
  omega

/-! ## 4'. 格宽的定义（仓库里缺的那一条，这里补上）

`CfgCodec` 的 `W` 一直是调用方传的自由参数；`SpaceDecider` 里也没存它。这里给一个
**从机器自己算出来**的显式定义（最小合法值）：

* 格值可以是状态号（`< k`）或符号号（`< m`）；
* 方向码是 `0/1/2`，占 `+2`，所以下界还有 `4`；

⇒ `cfgW s = max (max s.k s.m) 4 + 1`。它只依赖 `s`（也就只依赖输入：`s` 是从输入带上
解出来的），且 `≤ |x| + 5`。**注意：这是一个新增的定义，不是在仓库里找到的定理。** -/

/-- 方向码 ≤ 2。 -/
theorem dirCode_le_two (c : Dir) : dirCode c ≤ 2 := by
  cases c <;> simp [dirCode]

/-- **格宽（补上的定义）**：最小合法格宽。 -/
def cfgW (s : SpaceDecider) : ℕ := max (max s.k s.m) 4 + 1

/-- 状态号写得进去：`q + 2 ≤ cfgW s`。 -/
theorem cfgW_state (s : SpaceDecider) (q : ℕ) (hq : q < s.k) : q + 2 ≤ cfgW s := by
  unfold cfgW; omega

/-- 符号号写得进去：`m + 2 ≤ cfgW s`。 -/
theorem cfgW_sym (s : SpaceDecider) (v : ℕ) (hv : v < s.m) : v + 2 ≤ cfgW s := by
  unfold cfgW; omega

/-- 方向码写得进去：`dirCode c + 2 ≤ cfgW s`。 -/
theorem cfgW_dir (s : SpaceDecider) (c : Dir) : dirCode c + 2 ≤ cfgW s := by
  have := dirCode_le_two c; unfold cfgW; omega

/-- **G1-A4'（格宽 ≤ 输入长度 + 5）**。 -/
theorem cfgW_le_input (s : SpaceDecider) (m : ℕ) (y : List Bool)
    (sk : 1 ≤ s.k) (sm : 1 ≤ s.m) :
    cfgW s ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 5 := by
  have h := stateSym_le_input s m y sk sm
  unfold cfgW
  omega

/-! ## 5. 收口：G1 能变成定理的部分

三条：

1. `stepA_steps_le_input`：格宽取最小合法值 `max k m + 1`（A 档，已证 `≤ |x|+1`），
   格数 `|A|` 作为**显式前提** `≤ |x|`（这就是缺的那条布局定理），阶段 1–6 的步数就
   `≤ 800·(|x|+1)²` —— **无条件常量，没有任何 `PolyStep` 假设**。
   `k` 不用单独假设：几何前提 `k + 2 ≤ W - 1` 已经把它压住了。
2. `perRound_stepsOnInput`：每趟（`oneStepSteps + 1 + tail3steps`）在「各规模量都是输入长度
   的多项式」下是输入长度的多项式（`D = 2·D_N`），把 `PolySteps.perRoundSteps_polyStep`
   的假设逐条换成输入层。
3. `enumTotal_stepsOnInput`：`init + rounds·perRound + tail` 同形（`+`/`*` 封闭）。
   但**`rounds = 2^m` 时它不是多项式**（`PolyAssemble.not_polyStep_enum_loop`）——
   所以这条只能给「按趟数线性」的口径，不能给整趟。 -/

/-- **G1 收口（阶段 1–6，核心不等式）**：只看 `n` 与格宽 `W`。
几何四条 + `W ≤ n+1` + 格数 `≤ n` ⇒ 步数 `≤ 800·(n+1)²`。 -/
theorem stepA_steps_le_of_len (n W q k a v : ℕ) (A : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (ha : a + 2 = W)
    (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hWn : W ≤ n + 1) (hAn : A.length ≤ n) :
    StepA.stepAsteps W q k a v A ≤ 800 * (n + 1) ^ 2 := by
  have hquad := stepAsteps_le_quad W q k a v A (4 * (n + 1))
    hq ha hv hk (by omega) (by omega)
  have hle : 4 * (n + 1) + 1 ≤ 5 * (n + 1) := by omega
  have hsq : (4 * (n + 1) + 1) * (4 * (n + 1) + 1)
      ≤ (5 * (n + 1)) * (5 * (n + 1)) := Nat.mul_le_mul hle hle
  have h1 : 8 * (4 * (n + 1) + 1) * (4 * (n + 1) + 1)
      ≤ 8 * (5 * (n + 1)) * (5 * (n + 1)) := by
    rw [show 8 * (4 * (n + 1) + 1) * (4 * (n + 1) + 1)
          = 8 * ((4 * (n + 1) + 1) * (4 * (n + 1) + 1)) from by ring,
        show 8 * (5 * (n + 1)) * (5 * (n + 1))
          = 8 * ((5 * (n + 1)) * (5 * (n + 1))) from by ring]
    exact Nat.mul_le_mul_left 8 hsq
  have h2 : 8 * (5 * (n + 1)) * (5 * (n + 1)) ≤ 800 * (n + 1) ^ 2 := by
    rw [pow_two]
    rw [show 8 * (5 * (n + 1)) * (5 * (n + 1)) = 200 * ((n + 1) * (n + 1)) from by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  exact le_trans hquad (le_trans h1 h2)

/-- **G1 收口（阶段 1–6，输入层）**：把 `n` 换成真输入长度。格宽、状态数、符号数都是
**输入的函数**（`max s.k s.m + 1 ≤ |x| + 1`，已证），剩下的唯一外部前提是 `|A| ≤ |x|`。 -/
theorem stepA_steps_le_input (s : SpaceDecider) (m : ℕ) (y : List Bool)
    (sk : 1 ≤ s.k) (sm : 1 ≤ s.m)
    (q k a v : ℕ) (A : List (ℕ × Bool))
    (hq : q + 2 ≤ max s.k s.m + 1) (ha : a + 2 = max s.k s.m + 1)
    (hv : v + 2 ≤ max s.k s.m + 1) (hk : k + 2 ≤ max s.k s.m + 1 - 1)
    (hAn : A.length ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length) :
    StepA.stepAsteps (max s.k s.m + 1) q k a v A
      ≤ 800 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1) ^ 2 := by
  have hWn : max s.k s.m + 1 ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1 := by
    have := stateSym_le_input s m y sk sm
    omega
  exact stepA_steps_le_of_len _ (max s.k s.m + 1) q k a v A hq ha hv hk hWn hAn

/-- **G1 收口（阶段 1–6，格宽用 `cfgW` 这个真定义）**：唯一外部前提是 `|A| ≤ |x|`
（被模拟机器跑起来占的格数）——那就是 G5 / 路线 B 的 `S`，**不是输入长度的函数**。 -/
theorem stepA_steps_le_input_cfgW (s : SpaceDecider) (m : ℕ) (y : List Bool)
    (sk : 1 ≤ s.k) (sm : 1 ≤ s.m)
    (q k a v : ℕ) (A : List (ℕ × Bool))
    (hq : q + 2 ≤ cfgW s) (ha : a + 2 = cfgW s)
    (hv : v + 2 ≤ cfgW s) (hk : k + 2 ≤ cfgW s - 1)
    (hAn : A.length ≤ (EnumLoop.encInput m (EnumLoop.tabBits s) y).length) :
    StepA.stepAsteps (cfgW s) q k a v A
      ≤ 20000 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1) ^ 2 := by
  have hW5 := cfgW_le_input s m y sk sm
  have h1 : StepA.stepAsteps (cfgW s) q k a v A
      ≤ 800 * (((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 4) + 1) ^ 2 :=
    stepA_steps_le_of_len _ (cfgW s) q k a v A hq ha hv hk (by omega) (by omega)
  have hle : (EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 5
      ≤ 5 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1) := by omega
  have h2 : 800 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 5) ^ 2
      ≤ 20000 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1) ^ 2 := by
    have hx := hle
    have hp : ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 5) ^ 2
        ≤ (5 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1)) ^ 2 :=
      Nat.pow_le_pow_left hx 2
    have hm : 800 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 5) ^ 2
        ≤ 800 * (5 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1)) ^ 2 :=
      Nat.mul_le_mul_left _ hp
    have e : 800 * (5 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1)) ^ 2
        = 20000 * ((EnumLoop.encInput m (EnumLoop.tabBits s) y).length + 1) ^ 2 := by ring
    rw [e] at hm
    exact hm
  exact le_trans h1 h2

/-- **G1 收口（每趟，输入层面）**：`oneStepSteps + 1 + tail3steps` 在
「每个规模量都是输入长度的多项式」下是输入长度的多项式。 -/
theorem perRound_stepsOnInput
    (W q m k a v npad u pad2 kk : List Bool → ℕ) (Af : List Bool → List (ℕ × Bool))
    (hW : StepsOnInput W) (_hq : StepsOnInput q) (hm : StepsOnInput m)
    (hk : StepsOnInput k) (ha : StepsOnInput a) (hv : StepsOnInput v)
    (hL : StepsOnInput (fun x => (Af x).length))
    (hnp : StepsOnInput npad) (hu : StepsOnInput u) (hp2 : StepsOnInput pad2)
    (hkk : StepsOnInput kk)
    (hqW : ∀ x, q x + 2 ≤ W x) (haW : ∀ x, a x + 2 = W x)
    (hvW : ∀ x, v x + 2 ≤ W x) (hkW : ∀ x, k x + 2 ≤ W x - 1) :
    StepsOnInput (fun x => StepB.oneStepSteps (W x) (q x) (m x) (k x) (a x) (v x) (Af x)
      + 1 + StepB.tail3steps (npad x) (u x) (pad2 x) (kk x)) := by
  have h3 : StepsOnInput (fun _ : List Bool => 3) := ⟨3, 0, fun _ => by simp⟩
  have hN : StepsOnInput (fun x => W x + k x + a x + v x + (Af x).length + 3) :=
    stepsOnInput_add
      (stepsOnInput_add (stepsOnInput_add (stepsOnInput_add (stepsOnInput_add hW hk) ha) hv) hL) h3
  have hNm : StepsOnInput (fun x => W x + k x + a x + v x + (Af x).length + 3 + m x) :=
    stepsOnInput_add hN hm
  have hone : StepsOnInput (fun x =>
      StepB.oneStepSteps (W x) (q x) (m x) (k x) (a x) (v x) (Af x)) :=
    stepsOnInput_mono (stepsOnInput_quad 24 hNm) (fun x =>
      oneStepSteps_le_quad (W x) (q x) (m x) (k x) (a x) (v x) (Af x)
        (W x + k x + a x + v x + (Af x).length + 3 + m x)
        (hqW x) (haW x) (hvW x) (hkW x) (by omega) (by omega) (by omega))
  have hT : StepsOnInput (fun x => npad x + u x + pad2 x + kk x + 3) :=
    stepsOnInput_add (stepsOnInput_add (stepsOnInput_add (stepsOnInput_add hnp hu) hp2) hkk)
      ⟨3, 0, fun _ => by simp⟩
  have htail : StepsOnInput (fun x => StepB.tail3steps (npad x) (u x) (pad2 x) (kk x)) :=
    stepsOnInput_mono (stepsOnInput_quad 10 hT) (fun x =>
      tail3steps_le_quad (npad x) (u x) (pad2 x) (kk x) (npad x + u x + pad2 x + kk x + 3)
        (by omega) (by omega) (by omega) (by omega) (by omega))
  exact stepsOnInput_add (stepsOnInput_add hone ⟨1, 0, fun _ => by simp⟩) htail

/-- **G1 收口（整趟口径）**：`init + rounds·perRound + tail`。
注意 `rounds` 必须是多项式 —— 真实枚举是 `rounds = 2^m`，**这条前提不成立**
（`PolyAssemble.not_polyStep_enum_loop`），所以下面的条件是必要条件，不是可填的。 -/
theorem enumTotal_stepsOnInput (init perRound rounds tail : List Bool → ℕ)
    (hi : StepsOnInput init) (hp : StepsOnInput perRound) (hr : StepsOnInput rounds)
    (ht : StepsOnInput tail) :
    StepsOnInput (fun x => init x + rounds x * perRound x + tail x) :=
  stepsOnInput_add (stepsOnInput_add hi (stepsOnInput_mul hr hp)) ht

end G1
end PvsNP
