import PvsNP.PolyGaps
import PvsNP.StepBFree

/-!
# T9 收口最后一块：工作带布局（`PolyLayout`）

`NOTES_G1.md` 的结论是：`StepA` / `StepB` 的 run 定理全是「**给定**段长形状」的条件式，
而**给形状的调用方不存在**。于是 `k` / `npad` / `u` / `pad2` / `kk` 既无定义也无约束，
`tail3steps_unbounded`（`npad` 真自由）和 `stepAsteps_unbounded`（`k` 去掉几何前提就无界）
把「不给布局就收不了口」写成了机器检查的定理。

本文件补的正是**那条缺失的定义**：`Layout`（工作带各段段长 + 被模拟配置的格区）
与 `Legal`（布局物理合法性：格子宽够写、光标在格内、源段放得下）。
**关键点：`Legal` 把 `npad` / `u` / `pad2` / `kk` 全部压到 `≤ W`**，
所以那两个反例在合法布局上不再成立 —— 它们说的是「**任意**段长」，不是「**布局给**的段长」。

## 交付

1. `Layout` + `Legal`（定义，可计算字段，无 `∃`）。
2. **五条长度账**（`|A|` / `npad` / `u` / `pad2` / `kk`），外加 `W` / `k` / `m` / `q` / `a` / `v`：
   全部对**任何合法布局**成立，形如 `· ≤ W`；再把 `W ≤ n+1` 代进去就得到线性账。
3. 规范实例 `canon s S`（每个段长钉在几何上限，格区 `S` 个空格）与 `canon_legal`：
   **合法布局非空**，不是空谈。
4. 收口：`perRound_steps_le_of_legal`（任何合法布局，步数 `≤ 600(n+1)²`）与
   `perRound_stepsOnInput_of_space` / `perRound_stepsOnInput_canon`
   （把 `G1.perRound_stepsOnInput` 的十一条 `StepsOnInput` 前提全部**消掉**）。
5. 附带 `stepBsteps` 的二次账（StepB 侧段长同样是布局给的）。

## 口径（别哄）

* **`|A|` 不由输入决定**：它是被模拟机器跑起来占的格数（G5 的 `S`）。布局把它**分配**成
  `S` 格，所以 `|A| = S`；`S` 是多项式这件事是**外部前提**（`S x = |x|^d + d` 时自动成立，
  本文件证明 `stepsOnInput_pow_add`）。除 `|A|` 外，五条账**无条件**。
* 本文件**只做定义 + 长度账 + 步数账**。把布局接到真实输入带（表头 `TapeTable.layoutOf`
  + 工作区本文件）上的那个「铺带机」**仍然不存在**；`canon` 不是一条 `TM`。
* `Legal` 里的 `m + 2 ≤ W - 1`、`k + 2 ≤ W - 1` 是 `StepA`/`OneStep` 既有定理**逐字**要求的
  （`slotWriteS` / `stage 6 copyRun` 的前提），不是我加严的。

判据：零 sorry / 零 admit，公理只有 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP
namespace Tape

open PvsNP (PolyStep)
open PvsNP.G1 (StepsOnInput)
open PvsNP.G1 (cfgW)

set_option autoImplicit false

/-! ## 1. 布局：一条可计算的定义

字段就是各段要的段长（全部是 `ℕ`，没有 `∃`），外加被模拟配置的格区 `A`。

* `W`：格宽（`CfgCodec.encCellW` 的 `W`）；
* `m q a v`：候选格值、状态号、头格值、下一格值（`oneStepSteps` / `stepA` 的五个参数）；
* `k`：抄写源段长度（阶段 6 `copyRun` / 阶段 7 `restore` 的 `o^(k+1)`）；
* `A`：被模拟配置已占的格区（`List (ℕ × Bool)`，`false` = 已写满的格）；
* `npad u pad2 kk`：阶段 9▸10▸11 的四个段长；
* `pad1 k1 k2 k3`：阶段 8 `carry3` 的三个搬运段与目标格宽。 -/

structure Layout where
  W : ℕ
  m : ℕ
  q : ℕ
  a : ℕ
  v : ℕ
  k : ℕ
  A : List (ℕ × Bool)
  npad : ℕ
  u : ℕ
  pad2 : ℕ
  kk : ℕ
  pad1 : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ

/-! ## 2. 布局合法性：把自由的段长**钉死**

这十条就是「带上真的摆得下」的物理含义。**要紧的是最后四条**：光标在格内
（`npad + u + 1 ≤ W`）、下一格在格内（`pad2 + 1 ≤ W`）、源段放得进目标格
（`kk + 2 ≤ pad2`）、搬运段放得进目标格（`k1/k2/k3 + 2 ≤ pad1`）。
它们一起把 `npad` / `u` / `pad2` / `kk` 压到 `≤ W` —— 这正是
`tail3steps_unbounded` 缺的那条约束。 -/

structure Legal (L : Layout) : Prop where
  /-- 候选格值写得进（`slotWriteS` 的前提，逐字同 `oneStepSteps_le_quad`）。 -/
  mW : L.m + 2 ≤ L.W - 1
  /-- 状态号写得进。 -/
  qW : L.q + 2 ≤ L.W
  /-- 头格值写满格：`a + 2 = W`（`stepA` 的 `ha` 是等式）。 -/
  aW : L.a + 2 = L.W
  /-- 下一格值写得进。 -/
  vW : L.v + 2 ≤ L.W
  /-- 抄写源段写得进（阶段 6 的前提）。 -/
  kW : L.k + 2 ≤ L.W - 1
  /-- 格区每一格都写得进、且都已写满（`stepA_run` 的 `hA`）。 -/
  Acell : ∀ p ∈ L.A, p.1 + 2 ≤ L.W ∧ p.2 = false
  /-- **光标在格内**：本格 `w^npad o^(u+1)` 装得下。 -/
  headFits : L.npad + L.u + 1 ≤ L.W
  /-- **下一格在格内**：`w^pad2 s` 装得下。 -/
  nextFits : L.pad2 + 1 ≤ L.W
  /-- **源段放得进目标格**：`kk + 2 ≤ pad2`（`tail3_run` 的前提）。 -/
  srcFits : L.kk + 2 ≤ L.pad2
  /-- **搬运目标格在格内**：`w^pad1 s` 装得下（`tail8` 的形状）。 -/
  pad1W : L.pad1 + 1 ≤ L.W
  /-- **搬运段放得进目标格**（阶段 8 `carry3` 的三条前提）。 -/
  pad1fits : L.k1 + 2 ≤ L.pad1 ∧ L.k2 + 2 ≤ L.pad1 ∧ L.k3 + 2 ≤ L.pad1

/-! ## 3. 长度账（对**任何**合法布局）

把这些写成一串 `· ≤ W`；`W ≤ n+1` 一接就变线性账（`≤ |x| + 6`）。
**注意**：这不是「先假设段长小」，而是从 `Legal` 推出来的。 -/

namespace Legal

variable {L : Layout}

theorem m_le (h : Legal L) : L.m ≤ L.W := by have := h.mW; omega
theorem q_le (h : Legal L) : L.q ≤ L.W := by have := h.qW; omega
theorem a_le (h : Legal L) : L.a ≤ L.W := by have := h.aW; omega
theorem v_le (h : Legal L) : L.v ≤ L.W := by have := h.vW; omega
theorem k_le (h : Legal L) : L.k ≤ L.W := by have := h.kW; omega

/-- **账 1（`npad`）**：光标在格内 ⇒ `npad ≤ W`。 -/
theorem npad_le (h : Legal L) : L.npad ≤ L.W := by have := h.headFits; omega
/-- **账 2（`u`）**：同上 ⇒ `u ≤ W`。 -/
theorem u_le (h : Legal L) : L.u ≤ L.W := by have := h.headFits; omega
/-- **账 3（`pad2`）**：下一格在格内 ⇒ `pad2 ≤ W`。 -/
theorem pad2_le (h : Legal L) : L.pad2 ≤ L.W := by have := h.nextFits; omega
/-- **账 4（`kk`）**：源段放得进目标格 ⇒ `kk ≤ pad2 ≤ W`。 -/
theorem kk_le (h : Legal L) : L.kk ≤ L.W := by
  have h1 := h.srcFits; have h2 := h.pad2_le; omega
theorem pad1_le (h : Legal L) : L.pad1 ≤ L.W := by have := h.pad1W; omega
theorem k1_le (h : Legal L) : L.k1 ≤ L.W := by have := h.pad1fits.1; have := h.pad1_le; omega
theorem k2_le (h : Legal L) : L.k2 ≤ L.W := by have := h.pad1fits.2.1; have := h.pad1_le; omega
theorem k3_le (h : Legal L) : L.k3 ≤ L.W := by have := h.pad1fits.2.2; have := h.pad1_le; omega

/-- **账 5（`|A|`）**：这一条**不能**由合法性推出 —— 格区大小是被模拟机器的空间，
是外部量。合法布局只能保证每一格写得进，不能保证格数少。见 `canon_A_length` /
`perRound_stepsOnInput_of_space` 里那条唯一的外部前提。 -/
theorem A_cells (h : Legal L) : ∀ p ∈ L.A, p.1 ≤ L.W := by
  intro p hp; have := (h.Acell p hp).1; omega

end Legal

/-! ## 4. 规范布局：合法性非空

每个段长钉在其几何上限（`W-2` / `W-3`），格区是 `S` 个空格。这样 `Legal` 不是空话。 -/

/-- 规范布局。`S` 是分配给被模拟配置的格数（= 空间界，外部给的）。 -/
def canon (s : SpaceDecider) (S : ℕ) : Layout where
  W := cfgW s
  m := cfgW s - 3
  q := cfgW s - 2
  a := cfgW s - 2
  v := cfgW s - 2
  k := cfgW s - 3
  A := List.replicate S (0, false)
  npad := cfgW s - 3
  u := 0
  pad2 := cfgW s - 2
  kk := 0
  pad1 := cfgW s - 1
  k1 := 0
  k2 := 0
  k3 := 0

/-- 格宽至少 5（`cfgW = max … 4 + 1`）。 -/
theorem cfgW_ge_five (s : SpaceDecider) : 5 ≤ cfgW s := by unfold cfgW; omega

/-- **`canon` 合法**：规范布局真的是合法布局（所以上面那些账不是空话）。 -/
theorem canon_legal (s : SpaceDecider) (S : ℕ) : Legal (canon s S) := by
  have hW := cfgW_ge_five s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show cfgW s - 3 + 2 ≤ cfgW s - 1; omega
  · show cfgW s - 2 + 2 ≤ cfgW s; omega
  · show cfgW s - 2 + 2 = cfgW s; omega
  · show cfgW s - 2 + 2 ≤ cfgW s; omega
  · show cfgW s - 3 + 2 ≤ cfgW s - 1; omega
  · intro p hp
    simp only [canon] at hp
    rw [List.mem_replicate] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨by show 0 + 2 ≤ cfgW s; omega, rfl⟩
  · show cfgW s - 3 + 0 + 1 ≤ cfgW s; omega
  · show cfgW s - 2 + 1 ≤ cfgW s; omega
  · show 0 + 2 ≤ cfgW s - 2; omega
  · show cfgW s - 1 + 1 ≤ cfgW s; omega
  · show 0 + 2 ≤ cfgW s - 1 ∧ 0 + 2 ≤ cfgW s - 1 ∧ 0 + 2 ≤ cfgW s - 1; omega

/-- **`canon` 的 `|A|`**：格数就是分配的空间 `S`（这一条是等式，不是不等式）。 -/
theorem canon_A_length (s : SpaceDecider) (S : ℕ) : (canon s S).A.length = S := by
  show (List.replicate S (0, false)).length = S
  simp

theorem canon_W (s : SpaceDecider) (S : ℕ) : (canon s S).W = cfgW s := rfl

/-! ## 5. 收口一：任何合法布局的每趟步数

`oneStepSteps + 1 + tail3steps ≤ 600·(n+1)²`，前提只有
「`W ≤ n+1`、`|A| ≤ n`」。**没有**任何 `StepsOnInput` / `PolyStep` 假设，
段长全部由 `Legal` 压住 —— 这正是 `NOTES_G1.md` 说要补的那一块。 -/

theorem perRound_steps_le_of_legal (L : Layout) (h : Legal L) (n : ℕ)
    (hWn : L.W ≤ n + 1) (hAn : L.A.length ≤ n) :
    StepB.oneStepSteps L.W L.q L.m L.k L.a L.v L.A
      + 1 + StepB.tail3steps L.npad L.u L.pad2 L.kk ≤ 600 * (n + 1) ^ 2 := by
  have hone : StepB.oneStepSteps L.W L.q L.m L.k L.a L.v L.A
      ≤ 24 * (n + 3 + 1) * (n + 3 + 1) :=
    oneStepSteps_le_quad L.W L.q L.m L.k L.a L.v L.A (n + 3)
      (by have := h.qW; omega) h.aW (by have := h.vW; omega) (by have := h.kW; omega)
      (by have := hWn; omega) (by have := hAn; omega) (by have := h.m_le; omega)
  have htail : StepB.tail3steps L.npad L.u L.pad2 L.kk
      ≤ 10 * (n + 3 + 1) * (n + 3 + 1) :=
    tail3steps_le_quad L.npad L.u L.pad2 L.kk (n + 3)
      (by have := h.npad_le; omega) (by have := h.u_le; omega)
      (by have := h.pad2_le; omega) (by have := h.kk_le; omega) (by omega)
  have hle : n + 4 ≤ 4 * (n + 1) := by omega
  have hsq : (n + 4) * (n + 4) ≤ (4 * (n + 1)) * (4 * (n + 1)) :=
    Nat.mul_le_mul hle hle
  have h34 : 34 * ((n + 4) * (n + 4)) + 1 ≤ 600 * ((n + 1) * (n + 1)) := by
    nlinarith
  nlinarith

/-! ## 6. 收口二：`StepsOnInput` 的前提全部消掉

`G1.perRound_stepsOnInput` 需要十一条 `StepsOnInput`。用 `canon` 之后：
`W`、`q`、`m`、`k`、`a`、`v`、`npad`、`u`、`pad2`、`kk` 都**只依赖 `s`**（对 `x` 是常数），
只有 `|A| = S x` 依赖输入。于是前提只剩「`S` 是输入长度的多项式」这一条**真外部**的
（= 空间界），其余全部自动。 -/

/-- `StepsOnInput` 的常数函数版。 -/
theorem stepsOnInput_const (C : ℕ) : StepsOnInput (fun _ : List Bool => C) :=
  ⟨C, 0, fun _ => by simp⟩

/-- **纯算术**：`|x|^d + d` 是输入长度的一次多项式的 `d` 次幂（`StepsOnInput (C = 2d+2, D = d)`）。
这条把「空间界 `n^d + d`」变成 `StepsOnInput`。 -/
theorem stepsOnInput_pow_add (d : ℕ) :
    StepsOnInput (fun x : List Bool => x.length ^ d + d) := by
  refine ⟨2 * d + 2, d, fun x => ?_⟩
  have h1 : x.length ^ d ≤ (x.length + 1) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have h2 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h3 : d ≤ (d + 1) * (x.length + 1) ^ d := by
    have : d ≤ d + 1 := by omega
    calc d ≤ d + 1 := this
      _ = (d + 1) * 1 := by ring
      _ ≤ (d + 1) * (x.length + 1) ^ d := Nat.mul_le_mul_left _ h2
  have h4 : x.length ^ d ≤ (d + 1) * (x.length + 1) ^ d :=
    le_trans h1 (by
      calc (x.length + 1) ^ d = 1 * (x.length + 1) ^ d := by ring
        _ ≤ (d + 1) * (x.length + 1) ^ d := Nat.mul_le_mul_right _ (by omega))
  calc x.length ^ d + d ≤ (d + 1) * (x.length + 1) ^ d + (d + 1) * (x.length + 1) ^ d :=
        Nat.add_le_add h4 h3
    _ = (2 * d + 2) * (x.length + 1) ^ d := by ring

/-- 把空间界 `S` 装进布局：`canonOn s S x := canon s (S x)`。 -/
def canonOn (s : SpaceDecider) (S : List Bool → ℕ) (x : List Bool) : Layout := canon s (S x)

theorem canonOn_legal (s : SpaceDecider) (S : List Bool → ℕ) (x : List Bool) :
    Legal (canonOn s S x) := canon_legal s (S x)

/-- **收口（每趟，`StepsOnInput`，外部前提只剩空间界）**：给定空间界 `S` 是输入长度的
多项式，`oneStepSteps + 1 + tail3steps` 也是 —— **没有其它前提**。 -/
theorem perRound_stepsOnInput_of_space (s : SpaceDecider) (S : List Bool → ℕ)
    (hS : StepsOnInput S) :
    StepsOnInput (fun x =>
      StepB.oneStepSteps (canonOn s S x).W (canonOn s S x).q (canonOn s S x).m
        (canonOn s S x).k (canonOn s S x).a (canonOn s S x).v (canonOn s S x).A
      + 1 + StepB.tail3steps (canonOn s S x).npad (canonOn s S x).u
        (canonOn s S x).pad2 (canonOn s S x).kk) := by
  have hW : StepsOnInput (fun x => (canonOn s S x).W) :=
    stepsOnInput_const (cfgW s)
  have hq : StepsOnInput (fun x => (canonOn s S x).q) :=
    stepsOnInput_const (cfgW s - 2)
  have hm : StepsOnInput (fun x => (canonOn s S x).m) :=
    stepsOnInput_const (cfgW s - 3)
  have hk : StepsOnInput (fun x => (canonOn s S x).k) :=
    stepsOnInput_const (cfgW s - 3)
  have ha : StepsOnInput (fun x => (canonOn s S x).a) :=
    stepsOnInput_const (cfgW s - 2)
  have hv : StepsOnInput (fun x => (canonOn s S x).v) :=
    stepsOnInput_const (cfgW s - 2)
  have hL : StepsOnInput (fun x => (canonOn s S x).A.length) := by
    have : (fun x => (canonOn s S x).A.length) = S := by
      funext x; exact canon_A_length s (S x)
    rw [this]; exact hS
  have hnp : StepsOnInput (fun x => (canonOn s S x).npad) :=
    stepsOnInput_const (cfgW s - 3)
  have hu : StepsOnInput (fun x => (canonOn s S x).u) := stepsOnInput_const 0
  have hp2 : StepsOnInput (fun x => (canonOn s S x).pad2) :=
    stepsOnInput_const (cfgW s - 2)
  have hkk : StepsOnInput (fun x => (canonOn s S x).kk) := stepsOnInput_const 0
  exact G1.perRound_stepsOnInput
    (fun x => (canonOn s S x).W) (fun x => (canonOn s S x).q) (fun x => (canonOn s S x).m)
    (fun x => (canonOn s S x).k) (fun x => (canonOn s S x).a) (fun x => (canonOn s S x).v)
    (fun x => (canonOn s S x).npad) (fun x => (canonOn s S x).u)
    (fun x => (canonOn s S x).pad2) (fun x => (canonOn s S x).kk)
    (fun x => (canonOn s S x).A)
    hW hq hm hk ha hv hL hnp hu hp2 hkk
    (fun x => (canonOn_legal s S x).qW) (fun x => (canonOn_legal s S x).aW)
    (fun x => (canonOn_legal s S x).vW) (fun x => (canonOn_legal s S x).kW)

/-- **收口（每趟，`StepsOnInput`，完全无条件）**：空间界取 `S x = |x|^d + d`。
这是 T9 里唯一自然的选择，也是 `SpaceDecider.d` 的口径；`stepsOnInput_pow_add` 证明它
自动是多项式，于是**整条每趟账没有任何前提**。 -/
theorem perRound_stepsOnInput_canon (s : SpaceDecider) (d : ℕ) :
    StepsOnInput (fun x =>
      StepB.oneStepSteps (canonOn s (fun y => y.length ^ d + d) x).W
        (canonOn s (fun y => y.length ^ d + d) x).q
        (canonOn s (fun y => y.length ^ d + d) x).m
        (canonOn s (fun y => y.length ^ d + d) x).k
        (canonOn s (fun y => y.length ^ d + d) x).a
        (canonOn s (fun y => y.length ^ d + d) x).v
        (canonOn s (fun y => y.length ^ d + d) x).A
      + 1 + StepB.tail3steps (canonOn s (fun y => y.length ^ d + d) x).npad
        (canonOn s (fun y => y.length ^ d + d) x).u
        (canonOn s (fun y => y.length ^ d + d) x).pad2
        (canonOn s (fun y => y.length ^ d + d) x).kk) :=
  perRound_stepsOnInput_of_space s (fun y => y.length ^ d + d) (stepsOnInput_pow_add d)

/-! ## 7. 附带：`stepBsteps`（阶段 7▸11）的二次账

StepB 侧的段长同样来自布局：`k`（restore 源长）、`pad1`、`k1/k2/k3`（搬运段）、
`npad/u/pad2/kk`（阶段 9▸11）。它们全被 `Legal` 压到 `≤ W`，所以整条 `stepBsteps`
也是 `(n+1)²` 量级。 -/

theorem stepBsteps_le_of_legal (L : Layout) (h : Legal L) (n : ℕ)
    (hWn : L.W ≤ n + 1) :
    StepB.stepBsteps L.k L.pad1 L.k1 L.k2 L.k3 L.npad L.u L.pad2 L.kk
      ≤ 420 * (n + 1) ^ 2 := by
  have hN : 3 ≤ n + 3 := by omega
  have hW3 : L.W ≤ n + 3 := by omega
  have c1 : Carry.csteps L.k1 L.pad1 ≤ 6 * (n + 3 + 1) * (n + 3 + 1) :=
    csteps_le_quad L.k1 L.pad1 (n + 3) (by have := h.k1_le; omega)
      (by have := h.pad1_le; omega) hN
  have c2 : Carry.csteps L.k2 L.pad1 ≤ 6 * (n + 3 + 1) * (n + 3 + 1) :=
    csteps_le_quad L.k2 L.pad1 (n + 3) (by have := h.k2_le; omega)
      (by have := h.pad1_le; omega) hN
  have c3 : Carry.csteps L.k3 L.pad1 ≤ 6 * (n + 3 + 1) * (n + 3 + 1) :=
    csteps_le_quad L.k3 L.pad1 (n + 3) (by have := h.k3_le; omega)
      (by have := h.pad1_le; omega) hN
  have hc4 : Carry.csteps L.kk L.pad2 ≤ 6 * (n + 3 + 1) * (n + 3 + 1) :=
    csteps_le_quad L.kk L.pad2 (n + 3) (by have := h.kk_le; omega)
      (by have := h.pad2_le; omega) hN
  have hk : L.k ≤ n + 1 := by have := h.k_le; omega
  have hnp : L.npad ≤ n + 1 := by have := h.npad_le; omega
  have hu : L.u ≤ n + 1 := by have := h.u_le; omega
  have hkk : L.kk ≤ n + 1 := by have := h.kk_le; omega
  have hle : n + 4 ≤ 4 * (n + 1) := by omega
  have hsq : (n + 4) * (n + 4) ≤ (4 * (n + 1)) * (4 * (n + 1)) :=
    Nat.mul_le_mul hle hle
  unfold StepB.stepBsteps StepB.sB5steps StepB.sB4steps StepB.sB3steps
    StepB.sB2steps StepB.sB1steps Carry.carry3steps
  nlinarith [c1, c2, c3, hc4, hsq, Nat.zero_le n]

/-! ## 6'. `PolyStep` 层：`PvsNP.perRoundSteps_polyStep` 的前提也全部消掉

上一节是「输入带 `x`」口径；`PolySteps` 是「长度 `n`」口径。两边同时收口，
因为 `SpaceDecider.d` 那一侧（`PolyInterface.spaceDecider_d_of_polyStep`）吃的是 `PolyStep`。 -/

/-- **纯算术（`PolyStep` 口径）**：`n ↦ n^d + d`。 -/
theorem polyStep_pow_add (d : ℕ) : PolyStep (fun n => n ^ d + d) := by
  refine ⟨2 * d + 2, d, fun n => ?_⟩
  have h1 : n ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h3 : d ≤ (d + 1) * (n + 1) ^ d := by
    calc d ≤ d + 1 := by omega
      _ = (d + 1) * 1 := by ring
      _ ≤ (d + 1) * (n + 1) ^ d := Nat.mul_le_mul_left _ h2
  have h4 : n ^ d ≤ (d + 1) * (n + 1) ^ d :=
    le_trans h1 (by
      calc (n + 1) ^ d = 1 * (n + 1) ^ d := by ring
        _ ≤ (d + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ (by omega))
  calc n ^ d + d ≤ (d + 1) * (n + 1) ^ d + (d + 1) * (n + 1) ^ d :=
        Nat.add_le_add h4 h3
    _ = (2 * d + 2) * (n + 1) ^ d := by ring

/-- **收口（`PolyStep`，外部前提只剩空间界的多项式性）**。 -/
theorem perRoundSteps_polyStep_of_space (s : SpaceDecider) (Sf : ℕ → ℕ)
    (hS : PolyStep Sf) :
    PolyStep (fun n =>
      StepB.oneStepSteps (canon s (Sf n)).W (canon s (Sf n)).q (canon s (Sf n)).m
        (canon s (Sf n)).k (canon s (Sf n)).a (canon s (Sf n)).v (canon s (Sf n)).A
      + 1 + StepB.tail3steps (canon s (Sf n)).npad (canon s (Sf n)).u
        (canon s (Sf n)).pad2 (canon s (Sf n)).kk) := by
  have hL : PolyStep (fun n => (canon s (Sf n)).A.length) := by
    have : (fun n => (canon s (Sf n)).A.length) = Sf := by
      funext n; exact canon_A_length s (Sf n)
    rw [this]; exact hS
  exact PvsNP.perRoundSteps_polyStep
    (fun _ => cfgW s) (fun _ => cfgW s - 2) (fun _ => cfgW s - 3) (fun _ => cfgW s - 3)
    (fun _ => cfgW s - 2) (fun _ => cfgW s - 2)
    (fun _ => cfgW s - 3) (fun _ => 0) (fun _ => cfgW s - 2) (fun _ => 0)
    (fun n => (canon s (Sf n)).A)
    (PolyStep.const _) (PolyStep.const _) (PolyStep.const _) (PolyStep.const _)
    (PolyStep.const _) hL
    (PolyStep.const _) (PolyStep.const _) (PolyStep.const _) (PolyStep.const _)
    (fun n => (canon_legal s (Sf n)).qW) (fun n => (canon_legal s (Sf n)).aW)
    (fun n => (canon_legal s (Sf n)).vW) (fun n => (canon_legal s (Sf n)).kW)

/-- **收口（`PolyStep`，完全无条件）**：空间界取 `S n = n^d + d`。 -/
theorem perRoundSteps_polyStep_canon (s : SpaceDecider) (d : ℕ) :
    PolyStep (fun n =>
      StepB.oneStepSteps (canon s (n ^ d + d)).W (canon s (n ^ d + d)).q
        (canon s (n ^ d + d)).m (canon s (n ^ d + d)).k (canon s (n ^ d + d)).a
        (canon s (n ^ d + d)).v (canon s (n ^ d + d)).A
      + 1 + StepB.tail3steps (canon s (n ^ d + d)).npad (canon s (n ^ d + d)).u
        (canon s (n ^ d + d)).pad2 (canon s (n ^ d + d)).kk) :=
  perRoundSteps_polyStep_of_space s (fun n => n ^ d + d) (polyStep_pow_add d)

end Tape
end PvsNP

#print axioms PvsNP.Tape.perRound_steps_le_of_legal
#print axioms PvsNP.Tape.perRound_stepsOnInput_canon
#print axioms PvsNP.Tape.stepBsteps_le_of_legal
#print axioms PvsNP.Tape.polyStep_pow_add
#print axioms PvsNP.Tape.perRoundSteps_polyStep_of_space
#print axioms PvsNP.Tape.perRoundSteps_polyStep_canon
