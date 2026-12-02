/-
# L7dx · Savitch 收口：`savitch_space_bound` → `SliceGapFor` 的差账

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`。

## `SliceGapFor` 到底要求什么（`TqbfRoute.lean:130` 逐字）

```
def SliceGapFor (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : Polynomial ℕ), ∃ s : SpaceDecider,
    ∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
      x ∈ oracleSliceLang A j q
```

拆开是**三项**（§1 机检为同一命题）：

1. **机器存在性**：`∃ s : SpaceDecider`，即一台带固定状态数 `k`、字母表 `m`、
   转移表 `δ` 的单带机 + **一个常数指数 `s.d`**。
2. **正确性（双向）**：`acceptsInSpace ... = true ↔ x ∈ 切片语言`，对**所有** `x`。
3. **空间预算**：运行在 `x.length ^ s.d + s.d` 格内（`s.d` 不随 `x` 变）。

**停机不是独立义务**：`acceptsInSpace`（`SpaceSim.lean:64`）= `acceptsInSpaceBound x S (configCount k m S)`，
按配置计数判停。这一项 `SliceGapFor` 的文字里**没有**，由 `SpaceSim` 的语义自动带。

## 逐项对照（第 2 条验收，只给定理名，不凑）

**完全覆盖：0 项。** 三项都停在「函数层」，没有一项接到 `SpaceDecider`：

| 义务 | 已有的函数层内容（定理名） | 状态 |
|---|---|---|
| ① 机器存在性 | —— 无。`MSt` 的单步是 `wstep`/`estep`（`SavitchStackTM.lean`），**没有 `TM (Fin k) (Fin m)` 实例**，没有 δ 表 | ❌ 缺 |
| ② 正确性 | 栈↔语义：`downRun_semantics_agree`、`downRun_depth_eq_depthLoop_depth`、`downRun_frames_eq_counter`；压弹：`push_run`、`pop_run`、`pop_push`、`wstep_run`、`estep_run`。**都是 `MSt` 层，不是 `acceptsInSpace`** | ⚠️ 半 |
| ③ 空间预算 | `downRun_space_closed`（`d*(frameBits n+1)+1`）、`space_of_downRun_empty`、`space_le_doubling`、`savitch_space_bound`（≤ `4(log₂n+2)²`）、`downRun_cells_le_budget` | ⚠️ 半（函数层） |

「半」的含义：这些定理给出的是**图规模 `n` 为参数的带格数**；`SliceGapFor` 要的是
**输入长度 `|x|` 为参数、指数固定为 `s.d`** 的界。图规模是 `n = 2^{O(s.d)}`，
从 `4(log₂n+2)²` 走到 `|x|^s.d + s.d` 这条**数值换算没有做过**（是第 4 项缺口，
和 δ 表分开记）。所以第 2 项的验收结论是：**①③ 都缺/半缺，不许拿函数层定理凑机器层。**

## δ 表还差什么：不是「编码比特不够」，是「编码对象无界」

交接卡原本的说法是「把 `pend` 编码进有限状态」。这里给出**具体的比特数**，
并机检它为什么做不到：第 `d` 层压帧时 `pend` 是整帧（`frameWidth n` 格符号，
每格 4 个符号 → 2 比特），需要

  2 · frameWidth n = 2 · (3·(log₂n+2)+1) = **6·log₂n + 14 比特**

（`frame_pend_bits`）。这个数**随 `n` 无界**（`pend_bits_unbounded`）——
而有限状态集 `Q` 的大小是常数。等价地，若真把队列当状态缓冲区，
状态数 ≥ 4^{frameWidth n}，同样无界（`pend_states_unbounded`）。

**结论（写死在这份文件里）**：`pend` **不能**进有限状态。δ 表必须改成
「帧内容留在带上、写相循环逐格读带拷贝」的相位机（`pushStep` 现在就把
`pend` 放在 `MSt` 里，正说明它还没上带）。这是 ① 的**建模障碍**，
不是一次编码参数选择。

## δ 表缺口清单（相位 + 每相位动作 + 比特）

| # | 相位 | 动作 | 需要的计数器 |
|---|---|---|---|
| 0 | `init` | 读输入，算 `n`、`W`、`doublingDepth`，压根帧 | `W` 比特（字段宽度） |
| 1 | `test` | 判 `u=v` 或 `(u,v)∈E`（中点扫描） | `2W` 比特（两个端点） |
| 2 | `pushW` | 把当前帧从带上循环拷到栈顶（**逐格，不走 pend**） | `frameWidth n` 比特（剩余格数） |
| 3 | `descend` | 改 `c` 字段、下潜一层 | `W` 比特 |
| 4 | `popE` | 擦 `frameWidth n` 格回填 | `frameWidth n` 比特（剩余格数） |
| 5 | `back` | 合并左右半结果、回填父帧 | `1` 比特 |
| 6 | `halt` | 接受/拒绝 | `0` |

相位状态 `= 7`（`phaseCount_eq`：`7`）。每相位计数器比特数就是上表：
最大是 `frameWidth n = 3·log₂n + 7` 比特（`frame_width_arith`），
**这也是无界的**，所以计数器本身也得上带（一元计数，`SavitchStack.lean` 的 `Counter` 已有）。

## 本文件交付

§1 把 `SliceGapFor` 拆成上面三项（机检等价）；§2 把已有函数层定理**逐条接到**
切片语境（名字不变、形状对齐）；§3 把「只差 δ 表」写成具名命题 `SavitchDeltaTable`
并证 `SliceGapFor A ↔ SavitchDeltaTable A`（`Iff.rfl`：差的就是这一件）；
§4 给出上表的数值定理。
-/

import PvsNP.SavitchSpaceBridge
import PvsNP.TqbfRoute

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchGapClose

open SavitchStackTM SavitchSpaceBridge

/-! ## §1 `SliceGapFor` 的三项拆解 -/

/-- 单台 `SpaceDecider` 在切片 `(j,q)` 上要满足的那一条（机器存在性 + 双向正确性 + 预算）。 -/
def SliceDecidedBy (A : List Bool → Bool) (j : ℕ) (q : Polynomial ℕ) (s : SpaceDecider) : Prop :=
  ∀ x : List Bool,
    acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ oracleSliceLang A j q

/-- `SliceGapFor` 就是「每格切片都有一台这样的机器」，**逐字**（`Iff.rfl`）。 -/
theorem sliceGapFor_iff_decidedBy (A : List Bool → Bool) :
    SliceGapFor A ↔ ∀ (j : ℕ) (q : Polynomial ℕ), ∃ s : SpaceDecider, SliceDecidedBy A j q s :=
  Iff.rfl

/-- 双向正确性 = 可靠性 + 完备性（两个方向分开记，方便核对缺哪边）。 -/
theorem sliceDecidedBy_split (A : List Bool → Bool) (j : ℕ) (q : Polynomial ℕ)
    (s : SpaceDecider) :
    SliceDecidedBy A j q s ↔
      (∀ x : List Bool, x ∈ oracleSliceLang A j q →
          acceptsInSpace s.M x (x.length ^ s.d + s.d) = true) ∧
      (∀ x : List Bool, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true →
          x ∈ oracleSliceLang A j q) := by
  unfold SliceDecidedBy
  exact ⟨fun h => ⟨fun x hx => (h x).2 hx, fun x hx => (h x).1 hx⟩,
         fun h x => ⟨h.2 x, h.1 x⟩⟩

/-- 停机由 `SpaceSim` 的配置计数语义自带：`SliceGapFor` 的文字里**没有**独立停机项。
这里把 `acceptsInSpace` 的定义照抄一遍，说明「判停在语义里」。 -/
theorem slice_accepts_has_step_bound {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S : ℕ) :
    acceptsInSpace M x S = M.acceptsInSpaceBound x S (configCount k m S) := rfl

/-! ## §2 已覆盖项接回切片口径（定理名与出处逐条） -/

/-- **空间项（函数层）**：下潜满深后带面 ≤ `4(log₂n+2)²`。出自 `savitch_space_bound`.2。 -/
theorem slice_space_log_sq (n l r c : ℕ) :
    Cfg.space (toCfg (downRun n l r c (doublingDepth n) ⟨[], [], []⟩))
      ≤ 4 * (Nat.log2 n + 2) * (Nat.log2 n + 2) :=
  (savitch_space_bound n l r c).2

/-- **空间项（函数层，闭式预算）**：≤ `doublingSpace (doublingDepth n) n`。 -/
theorem slice_space_in_doubling (n l r c : ℕ) :
    Cfg.space (toCfg (downRun n l r c (doublingDepth n) ⟨[], [], []⟩))
      ≤ doublingSpace (doublingDepth n) n :=
  (savitch_space_bound n l r c).1

/-- **语义项（函数层）**：栈机语义 = `depthLoop` 迭代 = `evalDbl`。出自 `downRun_semantics_agree`. -/
theorem slice_stack_semantics (adj : ℕ → List ℕ) (n d u v : ℕ) :
    (liftLvl n)^[d] (baseLvl adj) u v = evalDbl adj n d u v :=
  downRun_semantics_agree adj n d u v

/-- **布局项**：一帧 `3log₂n+7` 格，且帧宽 = `frameBits n + 1`。出自 `frame_length` / `frameWidth_eq`. -/
theorem slice_frame_layout (n l r c : ℕ) :
    (frame n l r c).length = 3 * Nat.log2 n + 7 ∧ frameWidth n = frameBits n + 1 :=
  ⟨by rw [frame_length, frameWidth, W]; omega, frameWidth_eq n⟩

/-- **栈操作项**：压帧后栈顶多整帧，且压-弹互逆、队列清空。出自 `push_run` / `pop_push`. -/
theorem slice_stack_ops (n l r c : ℕ) (s : MSt) :
    (pushStep n l r c s).stack = frame n l r c ++ s.stack ∧
    (popStep n (pushStep n l r c s)).stack = s.stack :=
  ⟨(push_run n l r c s).1, by rw [pop_push]⟩

/-! ## §3 「只差 δ 表」写成具名命题 -/

/-- **Savitch δ 表义务**：每格切片都要一台打包好的 `SpaceDecider`。这就是缺口本身。 -/
def SavitchDeltaTable (A : List Bool → Bool) : Prop :=
  ∀ (j : ℕ) (q : Polynomial ℕ), ∃ s : SpaceDecider, SliceDecidedBy A j q s

/-- **`savitch_machine_gap`**：`SliceGapFor` ⇔ δ 表义务。`Iff.rfl` ——
除了「δ 表 + 双向正确性 + 固定指数预算」这件打包事，`SliceGapFor` 没有别的条款。 -/
theorem savitch_machine_gap (A : List Bool → Bool) :
    SliceGapFor A ↔ SavitchDeltaTable A :=
  Iff.rfl

/-- 顺带：δ 表义务 ⇒ 切片义务（装配定理 `bgs_collapse_of_pspace_and_slice` 的右腿）。 -/
theorem sliceGapFor_of_deltaTable (A : List Bool → Bool) (h : SavitchDeltaTable A) :
    SliceGapFor A :=
  h

/-- **δ 表 = 四个显式字段** `(k, m, d, M)`；把 `SpaceDecider` 拆到底，方便下一步施工。 -/
theorem deltaTable_iff_fields (A : List Bool → Bool) :
    SavitchDeltaTable A ↔ ∀ (j : ℕ) (q : Polynomial ℕ),
      ∃ (k m d : ℕ) (M : TM (Fin k) (Fin m)),
        ∀ x : List Bool,
          acceptsInSpace M x (x.length ^ d + d) = true ↔ x ∈ oracleSliceLang A j q := by
  constructor
  · intro h j q
    obtain ⟨s, hs⟩ := h j q
    exact ⟨s.k, s.m, s.d, s.M, hs⟩
  · intro h j q
    obtain ⟨k, m, d, M, hM⟩ := h j q
    exact ⟨⟨k, m, M, d⟩, hM⟩

/-! ## §4 具体比特数（δ 表相位 / 计数器 / `pend`） -/

/-- δ 表相位个数。 -/
def phaseCount : ℕ := 7

theorem phaseCount_eq : phaseCount = 7 := rfl

/-- 帧宽闭式：`3·log₂n + 7` 格。 -/
theorem frame_width_arith (n : ℕ) : frameWidth n = 3 * Nat.log2 n + 7 := by
  unfold frameWidth W
  omega

/-- **`pend` 编码比特**：整帧待写 = `2 · frameWidth n = 6·log₂n + 14` 比特。 -/
theorem frame_pend_bits (n : ℕ) : 2 * frameWidth n = 6 * Nat.log2 n + 14 := by
  rw [frame_width_arith]
  omega

/-- **`pend` 比特无界**：对任何常数上界 `B`，都有 `n` 使 `pend` 超过 `B` 比特。
⇒ 不能放进有限状态。 -/
theorem pend_bits_unbounded (B : ℕ) : ∃ n : ℕ, B < 2 * frameWidth n := by
  refine ⟨2 ^ (B + 1), ?_⟩
  rw [frame_pend_bits, Nat.log2_two_pow]
  omega

/-- **状态数无界**：若把队列当状态缓冲，状态数 ≥ `4^{frameWidth n}`，对任何常数上界都超。 -/
theorem pend_states_unbounded (B : ℕ) : ∃ n : ℕ, B < 4 ^ frameWidth n := by
  refine ⟨2 ^ (B + 1), ?_⟩
  have hW : frameWidth (2 ^ (B + 1)) = 3 * (B + 1) + 7 := by
    rw [frame_width_arith, Nat.log2_two_pow]
  rw [hW]
  have h1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (B + 1) ≤ 4 ^ (B + 1) :=
    Nat.pow_le_pow_left (by norm_num) (B + 1)
  have h3 : 4 ^ (B + 1) ≤ 4 ^ (3 * (B + 1) + 7) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- 数值自检：`n=4` 帧宽 `13` 格、`pend` `26` 比特。 -/
example : frameWidth 4 = 13 ∧ 2 * frameWidth 4 = 26 := by decide

/-- 数值自检：`n=1024` 时 `pend` 已是 `74` 比特（`6·10+14`）。 -/
example : 2 * frameWidth 1024 = 74 := by decide

/-! ## §5 公理自检 -/

#print axioms sliceGapFor_iff_decidedBy
#print axioms sliceDecidedBy_split
#print axioms slice_space_log_sq
#print axioms slice_stack_semantics
#print axioms slice_frame_layout
#print axioms slice_stack_ops
#print axioms savitch_machine_gap
#print axioms deltaTable_iff_fields
#print axioms frame_pend_bits
#print axioms pend_bits_unbounded
#print axioms pend_states_unbounded

end SavitchGapClose
end PvsNP
