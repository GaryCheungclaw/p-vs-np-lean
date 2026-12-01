/-
# S2-N128 · Savitch 抬升 (c) 第 3 段：递归栈结构与位账

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 诚实登记（先读这一段）

只做 Savitch 抬升 (c) 的**第 3 段：显式递归栈**：

1. `Frame` / `Stack`：把「正在检查 `DblT k u v`」写成一帧 `(k, u, v, w, phase)`；
   `Stack := List Frame`，**栈顶在表头**。
2. 每帧位宽 `frameBits' n ≤ 4 * frameBits n + 8`（`frameBits` 是 N111 的三顶点账）。
3. 一帧的**真编码** `frameCode n f`，并证 `frameCode n f < 2 ^ frameBits' n`
   ——不是「看着够」，是「编码值 < 2^位宽」。
4. 栈不变式 `StackInv n K s` 与核心结论 `depth_le_succ : depth s ≤ K + 1`。
5. 压 / 弹（`pushFrame_inv` / `popFrame_inv`）、起始栈 `initStack`、下沉 `descend_inv`。
6. 总位数 `stack_bits_le : depth s * frameBits' n ≤ (K + 1) * frameBits' n`；
   Savitch 实例 `K = log₂ n + 1` 下用 `log2_succ_le_self` 接回「每帧的 `k` 也占一个顶点槽」。

**没有**的东西（别拿它吹）：**没有 TM 转移表**（数据结构 + 纯函数，无 δ 表）；
**没有与 `evalDbl` 的模拟等价**（不 import `DblEval`，不声称栈机与它同值）；
**没有逐格局空间账**（不含 `Cfg.space`，`frameBits'` 只是一帧的位账）。
因此**不能**据此声称 Savitch 机器版、`NL ⊆ DSPACE(log² n)` 或 `NP ⊆ PSPACE`。

## 1. 一帧到底要存什么

检查 `DblT k u v` 要记住 `k`、`u`、`v`（回溯时要知在算谁）、当前中点 `w`、进度 `phase`：
`0` = 未选中点 / 正算前半 `DblT (k-1) u w`；`1` = 前半成功、正算后半 `DblT (k-1) w v`；
`2` = 两半皆成（真）；`3` = 候选耗尽 / 后半失败（假）。`2/3` 弹出上报。

所以 `phase` 只要 2 位，`w : Option ℕ` 的旗标 1 位；`k` 是编号
（`k ≤ 根层号 ≤ n`，见 `log2_succ_le_self`），占一个顶点槽。于是每帧
**4 个顶点槽 + 3 个控制位**——比卡上草稿的 3 槽多一个 `k` 槽，这是按真实需要调的。
边界（空栈 / 单帧 / `k = 0`）在 §8 用 `example` 钉住。
-/

import PvsNP.SavitchCore
import Mathlib.Tactic

namespace PvsNP
namespace DblStack

/-! ## §2 帧与栈 -/

/-- **一帧**：正在检查 `DblT k u v`，候选中点 `w`，进度 `phase`。
字段含义见文件头 §1（`phase` 取 `0/1/2/3`）。 -/
structure Frame where
  k : ℕ
  u : ℕ
  v : ℕ
  w : Option ℕ
  phase : ℕ
  deriving DecidableEq, Repr

/-- 栈 = 帧的表（**栈顶在表头**：压 / 弹都从表头）；`depth` 即表长。 -/
abbrev Stack : Type := List Frame
def depth (s : Stack) : ℕ := s.length

/-- 根帧：`(k, u, v, none, 0)`（刚要开始检查 `DblT k u v`）。 -/
def rootFrame (k u v : ℕ) : Frame := ⟨k, u, v, none, 0⟩

/-- 起始栈：只有根帧。 -/
def initStack (k u v : ℕ) : Stack := [rootFrame k u v]

/-! ## §3 每帧位宽与编码 -/

/-- 一个顶点槽的位宽：`log₂ n + 2`（`vertex_bits` 的 `log₂ n + 1` 上再留 1 位）。 -/
def vertexBits (n : ℕ) : ℕ := Nat.log2 n + 2

/-- **每帧位宽**：4 个顶点槽（`k / u / v / w`）+ 3 个控制位
（`phase` 2 位 + 「`w` 有没有」1 位）。 -/
def frameBits' (n : ℕ) : ℕ := 4 * vertexBits n + 3

/-- 打包基底：`2 ^ 顶点槽宽`，每槽 `[0, 基底)`。 -/
def frameBase (n : ℕ) : ℕ := 2 ^ vertexBits n

/-- 交接卡要的界：`frameBits' n ≤ 4 * frameBits n + 8`。
（`frameBits n = 3 (log₂ n + 2)`，所以右边是 `12 (log₂ n + 2) + 8`。） -/
theorem frameBits'_le (n : ℕ) : frameBits' n ≤ 4 * frameBits n + 8 := by
  unfold frameBits' vertexBits frameBits
  omega

theorem two_pow_le_succ (m : ℕ) : 2 ^ m ≤ 2 ^ (m + 1) := by
  rw [Nat.pow_succ]
  have hpos : 0 < 2 ^ m := pow_pos (by norm_num) m
  omega

/-- `v < n ⇒ v` 装得进一个顶点槽（`v < 2 ^ vertexBits n`）。 -/
theorem vertex_fits {n v : ℕ} (hv : v < n) : v < 2 ^ vertexBits n := by
  have h1 : v < 2 ^ (Nat.log2 n + 1) := vertex_bits hv
  have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (Nat.log2 n + 2) := by
    simpa [show Nat.log2 n + 2 = (Nat.log2 n + 1) + 1 by omega]
      using two_pow_le_succ (Nat.log2 n + 1)
  unfold vertexBits
  omega

/-- `k ≤ n ⇒ k` 装得进一个顶点槽（`k < 2 ^ vertexBits n`）。 -/
theorem k_fits {n k : ℕ} (hk : k ≤ n) : k < 2 ^ vertexBits n := by
  have h1 : n < 2 ^ (Nat.log2 n + 1) := lt_pow_log2_succ n
  have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ (Nat.log2 n + 2) := by
    simpa [show Nat.log2 n + 2 = (Nat.log2 n + 1) + 1 by omega]
      using two_pow_le_succ (Nat.log2 n + 1)
  unfold vertexBits
  omega

/-- **`log₂ n + 1 ≤ n`（`n ≥ 1`）**：Savitch 用的层数 `K = log₂ n + 1` 自己也是个 `≤ n` 的编号，
所以「每帧存 `k`」不额外超出一个顶点槽的宽度。 -/
theorem log2_succ_le_self {n : ℕ} (hn : 1 ≤ n) : Nat.log2 n + 1 ≤ n := by
  have h1 : Nat.log2 n < 2 ^ Nat.log2 n := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log2 n ≤ n := by
    have := Nat.pow_log_le_self 2 (x := n) (by omega)
    simpa [Nat.log2_eq_log_two] using this
  omega

/-- `w : Option ℕ` 的数值（`none ↦ 0`；「有没有」由 1 位旗标单独记）。 -/
def optVal : Option ℕ → ℕ
  | none => 0
  | some x => x

/-- **一帧的真编码**：四个槽依次 `k, u, v, w`，再乘 4 加 `phase`（2 位）。 -/
def frameCode (n : ℕ) (f : Frame) : ℕ :=
  (((f.k * frameBase n + f.u) * frameBase n + f.v) * frameBase n + optVal f.w) * 4
    + f.phase

theorem frameBase_pos (n : ℕ) : 0 < frameBase n := by
  unfold frameBase
  exact pow_pos (by norm_num) _

/-- 打包一步：`x < B^m`、`y < B` ⇒ `x * B + y < B^(m+1)`。 -/
theorem packing_step {B : ℕ} (_hB : 0 < B) {m x y : ℕ}
    (hx : x < B ^ m) (hy : y < B) : x * B + y < B ^ (m + 1) := by
  have h1 : x * B + y < x * B + B := Nat.add_lt_add_left hy (x * B)
  have h2 : x * B + B = (x + 1) * B := by ring
  have h3 : x + 1 ≤ B ^ m := hx
  have h4 : (x + 1) * B ≤ B ^ m * B := Nat.mul_le_mul_right B h3
  have h5 : B ^ m * B = B ^ (m + 1) := by rw [Nat.pow_succ]
  calc x * B + y < x * B + B := h1
    _ = (x + 1) * B := h2
    _ ≤ B ^ m * B := h4
    _ = B ^ (m + 1) := h5

/-- 收尾一步：`x < B^m`、`phase < 4` ⇒ `x * 4 + phase < B^m * 4`。 -/
theorem packing_top {B : ℕ} (_hB : 0 < B) {m x : ℕ}
    (hx : x < B ^ m) {phase : ℕ} (hp : phase < 4) : x * 4 + phase < B ^ m * 4 := by
  have h1 : x * 4 + phase < x * 4 + 4 := Nat.add_lt_add_left hp (x * 4)
  have h2 : x * 4 + 4 = (x + 1) * 4 := by ring
  have h3 : (x + 1) * 4 ≤ B ^ m * 4 := Nat.mul_le_mul_right 4 hx
  calc x * 4 + phase < x * 4 + 4 := h1
    _ = (x + 1) * 4 := h2
    _ ≤ B ^ m * 4 := h3

/-- `(2^b)^4 = 2^(4b)`。 -/
theorem frameBase_pow_four (n : ℕ) : frameBase n ^ 4 = 2 ^ (4 * vertexBits n) := by
  unfold frameBase
  rw [← Nat.pow_mul]
  congr 1
  omega

/-- `B^4 * 4 = 2^(4b+2)`（最后 2 位留给 `phase`）。 -/
theorem frameBase_pow_four_mul_four (n : ℕ) :
    frameBase n ^ 4 * 4 = 2 ^ (4 * vertexBits n + 2) := by
  rw [frameBase_pow_four, show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_add]

/-- **一帧内容装得进 `frameBits' n` 位**：字段合法（`k ≤ n`、`u,v,w < n`、`phase ≤ 3`）时，
`frameCode n f < 2 ^ frameBits' n`。 -/
theorem frameCode_lt {n : ℕ} {f : Frame}
    (hk : f.k ≤ n) (hu : f.u < n) (hv : f.v < n)
    (hw : ∀ x, f.w = some x → x < n) (hp : f.phase ≤ 3) :
    frameCode n f < 2 ^ frameBits' n := by
  have hB : 0 < frameBase n := frameBase_pos n
  have hk' : f.k < frameBase n := k_fits hk
  have hu' : f.u < frameBase n := vertex_fits hu
  have hv' : f.v < frameBase n := vertex_fits hv
  have hw' : optVal f.w < frameBase n := by
    cases hfw : f.w with
    | none => exact hB
    | some x => exact vertex_fits (hw x hfw)
  have hp' : f.phase < 4 := by omega
  have step1 : f.k * frameBase n + f.u < frameBase n ^ 2 := by
    have h1 : f.k < frameBase n ^ 1 := by simpa using hk'
    have := packing_step hB (m := 1) h1 hu'
    rwa [show (1 : ℕ) + 1 = 2 by norm_num] at this
  have step2 : (f.k * frameBase n + f.u) * frameBase n + f.v < frameBase n ^ 3 := by
    have := packing_step hB (m := 2) step1 hv'
    rwa [show (2 : ℕ) + 1 = 3 by norm_num] at this
  have step3 :
      ((f.k * frameBase n + f.u) * frameBase n + f.v) * frameBase n + optVal f.w
        < frameBase n ^ 4 := by
    have := packing_step hB (m := 3) step2 hw'
    rwa [show (3 : ℕ) + 1 = 4 by norm_num] at this
  have hmain : frameCode n f < frameBase n ^ 4 * 4 := by
    unfold frameCode
    exact packing_top hB (m := 4) step3 hp'
  have hlt : 2 ^ (4 * vertexBits n + 2) < 2 ^ frameBits' n := by
    show 2 ^ (4 * vertexBits n + 2) < 2 ^ (4 * vertexBits n + 3)
    rw [show 4 * vertexBits n + 3 = (4 * vertexBits n + 2) + 1 by omega,
      Nat.pow_succ]
    have hpos : 0 < 2 ^ (4 * vertexBits n + 2) := pow_pos (by norm_num) _
    calc 2 ^ (4 * vertexBits n + 2)
        < 2 ^ (4 * vertexBits n + 2) + 2 ^ (4 * vertexBits n + 2) := by omega
      _ = 2 ^ (4 * vertexBits n + 2) * 2 := by ring
  calc frameCode n f < frameBase n ^ 4 * 4 := hmain
    _ = 2 ^ (4 * vertexBits n + 2) := frameBase_pow_four_mul_four n
    _ < 2 ^ frameBits' n := hlt

/-! ## §4 不变式 -/

/-- 一帧的字段合法：`u,v < n`，`w`（若有）`< n`，`phase ≤ 3`。 -/
def FrameOk (n : ℕ) (f : Frame) : Prop :=
  f.u < n ∧ f.v < n ∧ (∀ x, f.w = some x → x < n) ∧ f.phase ≤ 3

/-- 层号沿栈严格递减（相邻两帧，上面的 `k` 更小）。栈顶在表头。 -/
def DescK : Stack → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => b.k < a.k ∧ DescK (b :: t)

/-- **栈不变式**：每帧合法、层号 `≤ 根层号 K`、层号严格递减。 -/
structure StackInv (n K : ℕ) (s : Stack) : Prop where
  frames : ∀ f ∈ s, FrameOk n f
  k_le : ∀ f ∈ s, f.k ≤ K
  desc : DescK s

theorem descK_tail {f : Frame} {t : Stack} (h : DescK (f :: t)) : DescK t := by
  cases t with
  | nil => trivial
  | cons g gs => exact h.2

/-- 空栈满足不变式（全称命题在空表上真）。 -/
theorem stackInv_nil (n K : ℕ) : StackInv n K ([] : Stack) :=
  ⟨by intro f hf; simp at hf,
   by intro f hf; simp at hf,
   trivial⟩

/-! ## §5 栈深：`depth ≤ K + 1`（先证「长度 ≤ 头帧层号 + 1」） -/

/-- **长度 ≤ 头帧层号 + 1**。 -/
theorem length_le_head : ∀ (s : Stack), DescK s → ∀ (a : Frame) (t : Stack),
    s = a :: t → s.length ≤ a.k + 1
  | [], _, _, _, heq => by cases heq
  | [_], _, a, t, heq => by
      cases heq
      simp
  | x :: y :: ys, h, a, t, heq => by
      cases heq
      have hk : y.k < x.k := h.1
      have hd : DescK (y :: ys) := h.2
      have ih := length_le_head (y :: ys) hd y ys rfl
      simp only [List.length_cons] at ih ⊢
      omega

/-- **深度不变式（核心）**：栈满足不变式 ⇒ `depth ≤ K + 1`。 -/
theorem depth_le_succ {s : Stack} {n K : ℕ} (hinv : StackInv n K s) :
    depth s ≤ K + 1 := by
  cases s with
  | nil => simp [depth]
  | cons a t =>
      have hlen : (a :: t).length ≤ a.k + 1 := length_le_head (a :: t) hinv.desc a t rfl
      have hk : a.k ≤ K := hinv.k_le a (by simp)
      simp only [depth]
      omega

/-! ## §6 压 / 弹 / 起始 / 下沉 -/

/-- 压帧：新帧放表头（它就是新的「当前帧」）。 -/
def pushFrame (f : Frame) (s : Stack) : Stack := f :: s

/-- 弹帧：`none` 表示空栈。 -/
def popFrame : Stack → Option (Frame × Stack)
  | [] => none
  | f :: s => some (f, s)

@[simp] theorem pushFrame_depth (f : Frame) (s : Stack) :
    depth (pushFrame f s) = depth s + 1 := rfl

@[simp] theorem popFrame_pushFrame (f : Frame) (s : Stack) :
    popFrame (pushFrame f s) = some (f, s) := rfl

theorem popFrame_nil : popFrame ([] : Stack) = none := rfl

/-- **压帧保持不变式**：新帧合法、层号 `≤ K`、且比栈里所有帧的层号都大。 -/
theorem pushFrame_inv {n K : ℕ} {f : Frame} {s : Stack}
    (hf : FrameOk n f) (hk : f.k ≤ K) (hs : StackInv n K s)
    (hdesc : ∀ g ∈ s, g.k < f.k) : StackInv n K (pushFrame f s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [pushFrame, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hs.frames g hg
  · intro g hg
    simp only [pushFrame, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hk
    · exact hs.k_le g hg
  · cases s with
    | nil => simp [pushFrame, DescK]
    | cons g t =>
        have hgk : g.k < f.k := hdesc g (by simp)
        simp only [pushFrame]
        show g.k < f.k ∧ DescK (g :: t)
        exact ⟨hgk, hs.desc⟩

/-- **弹帧保持不变式**：弹出后剩下的栈还是合法的。 -/
theorem popFrame_inv {n K : ℕ} {s : Stack} (hs : StackInv n K s)
    {f : Frame} {t : Stack} (hp : popFrame s = some (f, t)) : StackInv n K t := by
  cases s with
  | nil => simp [popFrame] at hp
  | cons g gs =>
      simp only [popFrame, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        exact hs.frames x (by simp only [List.mem_cons]; exact Or.inr hx)
      · intro x hx
        exact hs.k_le x (by simp only [List.mem_cons]; exact Or.inr hx)
      · exact descK_tail hs.desc

/-- **起始栈满足不变式**：根帧 `(k,u,v,none,0)`，`k ≤ K`，`u,v < n`。 -/
theorem initStack_inv {n K k u v : ℕ} (hk : k ≤ K) (hu : u < n) (hv : v < n) :
    StackInv n K (initStack k u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    simp only [initStack, List.mem_singleton] at hg
    subst hg
    exact And.intro hu (And.intro hv (And.intro (by intro x hx; cases hx) (by simp [rootFrame])))
  · intro g hg
    simp only [initStack, List.mem_singleton] at hg
    subst hg
    exact hk
  · simp [initStack, DescK]

@[simp] theorem initStack_depth (k u v : ℕ) : depth (initStack k u v) = 1 := rfl

/-- **下沉一层**：把子调用 `DblT (k-1) u v` 压栈（`none,0` 起手），层号 `k-1` 比父帧更小。 -/
theorem descend_inv {n K : ℕ} {f : Frame} {s : Stack} {u v : ℕ}
    (hs : StackInv n K s) (hfk : f.k ≤ K) (hu : u < n) (hv : v < n)
    (hdesc : ∀ g ∈ s, g.k < f.k - 1) :
    StackInv n K (pushFrame ⟨f.k - 1, u, v, none, 0⟩ s) := by
  refine pushFrame_inv
    (And.intro hu (And.intro hv (And.intro (by intro x hx; cases hx) (by norm_num))))
    ?_ hs hdesc
  show f.k - 1 ≤ K
  omega

/-! ## §7 总位数与 Savitch 实例 -/

/-- **总位数**（交接卡核心）：`depth s * frameBits' n ≤ (K + 1) * frameBits' n`。 -/
theorem stack_bits_le {s : Stack} {n K : ℕ} (hinv : StackInv n K s) :
    depth s * frameBits' n ≤ (K + 1) * frameBits' n := by
  have h := depth_le_succ hinv
  exact Nat.mul_le_mul_right (frameBits' n) h

/-- **每帧都装得下**（Savitch 实例）：`n ≥ 1` 时栈里任何帧的编码都 `< 2 ^ frameBits' n`。 -/
theorem frameCode_lt_of_mem {n : ℕ} (hn : 1 ≤ n) {s : Stack}
    (hinv : StackInv n (Nat.log2 n + 1) s) {f : Frame} (hf : f ∈ s) :
    frameCode n f < 2 ^ frameBits' n := by
  have hok := hinv.frames f hf
  have hkK : f.k ≤ Nat.log2 n + 1 := hinv.k_le f hf
  have hkn : f.k ≤ n := le_trans hkK (log2_succ_le_self hn)
  exact frameCode_lt hkn hok.1 hok.2.1 hok.2.2.1 hok.2.2.2

/-! ## §8 边界自检（逐条 `example` 钉住） -/

-- 空栈：深度 0，不变式平凡成立
example : depth ([] : Stack) = 0 := rfl
example (n K : ℕ) : StackInv n K ([] : Stack) := stackInv_nil n K
example (n K : ℕ) : depth ([] : Stack) ≤ K + 1 := depth_le_succ (stackInv_nil n K)

-- 单帧：起始栈深度恰 1
example (n K k u v : ℕ) (hk : k ≤ K) (hu : u < n) (hv : v < n) :
    StackInv n K (initStack k u v) := initStack_inv hk hu hv
-- `k = 0`：不递归，`depth ≤ 1`
example (n u v : ℕ) (hu : u < n) (hv : v < n) :
    depth (initStack 0 u v) ≤ 1 :=
  depth_le_succ (initStack_inv (K := 0) (le_refl 0) hu hv)

-- 压一帧深度加一；弹回来原样
example (f : Frame) (s : Stack) : depth (pushFrame f s) = depth s + 1 := pushFrame_depth f s
example (f : Frame) (s : Stack) : popFrame (pushFrame f s) = some (f, s) := popFrame_pushFrame f s
example : popFrame ([] : Stack) = none := popFrame_nil

-- 位宽：`n = 0` 时 `frameBits' = 11 ≤ 4 * 6 + 8`
example : frameBits' 0 = 11 := rfl
example : frameBits' 0 ≤ 4 * frameBits 0 + 8 := frameBits'_le 0

/-! ## §9 公理自证 -/

#print axioms frameBits'_le
#print axioms frameCode_lt
#print axioms depth_le_succ
#print axioms pushFrame_inv
#print axioms popFrame_inv
#print axioms initStack_inv
#print axioms descend_inv
#print axioms frameCode_lt_of_mem

end DblStack
end PvsNP
