/-
# L9e · 空间计数界：右移次数 ≤ 层数 × 帧宽

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 命题为什么必须是条件式

`space ≤ spaceBudget n` **无条件为假**：机器有一条恒右移的走法（`back` 相，
L9d 已钉：25 相里 8 相会右移，其余 17 相 `stay`/条件右移），单向右走就一路加格子，
跑久了必然越预算。所以正确的说法要带两个前提：

1. **深度有界**：只跑 `≤ d` 层（`d ≤ log₂n + 1`）；
2. **每层至多一次整帧右移**：一层最多压 `frameWidth n = 3W n + 1` 格。

这两条一起给 `space ≤ 1 + d·(3W+1)`（**常数 0，紧**，等式可达见 §5），
再配 `d ≤ log₂ n + 1` 就落进 `spaceBudget n = W n·(3W n+1)`（§5 `budget_from_depth`）。

## 计数口径

* `rightMoves ms`：执行序列里右移步数（递归数，不依赖 `List.count` 的实现细节）；
* `leftMoves ms`：左移步数 —— 本机**没有左移相**，对机器产生的序列恒为 0；
* `Tape.space`：`left.length + 1`，与 `Cfg.space`（`left+1+right`，右带空）逐字一致。

`space_eq_init_add`（§3）：`space = 起始空间 + 右移数 − 左移数`。右移一格恰加一格
（`space_tapeStep_right`），左移一格恰减一格（`space_tapeStep_left`），写/停零。
-/

import PvsNP.SavitchGapBridge2
import PvsNP.SavitchNoPend
import PvsNP.SavitchSpaceBridge

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchSpaceCount

open SavitchStackTM SavitchSpaceBridge SavitchGapBridge2

/-! ## §1 动作、计数、带面 -/

/-- 单步动作。`left` 只为把「左移数」写清楚；机器实际不产生它（§6）。 -/
inductive Move
  | stay
  | write (a : SG)
  | right
  | left
  deriving DecidableEq, Repr

/-- 右移步数（递归计数）。 -/
def rightMoves : List Move → ℕ
  | [] => 0
  | .right :: ms => rightMoves ms + 1
  | _ :: ms => rightMoves ms

/-- 左移步数。 -/
def leftMoves : List Move → ℕ
  | [] => 0
  | .left :: ms => leftMoves ms + 1
  | _ :: ms => leftMoves ms

/-- 单向右伸带面：`left` = 头左边已写格（最近在前），右边全是空白（故不存）。
这正是 `back` 相恒右移时的几何。 -/
structure Tape where
  left : List SG
  head : SG

/-- 带格数，口径 = `Cfg.space`（右带空，所以 `left + 1 + 0`）。 -/
def Tape.space (t : Tape) : ℕ := t.left.length + 1

/-- 装成标准格局（右带 `[]`）。 -/
def tapeToCfg (t : Tape) : Cfg Unit SG := ⟨(), t.left, t.head, []⟩

/-- **与 `Cfg.space` 逐字一致**（`rfl` 级，同一个数）。 -/
theorem space_eq_cfg (t : Tape) : t.space = Cfg.space (tapeToCfg t) := rfl

/-! ## §2 单步对空间的作用（每步恰好 ±1 或 0） -/

/-- 单步。`right` 走进一格新空白：原头格进左带，头格换空白。 -/
def tapeStep : Tape → Move → Tape
  | t, .stay => t
  | t, .write a => { t with head := a }
  | t, .right => ⟨t.head :: t.left, SG.bl⟩
  | t, .left =>
      match t.left with
      | [] => t
      | a :: rest => ⟨rest, a⟩

/-- 执行一串动作。 -/
def tapeRun (t : Tape) : List Move → Tape
  | [] => t
  | m :: ms => tapeRun (tapeStep t m) ms

theorem space_tapeStep_stay (t : Tape) : (tapeStep t .stay).space = t.space := rfl

theorem space_tapeStep_write (t : Tape) (a : SG) :
    (tapeStep t (.write a)).space = t.space := rfl

/-- **右移一步恰加一格**。 -/
theorem space_tapeStep_right (t : Tape) :
    (tapeStep t .right).space = t.space + 1 := by
  simp [tapeStep, Tape.space, List.length_cons]

/-- **左移一步恰减一格**（左带非空时）。 -/
theorem space_tapeStep_left (t : Tape) (h : t.left ≠ []) :
    (tapeStep t .left).space + 1 = t.space := by
  cases hl : t.left with
  | nil => exact absurd hl h
  | cons a rest =>
      simp [tapeStep, hl, Tape.space, List.length_cons]

/-! ## §3 `space = 起始 + 右移 − 左移` -/

/-- 合法性：每次左移时左带非空（否则左移是空操作，账不成立）。 -/
def Legal : Tape → List Move → Prop
  | _, [] => True
  | t, m :: ms => (m = .left → t.left ≠ []) ∧ Legal (tapeStep t m) ms

/-- **主计数式（带左移）**：`space + 左移数 = 起始空间 + 右移数`。 -/
theorem space_tapeRun_add (t : Tape) (ms : List Move) (h : Legal t ms) :
    (tapeRun t ms).space + leftMoves ms = t.space + rightMoves ms := by
  induction ms generalizing t with
  | nil => simp [tapeRun, leftMoves, rightMoves]
  | cons m ms ih =>
      obtain ⟨hL, hrest⟩ := h
      have ih' := ih (tapeStep t m) hrest
      cases m with
      | stay =>
          have hs := space_tapeStep_stay t
          simp only [tapeRun, leftMoves, rightMoves] at ih' ⊢
          omega
      | write a =>
          have hs := space_tapeStep_write t a
          simp only [tapeRun, leftMoves, rightMoves] at ih' ⊢
          omega
      | right =>
          have hs := space_tapeStep_right t
          simp only [tapeRun, leftMoves, rightMoves] at ih' ⊢
          omega
      | left =>
          have hne : t.left ≠ [] := hL rfl
          have hs := space_tapeStep_left t hne
          simp only [tapeRun, leftMoves, rightMoves] at ih' ⊢
          omega

/-- **`space_eq_init_add`（唯一计数式，照卡的原话）**：
    `space = 起始空间 + 右移数 − 左移数`。 -/
theorem space_eq_init_add (t : Tape) (ms : List Move) (h : Legal t ms) :
    (tapeRun t ms).space = t.space + rightMoves ms - leftMoves ms := by
  have := space_tapeRun_add t ms h
  omega

/-- 无左移的序列自动合法。 -/
theorem legal_of_no_left (t : Tape) (ms : List Move)
    (h : ∀ m ∈ ms, m ≠ .left) : Legal t ms := by
  induction ms generalizing t with
  | nil => trivial
  | cons m ms ih =>
      refine ⟨?_, ih (tapeStep t m) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩
      intro hm
      exact absurd hm (h m List.mem_cons_self)

/-- 无左移时左移数为 0。 -/
theorem leftMoves_eq_zero (ms : List Move) (h : ∀ m ∈ ms, m ≠ .left) :
    leftMoves ms = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      have hm : m ≠ .left := h m List.mem_cons_self
      have hrest : leftMoves ms = 0 :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases m with
      | left => exact absurd rfl hm
      | stay => simp [leftMoves, hrest]
      | write a => simp [leftMoves, hrest]
      | right => simp [leftMoves, hrest]

/-! ## §4 分层计数：右移数 ≤ 层数 × 帧宽 -/

theorem rightMoves_append (a b : List Move) :
    rightMoves (a ++ b) = rightMoves a + rightMoves b := by
  induction a with
  | nil => simp [rightMoves]
  | cons m a ih =>
      cases m with
      | stay => exact ih
      | write x => exact ih
      | left => exact ih
      | right =>
          simp only [List.cons_append, rightMoves, ih]
          omega

/-- **展平后右移数 = 各层右移数之和**。 -/
theorem rightMoves_flatten (layers : List (List Move)) :
    rightMoves layers.flatten = (layers.map rightMoves).sum := by
  induction layers with
  | nil => simp [rightMoves]
  | cons L ls ih =>
      simp only [List.flatten_cons, rightMoves_append, List.map_cons, List.sum_cons, ih]

/-- 每项 ≤ `b` ⇒ 和 ≤ 长度 × `b`。 -/
theorem sum_map_rightMoves_le (layers : List (List Move)) (b : ℕ)
    (h : ∀ L ∈ layers, rightMoves L ≤ b) :
    (layers.map rightMoves).sum ≤ layers.length * b := by
  induction layers with
  | nil => simp
  | cons L ls ih =>
      have hL : rightMoves L ≤ b := h L List.mem_cons_self
      have hls : (ls.map rightMoves).sum ≤ ls.length * b :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.succ_mul]
      omega

/-- **唯一验收 `space_le_of_depth`**：从空带（`space = 1`）起，层数 ≤ `d`、
每层至多一次整帧右移（右移 ≤ `frameWidth n = 3W n + 1`）、且无左移 ⇒
`space ≤ 1 + d·(3W n+1)`。**常数 0，紧**（§5 有等式可达的反向例子）。 -/
theorem space_le_of_depth (n d : ℕ) (start : Tape) (layers : List (List Move))
    (hstart : start.space = 1)
    (hlen : layers.length ≤ d)
    (hnoLeft : ∀ m ∈ layers.flatten, m ≠ .left)
    (hframe : ∀ L ∈ layers, rightMoves L ≤ frameWidth n) :
    (tapeRun start layers.flatten).space ≤ 1 + d * (3 * W n + 1) := by
  have hleg := legal_of_no_left start layers.flatten hnoLeft
  have hEq : (tapeRun start layers.flatten).space
      = start.space + rightMoves layers.flatten := by
    have hadd := space_tapeRun_add start layers.flatten hleg
    have hz : leftMoves layers.flatten = 0 := leftMoves_eq_zero _ hnoLeft
    omega
  calc (tapeRun start layers.flatten).space
      = 1 + rightMoves layers.flatten := by rw [hEq, hstart]
    _ = 1 + (layers.map rightMoves).sum := by rw [rightMoves_flatten]
    _ ≤ 1 + layers.length * frameWidth n := by
        have hsum := sum_map_rightMoves_le layers (frameWidth n) hframe
        omega
    _ ≤ 1 + d * frameWidth n := by
        have hmul := Nat.mul_le_mul_right (frameWidth n) hlen
        omega
    _ = 1 + d * (3 * W n + 1) := by rw [frameWidth]

/-! ## §5 接预算：`d ≤ log₂ n + 1` ⇒ 落进 `spaceBudget n` -/

/-- `frameWidth n = 3W n + 1`（定义展开，给闭式写法用）。 -/
theorem frameWidth_eq_three_W (n : ℕ) : frameWidth n = 3 * W n + 1 := rfl

/-- **`budget_from_depth`**：`d ≤ log₂ n + 1` ⇒ 条件界 `1 + d·(3W+1)` ≤ `spaceBudget n`。
    **一个因子都不差**（不是 `log²` 差常数，是逐字落进去）。 -/
theorem budget_from_depth (n d : ℕ) (hd : d ≤ Nat.log2 n + 1) :
    1 + d * (3 * W n + 1) ≤ spaceBudget n := by
  unfold spaceBudget W
  have hd' : d + 1 ≤ Nat.log2 n + 2 := by omega
  have hfw : 1 ≤ 3 * (Nat.log2 n + 2) + 1 := by omega
  calc 1 + d * (3 * (Nat.log2 n + 2) + 1)
      ≤ (3 * (Nat.log2 n + 2) + 1) + d * (3 * (Nat.log2 n + 2) + 1) :=
        Nat.add_le_add_right hfw _
    _ = (d + 1) * (3 * (Nat.log2 n + 2) + 1) := by ring
    _ ≤ (Nat.log2 n + 2) * (3 * (Nat.log2 n + 2) + 1) :=
        Nat.mul_le_mul_right _ hd'

/-- **界是紧的（不能放松到 `d = log₂n + 2`）**：差 1 格就出预算。 -/
theorem budget_from_depth_sharp (n : ℕ) :
    ¬ (1 + (Nat.log2 n + 2) * (3 * W n + 1) ≤ spaceBudget n) := by
  have hW : Nat.log2 n + 2 = W n := rfl
  have hsb : spaceBudget n = W n * (3 * W n + 1) := rfl
  rw [hW, hsb]
  omega

/-- **整条链**：无左移 + 层数 ≤ `d` + `d ≤ log₂n+1` + 每层 ≤ 一帧 ⇒ `space ≤ spaceBudget n`。 -/
theorem space_le_spaceBudget_of_depth (n d : ℕ) (start : Tape)
    (layers : List (List Move))
    (hstart : start.space = 1)
    (hlen : layers.length ≤ d)
    (hnoLeft : ∀ m ∈ layers.flatten, m ≠ .left)
    (hframe : ∀ L ∈ layers, rightMoves L ≤ frameWidth n)
    (hd : d ≤ Nat.log2 n + 1) :
    (tapeRun start layers.flatten).space ≤ spaceBudget n :=
  le_trans (space_le_of_depth n d start layers hstart hlen hnoLeft hframe)
    (budget_from_depth n d hd)

/-! ## §6 反例：不设深度界，空间无界，超预算 -/

/-- 空带。 -/
def emptyTape : Tape := ⟨[], SG.bl⟩

theorem emptyTape_space : emptyTape.space = 1 := rfl

/-- **具体右移路径**：`k` 步全右移，空间恰 `1 + k`（每步加一格）。 -/
theorem tapeRun_replicate_right (t : Tape) (k : ℕ) :
    (tapeRun t (List.replicate k .right)).space = t.space + k := by
  induction k generalizing t with
  | zero => simp [tapeRun]
  | succ k ih =>
      rw [List.replicate_succ]
      show (tapeRun (tapeStep t .right) (List.replicate k .right)).space = t.space + (k + 1)
      rw [ih, space_tapeStep_right]
      omega

/-- **`back` 走法空间无界**：任意预算 `B` 都有具体走法超过它。 -/
theorem space_unbounded_without_depth (B : ℕ) :
    ∃ ms : List Move, (tapeRun emptyTape ms).space > B :=
  ⟨List.replicate (B + 1) .right, by
    rw [tapeRun_replicate_right, emptyTape_space]
    omega⟩

/-- **超预算的具体路径**：`spaceBudget n + 1` 次右移后，空间 = 预算 + 2 > 预算。 -/
theorem space_exceeds_spaceBudget (n : ℕ) :
    (tapeRun emptyTape (List.replicate (spaceBudget n + 1) .right)).space
      > spaceBudget n := by
  rw [tapeRun_replicate_right, emptyTape_space]
  omega

/-- **无条件命题是假的**（机器自己选走法也不行：有一个 `n`、一条走法就破）。 -/
theorem space_le_spaceBudget_unconditional_false :
    ¬ (∀ (n : ℕ) (ms : List Move), (tapeRun emptyTape ms).space ≤ spaceBudget n) := by
  intro h
  have hbad := h 0 (List.replicate (spaceBudget 0 + 1) .right)
  have hbig := space_exceeds_spaceBudget 0
  omega

/-- 具体数字：`spaceBudget 0 = 14`，走 15 步空间 16 > 14。 -/
example : spaceBudget 0 = 14 := by decide
example : (tapeRun emptyTape (List.replicate 15 .right)).space = 16 := by
  rw [tapeRun_replicate_right, emptyTape_space]

/-- 两段重复串接：`replicate m ++ replicate k = replicate (m+k)`。 -/
theorem replicate_append_right (m k : ℕ) :
    List.replicate m Move.right ++ List.replicate k Move.right
      = List.replicate (m + k) Move.right := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, ih,
        show m + 1 + k = (m + k) + 1 by omega, List.replicate_succ]

/-- `d` 层各 `k` 步右移，展平后就是 `d*k` 步右移。 -/
theorem flatten_replicate_right (k : ℕ) :
    ∀ d : ℕ, List.flatten (List.replicate d (List.replicate k Move.right))
      = List.replicate (d * k) Move.right
  | 0 => by simp
  | d + 1 => by
      rw [List.replicate_succ, List.flatten_cons, flatten_replicate_right k d]
      rw [replicate_append_right k (d * k)]
      congr 1
      rw [Nat.succ_mul]
      omega

/-- 界可达（常数 0 是紧的）：`d` 层、每层整帧右移满，恰好 `1 + d·(3W+1)`。 -/
theorem space_le_of_depth_attained (n d : ℕ) :
    (tapeRun emptyTape
      (List.flatten (List.replicate d (List.replicate (3 * W n + 1) .right)))).space
      = 1 + d * (3 * W n + 1) := by
  have hflat : List.flatten (List.replicate d (List.replicate (3 * W n + 1) Move.right))
      = List.replicate (d * (3 * W n + 1)) Move.right :=
    flatten_replicate_right (3 * W n + 1) d
  rw [hflat, tapeRun_replicate_right, emptyTape_space]

/-! ## §7 公理自检 -/

#print axioms space_eq_cfg
#print axioms space_tapeStep_right
#print axioms space_tapeStep_left
#print axioms space_tapeRun_add
#print axioms space_eq_init_add
#print axioms legal_of_no_left
#print axioms rightMoves_flatten
#print axioms sum_map_rightMoves_le
#print axioms space_le_of_depth
#print axioms budget_from_depth
#print axioms budget_from_depth_sharp
#print axioms space_le_spaceBudget_of_depth
#print axioms tapeRun_replicate_right
#print axioms space_unbounded_without_depth
#print axioms space_exceeds_spaceBudget
#print axioms space_le_spaceBudget_unconditional_false
#print axioms space_le_of_depth_attained

end SavitchSpaceCount
end PvsNP
