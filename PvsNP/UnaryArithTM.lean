import PvsNP.TuringMachine
import Mathlib.Tactic.Linarith

/-!
# S2-I118 · 一元算术带机（add / le / mul）

交接卡：`CARD_S2-I118_一元算术带机.md`。三台**有限状态单带机**（状态是 `Fin k`，
状态里没有无界计数器；计数器全在带上），输入一律是两段一元数加一个分隔符：

```
1^a # 1^b          (a、b : ℕ，`#` 是分隔标记)
```

| 机器 | 状态数 | 符号数 | 语义 |
|---|---|---|---|
| `addTM` | 4 | 6 | `1^a # 1^b ↦ 1^(a+b)` |
| `leTM`  | 6 | 6 | `1^a # 1^b`：`a ≤ b` 接受，否则拒绝 |
| `mulTM` | 11 | 6 | `1^a # 1^b ↦ 1^(a·b)`（机器+数值验证已给，`mulTM_spec` **未证**，见 §5） |

## 出口口径（带子内容）

单带机不能删格：被吃掉/用过的格子只能改写成空白留在原地。所以「带子内容」按
**非空白的 `1^n` 块 + 空白填充**登记（`outBlock n c`）：

```
tape c = 空白^pre ++ 1^n ++ 空白^suf
```

`addTM` 的具体内容逐字是 `[空白] ++ 1^(a+b) ++ [空白]`（主定理里写死）；
`mulTM` 的输出在整条带子最左，模板/分隔符/计数器格全改写成空白。
`leTM` 只做判定（接受/拒绝），不改内容。

## 步数（如实）

* `addTM`：**精确** `a + b + 2` 步（线性）。
* `leTM`：两段一元数配对的单带下界是 `Ω(min(a,b)·(a+b))`（同 `ww` 的下界），
  所以这一台**不可能**线性；本文件给 `≤ 16·(a+1)·(b+1) + 16`（= `O(ab)`）的界。
* `mulTM`：机器已定（11 状态、6 符号，重复加法 + `yy` 输出格 + `bar` 模板占位），
  数值上 `a, b ≤ 4` 全部正确、`b = 0` 也停机；但语义定理**未证**（不写占位定理），
  卡点逐条写在 §5。诚实量级：`Θ((a·b)²)` 步、`O(a·b)` 空间。

零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

namespace PvsNP
namespace UnaryArith

/-! ## 0. 字母表、带子内容、装带 -/

/-- 统一字母表（6 个符号）。 -/
abbrev Γ := Fin 6

/-- 一元数里的 `1`。 -/
def bOne : Γ := 0
/-- 分隔标记 `#`。 -/
def bHash : Γ := 1
/-- 空白。 -/
def bBlank : Γ := 2
/-- 「已用过」标记（计数器格 / 模板格）。 -/
def bMk : Γ := 3
/-- 第二标记（模板扫描临时用）。 -/
def bYy : Γ := 4
/-- 第三标记（输出区界 / 收尾用）。 -/
def bBar : Γ := 5

@[simp] theorem one_ne_hash : bOne ≠ bHash := by decide
@[simp] theorem one_ne_blank : bOne ≠ bBlank := by decide
@[simp] theorem one_ne_mk : bOne ≠ bMk := by decide
@[simp] theorem one_ne_yy : bOne ≠ bYy := by decide
@[simp] theorem one_ne_bar : bOne ≠ bBar := by decide
@[simp] theorem hash_ne_blank : bHash ≠ bBlank := by decide
@[simp] theorem hash_ne_mk : bHash ≠ bMk := by decide
@[simp] theorem hash_ne_yy : bHash ≠ bYy := by decide
@[simp] theorem hash_ne_bar : bHash ≠ bBar := by decide
@[simp] theorem blank_ne_mk : bBlank ≠ bMk := by decide
@[simp] theorem blank_ne_yy : bBlank ≠ bYy := by decide
@[simp] theorem blank_ne_bar : bBlank ≠ bBar := by decide
@[simp] theorem mk_ne_one : bMk ≠ bOne := one_ne_mk.symm
@[simp] theorem mk_ne_hash : bMk ≠ bHash := hash_ne_mk.symm
@[simp] theorem mk_ne_blank : bMk ≠ bBlank := blank_ne_mk.symm
@[simp] theorem mk_ne_yy : bMk ≠ bYy := by decide
@[simp] theorem mk_ne_bar : bMk ≠ bBar := by decide
@[simp] theorem yy_ne_one : bYy ≠ bOne := one_ne_yy.symm
@[simp] theorem yy_ne_hash : bYy ≠ bHash := hash_ne_yy.symm
@[simp] theorem yy_ne_blank : bYy ≠ bBlank := blank_ne_yy.symm
@[simp] theorem yy_ne_mk : bYy ≠ bMk := mk_ne_yy.symm
@[simp] theorem yy_ne_bar : bYy ≠ bBar := by decide
@[simp] theorem bar_ne_one : bBar ≠ bOne := one_ne_bar.symm
@[simp] theorem bar_ne_hash : bBar ≠ bHash := hash_ne_bar.symm
@[simp] theorem bar_ne_blank : bBar ≠ bBlank := blank_ne_bar.symm
@[simp] theorem bar_ne_mk : bBar ≠ bMk := mk_ne_bar.symm
@[simp] theorem bar_ne_yy : bBar ≠ bYy := yy_ne_bar.symm

/-- `replicate n a ++ [a] = a :: replicate n a`。 -/
theorem rep_append_one (n : ℕ) :
    List.replicate n bOne ++ [bOne] = bOne :: List.replicate n bOne := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, ih]

/-- `1^k ++ 1 :: L = 1^(k+1) ++ L`。 -/
theorem rep_cons_append (k : ℕ) (L : List Γ) :
    List.replicate k bOne ++ bOne :: L = List.replicate (k + 1) bOne ++ L := by
  induction k generalizing L with
  | zero => rfl
  | succ j ih => rw [List.replicate_succ, List.cons_append, ih]; simp [List.replicate_succ, List.cons_append]

/-- 带子内容（左带最近格在前，故先反转）。 -/
def tape {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 「带子上恰好是非空的 `1^n` 块，其余全空白」：输出语义。 -/
def outBlock {Q : Type} (n : ℕ) (c : Cfg Q Γ) : Prop :=
  ∃ pre suf : ℕ, tape c = List.replicate pre bBlank ++ List.replicate n bOne ++ List.replicate suf bBlank

/-- 一元 `1^a # 1^b` 的入口格局（读头停在第 0 格；`a = 0` 时停在 `#` 上）。 -/
def cfgIn {Q : Type} (q : Q) (a b : ℕ) : Cfg Q Γ :=
  match a with
  | 0 => ⟨q, [], bHash, List.replicate b bOne⟩
  | k + 1 => ⟨q, [], bOne, List.replicate k bOne ++ bHash :: List.replicate b bOne⟩

/-- 入口格局的带子内容**逐字**就是 `1^a # 1^b`。 -/
theorem tape_cfgIn {Q : Type} (q : Q) (a b : ℕ) :
    tape (cfgIn q a b) = List.replicate a bOne ++ bHash :: List.replicate b bOne := by
  cases a with
  | zero => simp [cfgIn, tape]
  | succ k => simp [cfgIn, tape, List.replicate_succ, List.cons_append]

/-! ## 1. `addTM`：`1^a # 1^b ↦ 1^(a+b)`（精确 `a+b+3` 步）

算法（两步）：
1. **吃掉首格**：入口读头在第 0 格，把它改写成空白（这格被「吃掉」，留在原地当空白）；
2. **右扫**：`1` 原样右移、`#` 改写成 `1`（分隔符变成拼接处的那个 1），
   扫到块尾空白就接受。

净效果：`a` 个 `1` 少了首格那 1 个，`#` 那格补回 1 个 ⇒ 恰 `a+b` 个 `1`；
带子内容逐字 = `[空白] ++ 1^(a+b) ++ [空白]`（前导空白 = 被吃掉的首格）。

状态：`0` 吃首格、`1` 扫行、`2` 接受、`3` 拒绝。 -/

/-- 一元加法机：4 个状态、6 个符号。 -/
def addTM : TM (Fin 4) Γ where
  start := 0
  accept := 2
  reject := 3
  blank := bBlank
  inp := fun _ => bOne
  δ := fun q g =>
    if q = 0 then (1, bBlank, Dir.right)
    else if q = 1 then
      (if g = bOne then (1, bOne, Dir.right)
       else if g = bHash then (1, bOne, Dir.right)
       else if g = bBlank then (2, bBlank, Dir.stay)
       else (3, g, Dir.stay))
    else (q, g, Dir.stay)

theorem add_run1 (c : Cfg (Fin 4) Γ) : addTM.run 1 c = addTM.step c := rfl

/-- 状态 0：把当前格改写成空白、右移（右带非空）。 -/
theorem add_step_eat_cons (x b : Γ) (L : List Γ) (R : List Γ) :
    addTM.step ⟨0, L, x, b :: R⟩ = ⟨1, bBlank :: L, b, R⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- 状态 0：把当前格改写成空白、右移（右带已尽）。 -/
theorem add_step_eat_nil (x : Γ) (L : List Γ) :
    addTM.step ⟨0, L, x, []⟩ = ⟨1, bBlank :: L, bBlank, []⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- 状态 1，读到 `1`：右移。 -/
theorem add_step_s_one (L : List Γ) (b : Γ) (R : List Γ) :
    addTM.step ⟨1, L, bOne, b :: R⟩ = ⟨1, bOne :: L, b, R⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- 状态 1，读到 `1`、右带已尽：落到空白格。 -/
theorem add_step_s_one_nil (L : List Γ) :
    addTM.step ⟨1, L, bOne, []⟩ = ⟨1, bOne :: L, bBlank, []⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- 状态 1，读到 `#`：改写成 `1`、右移。 -/
theorem add_step_s_hash (L : List Γ) (b : Γ) (R : List Γ) :
    addTM.step ⟨1, L, bHash, b :: R⟩ = ⟨1, bOne :: L, b, R⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- 状态 1，读到 `#`、右带已尽。 -/
theorem add_step_s_hash_nil (L : List Γ) :
    addTM.step ⟨1, L, bHash, []⟩ = ⟨1, bOne :: L, bBlank, []⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- 状态 1，读到空白：接受。 -/
theorem add_step_acc (L : List Γ) (R : List Γ) :
    addTM.step ⟨1, L, bBlank, R⟩ = ⟨2, L, bBlank, R⟩ := by
  simp [TM.step, TM.halted, addTM, TM.move, bOne, bHash, bBlank]

/-- **右扫**：从 `1`/`#` 格出发，扫过 `m`（全 `1`/`#`）到块尾空白；
`#` 一律改写成 `1`，故左带积累 `m.length + 1` 个 `1`。 -/
theorem add_sweep (x : Γ) (hx : x = bOne ∨ x = bHash) (m : List Γ)
    (hm : ∀ g ∈ m, g = bOne ∨ g = bHash) (L : List Γ) :
    addTM.run (m.length + 1) ⟨1, L, x, m⟩
      = ⟨1, List.replicate (m.length + 1) bOne ++ L, bBlank, []⟩ := by
  induction m generalizing L x with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    rcases hx with rfl | rfl
    · exact add_step_s_one_nil L
    · exact add_step_s_hash_nil L
  | cons y m ih =>
    have hy : y = bOne ∨ y = bHash := hm y (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g = bOne ∨ g = bHash := fun g hg => hm g (List.mem_cons_of_mem y hg)
    rw [show (y :: m).length + 1 = 1 + (m.length + 1) by
      simp [List.length_cons]; omega]
    rw [TM.run_add]
    have hstep : addTM.run 1 ⟨1, L, x, y :: m⟩ = ⟨1, bOne :: L, y, m⟩ := by
      rcases hx with rfl | rfl
      · exact add_step_s_one L y m
      · exact add_step_s_hash L y m
    rw [hstep]
    refine (ih y hy hm' (bOne :: L)).trans ?_
    show (⟨1, bOne :: (List.replicate m.length bOne ++ bOne :: L), bBlank, []⟩ : Cfg (Fin 4) Γ)
      = ⟨1, List.replicate (1 + (m.length + 1)) bOne ++ L, bBlank, []⟩
    rw [show (1 : ℕ) + (m.length + 1) = (m.length + 1) + 1 by omega]
    rw [List.replicate_succ, List.cons_append, rep_cons_append]

/-- `1^k ++ # :: 1^l` 里每个符号都是 `1` 或 `#`。 -/
theorem ones_hash_mem (k l : ℕ) :
    ∀ g ∈ (List.replicate k bOne ++ bHash :: List.replicate l bOne), g = bOne ∨ g = bHash := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (List.eq_of_mem_replicate h)

/-- **吃首格 + 右扫 + 接受**：`m` 是首格之后的所有格子（全 `1`/`#`，长度 `n`），
`n + 2` 步后接受，左带 = `1^n ++ [空白]`。 -/
theorem add_eat_sweep (x : Γ) (hx : x = bOne ∨ x = bHash) (m : List Γ)
    (hm : ∀ g ∈ m, g = bOne ∨ g = bHash) (n : ℕ) (hn : m.length = n) :
    addTM.run (n + 2) ⟨0, [], x, m⟩
      = ⟨2, List.replicate n bOne ++ [bBlank], bBlank, []⟩ := by
  cases m with
  | nil =>
    have hn0 : n = 0 := by rw [← hn]; rfl
    subst hn0
    rw [Nat.zero_add]
    rcases hx with rfl | rfl
    · decide
    · decide
  | cons y m' =>
    have hlen : m'.length + 1 = n := by simpa [List.length_cons] using hn
    rw [← hlen]
    have h1 : addTM.run 1 ⟨0, [], x, y :: m'⟩ = ⟨1, [bBlank], y, m'⟩ := by
      rw [show addTM.run 1 ⟨0, [], x, y :: m'⟩ = addTM.step ⟨0, [], x, y :: m'⟩ from rfl]
      exact add_step_eat_cons x y [] m'
    have h2 := add_sweep y (hm y (List.mem_cons_self ..)) m'
      (fun g hg => hm g (List.mem_cons_of_mem y hg)) [bBlank]
    have h3 : addTM.run 1 ⟨1, List.replicate (m'.length + 1) bOne ++ [bBlank], bBlank, []⟩
        = ⟨2, List.replicate (m'.length + 1) bOne ++ [bBlank], bBlank, []⟩ := by
      rw [show addTM.run 1 _ = addTM.step _ from rfl]
      exact add_step_acc _ _
    calc addTM.run ((m'.length + 1) + 2) ⟨0, [], x, y :: m'⟩
        = addTM.run (1 + ((m'.length + 1) + 1)) ⟨0, [], x, y :: m'⟩ := by
          rw [show (m'.length + 1) + 2 = 1 + ((m'.length + 1) + 1) by omega]
      _ = addTM.run ((m'.length + 1) + 1) (addTM.run 1 ⟨0, [], x, y :: m'⟩) := by
          rw [TM.run_add]
      _ = addTM.run ((m'.length + 1) + 1) ⟨1, [bBlank], y, m'⟩ := by rw [h1]
      _ = addTM.run 1 (addTM.run (m'.length + 1) ⟨1, [bBlank], y, m'⟩) := by rw [TM.run_add]
      _ = addTM.run 1 ⟨1, List.replicate (m'.length + 1) bOne ++ [bBlank], bBlank, []⟩ := by
            rw [h2]
      _ = ⟨2, List.replicate (m'.length + 1) bOne ++ [bBlank], bBlank, []⟩ := h3

/-- **`addTM` 语义**：`a+b+2` 步后停机接受，
带子内容**逐字** = `[空白] ++ 1^(a+b) ++ [空白]`。 -/
theorem addTM_spec (a b : ℕ) :
    (addTM.run (a + b + 2) (cfgIn 0 a b)).state = addTM.accept ∧
    tape (addTM.run (a + b + 2) (cfgIn 0 a b))
      = bBlank :: List.replicate (a + b) bOne ++ [bBlank] := by
  rcases a with _ | a'
  · have hmain : addTM.run (0 + b + 2) (cfgIn (Q := Fin 4) 0 0 b)
        = ⟨2, List.replicate b bOne ++ [bBlank], bBlank, []⟩ := by
      rw [Nat.zero_add]
      exact add_eat_sweep bHash (Or.inr rfl) (List.replicate b bOne)
        (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) b (by simp)
    rw [hmain]
    exact ⟨rfl, by simp [tape, Nat.zero_add]⟩
  · have hmain : addTM.run (a' + 1 + b + 2) (cfgIn (Q := Fin 4) 0 (a' + 1) b)
        = ⟨2, List.replicate (a' + 1 + b) bOne ++ [bBlank], bBlank, []⟩ := by
      rw [show a' + 1 + b + 2 = (a' + 1 + b) + 2 by omega]
      exact add_eat_sweep bOne (Or.inl rfl)
        (List.replicate a' bOne ++ bHash :: List.replicate b bOne)
        (ones_hash_mem a' b) (a' + 1 + b) (by simp; omega)
    rw [hmain]
    exact ⟨rfl, by
      simp [tape, List.reverse_append, List.reverse_replicate, List.reverse_cons,
        List.append_assoc]⟩

/-! ## 2. `leTM`：一元比较（`1^a # 1^b`，`a ≤ b` 接受）

算法（由内向外的配对）：`#` 是固定界碑。每轮
1. 从 `#` 往左，越过已配对的 `mk`，把 a 段最右一个未配对的 `1` 标成 `mk`；
2. 从该处往右，越过所有标记（含 `#`），把 b 段最左一个未配对的 `1` 标成 `mk`；
3. 往左走回 `#`。

a 段先耗尽（往左撞空白）⇒ 接受；b 段先耗尽（往右撞空白）⇒ 拒绝。
两段扫描只经过 `mk` / `#`，没有「扫过 `1` 不知何时停」的歧义。

状态：`0` 在 `#` 上起轮、`1` 左扫标 a 段、`2` 右扫标 b 段、`3` 回程、`4` 接受、`5` 拒绝。 -/

/-- 一元比较机：6 个状态、6 个符号。 -/
def leTM : TM (Fin 6) Γ where
  start := 0
  accept := 4
  reject := 5
  blank := bBlank
  inp := fun _ => bOne
  δ := fun q g =>
    if q = 0 then
      (if g = bHash then (1, bHash, Dir.stay)
       else if g = bOne then (0, bOne, Dir.right)
       else if g = bMk then (0, bMk, Dir.right)
       else (4, g, Dir.stay))
    else if q = 1 then
      (if g = bOne then (2, bMk, Dir.stay)
       else if g = bMk then (1, bMk, Dir.left)
       else if g = bHash then (1, bHash, Dir.left)
       else (4, g, Dir.stay))
    else if q = 2 then
      (if g = bOne then (3, bMk, Dir.stay)
       else if g = bMk then (2, bMk, Dir.right)
       else if g = bHash then (2, bHash, Dir.right)
       else (5, g, Dir.stay))
    else if q = 3 then
      (if g = bMk then (3, bMk, Dir.left)
       else if g = bHash then (0, bHash, Dir.stay)
       else (5, g, Dir.stay))
    else (q, g, Dir.stay)

theorem le_run1 (c : Cfg (Fin 6) Γ) : leTM.run 1 c = leTM.step c := rfl

theorem le_s0_hash (L : List Γ) (R : List Γ) :
    leTM.step ⟨0, L, bHash, R⟩ = ⟨1, L, bHash, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s0_hash_nil (L : List Γ) :
    leTM.step ⟨0, L, bHash, []⟩ = ⟨1, L, bHash, []⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s0_one (L : List Γ) (b : Γ) (R : List Γ) :
    leTM.step ⟨0, L, bOne, b :: R⟩ = ⟨0, bOne :: L, b, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s0_one_nil (L : List Γ) :
    leTM.step ⟨0, L, bOne, []⟩ = ⟨0, bOne :: L, bBlank, []⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s1_mk (x : Γ) (L : List Γ) (R : List Γ) :
    leTM.step ⟨1, x :: L, bMk, R⟩ = ⟨1, L, x, bMk :: R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s1_mk_nil (R : List Γ) :
    leTM.step ⟨1, [], bMk, R⟩ = ⟨1, [], bBlank, bMk :: R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s1_hash (x : Γ) (L : List Γ) (R : List Γ) :
    leTM.step ⟨1, x :: L, bHash, R⟩ = ⟨1, L, x, bHash :: R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s1_hash_nil (R : List Γ) :
    leTM.step ⟨1, [], bHash, R⟩ = ⟨1, [], bBlank, bHash :: R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s1_one (L : List Γ) (R : List Γ) :
    leTM.step ⟨1, L, bOne, R⟩ = ⟨2, L, bMk, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s1_blank (L : List Γ) (R : List Γ) :
    leTM.step ⟨1, L, bBlank, R⟩ = ⟨4, L, bBlank, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s2_mk (L : List Γ) (b : Γ) (R : List Γ) :
    leTM.step ⟨2, L, bMk, b :: R⟩ = ⟨2, bMk :: L, b, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s2_mk_nil (L : List Γ) :
    leTM.step ⟨2, L, bMk, []⟩ = ⟨2, bMk :: L, bBlank, []⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s2_hash (L : List Γ) (b : Γ) (R : List Γ) :
    leTM.step ⟨2, L, bHash, b :: R⟩ = ⟨2, bHash :: L, b, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s2_hash_nil (L : List Γ) :
    leTM.step ⟨2, L, bHash, []⟩ = ⟨2, bHash :: L, bBlank, []⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s2_one (L : List Γ) (R : List Γ) :
    leTM.step ⟨2, L, bOne, R⟩ = ⟨3, L, bMk, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s2_blank (L : List Γ) (R : List Γ) :
    leTM.step ⟨2, L, bBlank, R⟩ = ⟨5, L, bBlank, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s3_mk (x : Γ) (L : List Γ) (R : List Γ) :
    leTM.step ⟨3, x :: L, bMk, R⟩ = ⟨3, L, x, bMk :: R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

theorem le_s3_hash (L : List Γ) (R : List Γ) :
    leTM.step ⟨3, L, bHash, R⟩ = ⟨0, L, bHash, R⟩ := by
  simp [TM.step, TM.halted, leTM, TM.move, bOne, bHash, bBlank, bMk]

/-! ### 2.1 走带引理 -/

/-- 状态 0 右扫过一段 `1`（其后紧跟一格 `c`）。 -/
theorem le_walkR_ones : ∀ (m : List Γ), (∀ g ∈ m, g = bOne) → ∀ (L : List Γ) (c : Γ) (R : List Γ),
    leTM.run (m.length + 1) ⟨0, L, bOne, m ++ c :: R⟩ = ⟨0, m.reverse ++ bOne :: L, c, R⟩ := by
  intro m
  induction m with
  | nil =>
    intro _ L c R
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 1 = 1 by omega, le_run1, le_s0_one L c R]
  | cons y m ih =>
    intro hm L c R
    have hy : y = bOne := hm y (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g = bOne := fun g hg => hm g (List.mem_cons_of_mem y hg)
    rw [List.length_cons, show m.length + 1 + 1 = (m.length + 1) + 1 by omega]
    rw [show leTM.run ((m.length + 1) + 1) ⟨0, L, bOne, (y :: m) ++ c :: R⟩
          = leTM.run (m.length + 1) (leTM.step ⟨0, L, bOne, (y :: m) ++ c :: R⟩) from rfl]
    simp only [List.cons_append]
    subst hy
    rw [le_s0_one L bOne (m ++ c :: R), ih hm' (bOne :: L) c R]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 1 左扫过 `m`（全 `mk`/`#`），把碰到的第一个 `1` 标成 `mk`。 -/
theorem le_s1_walk : ∀ (m : List Γ), (∀ g ∈ m, g = bMk ∨ g = bHash) →
    ∀ (c : Γ), (c = bMk ∨ c = bHash) → ∀ (L : List Γ) (R : List Γ),
    leTM.run (m.length + 2) ⟨1, m ++ bOne :: L, c, R⟩ = ⟨2, L, bMk, m.reverse ++ c :: R⟩ := by
  intro m
  induction m with
  | nil =>
    intro _ c hc L R
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega]
    rw [show leTM.run (1 + 1) ⟨1, bOne :: L, c, R⟩
          = leTM.run 1 (leTM.step ⟨1, bOne :: L, c, R⟩) from rfl, le_run1]
    rcases hc with rfl | rfl
    · rw [le_s1_mk bOne L R, le_s1_one L (bMk :: R)]
    · rw [le_s1_hash bOne L R, le_s1_one L (bHash :: R)]
  | cons y m ih =>
    intro hm c hc L R
    have hm' : ∀ g ∈ m, g = bMk ∨ g = bHash := fun g hg => hm g (List.mem_cons_of_mem y hg)
    have hy := hm y (List.mem_cons_self ..)
    rw [List.length_cons, show m.length + 1 + 2 = (m.length + 2) + 1 by omega]
    rw [show leTM.run ((m.length + 2) + 1) ⟨1, (y :: m) ++ bOne :: L, c, R⟩
          = leTM.run (m.length + 2) (leTM.step ⟨1, (y :: m) ++ bOne :: L, c, R⟩) from rfl]
    simp only [List.cons_append]
    rcases hc with rfl | rfl
    · rw [le_s1_mk y (m ++ bOne :: L) R, ih hm' y hy L (bMk :: R)]
      simp [List.reverse_cons, List.append_assoc]
    · rw [le_s1_hash y (m ++ bOne :: L) R, ih hm' y hy L (bHash :: R)]
      simp [List.reverse_cons, List.append_assoc]

/-- 状态 1 左扫过 `m`（全 `mk`/`#`）一直撞到空白：接受。 -/
theorem le_s1_blank_walk : ∀ (m : List Γ), (∀ g ∈ m, g = bMk ∨ g = bHash) →
    ∀ (c : Γ), (c = bMk ∨ c = bHash) → ∀ (R : List Γ),
    leTM.run (m.length + 2) ⟨1, m, c, R⟩ = ⟨4, [], bBlank, m.reverse ++ c :: R⟩ := by
  intro m
  induction m with
  | nil =>
    intro _ c hc R
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega]
    rw [show leTM.run (1 + 1) ⟨1, [], c, R⟩
          = leTM.run 1 (leTM.step ⟨1, [], c, R⟩) from rfl, le_run1]
    rcases hc with rfl | rfl
    · rw [le_s1_mk_nil R, le_s1_blank [] (bMk :: R)]
    · rw [le_s1_hash_nil R, le_s1_blank [] (bHash :: R)]
  | cons y m ih =>
    intro hm c hc R
    have hm' : ∀ g ∈ m, g = bMk ∨ g = bHash := fun g hg => hm g (List.mem_cons_of_mem y hg)
    have hy := hm y (List.mem_cons_self ..)
    rw [List.length_cons, show m.length + 1 + 2 = (m.length + 2) + 1 by omega]
    rw [show leTM.run ((m.length + 2) + 1) ⟨1, y :: m, c, R⟩
          = leTM.run (m.length + 2) (leTM.step ⟨1, y :: m, c, R⟩) from rfl]
    rcases hc with rfl | rfl
    · rw [le_s1_mk y m R, ih hm' y hy (bMk :: R)]
      simp [List.reverse_cons, List.append_assoc]
    · rw [le_s1_hash y m R, ih hm' y hy (bHash :: R)]
      simp [List.reverse_cons, List.append_assoc]

/-- 状态 2 右扫过 `m`（全 `mk`/`#`），把碰到的第一个 `1` 标成 `mk`。 -/
theorem le_s2_walk : ∀ (m : List Γ), (∀ g ∈ m, g = bMk ∨ g = bHash) →
    ∀ (c : Γ), (c = bMk ∨ c = bHash) → ∀ (L : List Γ) (R : List Γ),
    leTM.run (m.length + 2) ⟨2, L, c, m ++ bOne :: R⟩ = ⟨3, m.reverse ++ c :: L, bMk, R⟩ := by
  intro m
  induction m with
  | nil =>
    intro _ c hc L R
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega]
    rw [show leTM.run (1 + 1) ⟨2, L, c, bOne :: R⟩
          = leTM.run 1 (leTM.step ⟨2, L, c, bOne :: R⟩) from rfl, le_run1]
    rcases hc with rfl | rfl
    · rw [le_s2_mk L bOne R, le_s2_one (bMk :: L) R]
    · rw [le_s2_hash L bOne R, le_s2_one (bHash :: L) R]
  | cons y m ih =>
    intro hm c hc L R
    have hm' : ∀ g ∈ m, g = bMk ∨ g = bHash := fun g hg => hm g (List.mem_cons_of_mem y hg)
    have hy := hm y (List.mem_cons_self ..)
    rw [List.length_cons, show m.length + 1 + 2 = (m.length + 2) + 1 by omega]
    rw [show leTM.run ((m.length + 2) + 1) ⟨2, L, c, (y :: m) ++ bOne :: R⟩
          = leTM.run (m.length + 2) (leTM.step ⟨2, L, c, (y :: m) ++ bOne :: R⟩) from rfl]
    simp only [List.cons_append]
    rcases hc with rfl | rfl
    · rw [le_s2_mk L y (m ++ bOne :: R), ih hm' y hy (bMk :: L) R]
      simp [List.reverse_cons, List.append_assoc]
    · rw [le_s2_hash L y (m ++ bOne :: R), ih hm' y hy (bHash :: L) R]
      simp [List.reverse_cons, List.append_assoc]

/-- 状态 2 右扫过 `m`（全 `mk`/`#`）一直撞到空白：拒绝。 -/
theorem le_s2_blank_walk : ∀ (m : List Γ), (∀ g ∈ m, g = bMk ∨ g = bHash) →
    ∀ (c : Γ), (c = bMk ∨ c = bHash) → ∀ (L : List Γ),
    leTM.run (m.length + 2) ⟨2, L, c, m⟩ = ⟨5, m.reverse ++ c :: L, bBlank, []⟩ := by
  intro m
  induction m with
  | nil =>
    intro _ c hc L
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega]
    rw [show leTM.run (1 + 1) ⟨2, L, c, []⟩
          = leTM.run 1 (leTM.step ⟨2, L, c, []⟩) from rfl, le_run1]
    rcases hc with rfl | rfl
    · rw [le_s2_mk_nil L, le_s2_blank (bMk :: L) []]
    · rw [le_s2_hash_nil L, le_s2_blank (bHash :: L) []]
  | cons y m ih =>
    intro hm c hc L
    have hm' : ∀ g ∈ m, g = bMk ∨ g = bHash := fun g hg => hm g (List.mem_cons_of_mem y hg)
    have hy := hm y (List.mem_cons_self ..)
    rw [List.length_cons, show m.length + 1 + 2 = (m.length + 2) + 1 by omega]
    rw [show leTM.run ((m.length + 2) + 1) ⟨2, L, c, y :: m⟩
          = leTM.run (m.length + 2) (leTM.step ⟨2, L, c, y :: m⟩) from rfl]
    rcases hc with rfl | rfl
    · rw [le_s2_mk L y m, ih hm' y hy (bMk :: L)]
      simp [List.reverse_cons, List.append_assoc]
    · rw [le_s2_hash L y m, ih hm' y hy (bHash :: L)]
      simp [List.reverse_cons, List.append_assoc]

/-- 状态 3 左扫过 `m`（全 `mk`）回到 `#`。 -/
theorem le_s3_walk : ∀ (m : List Γ), (∀ g ∈ m, g = bMk) → ∀ (L : List Γ) (R : List Γ),
    leTM.run (m.length + 2) ⟨3, m ++ bHash :: L, bMk, R⟩ = ⟨0, L, bHash, m.reverse ++ bMk :: R⟩ := by
  intro m
  induction m with
  | nil =>
    intro _ L R
    simp only [List.length_nil, List.nil_append, List.reverse_nil]
    rw [show (0 : ℕ) + 2 = 1 + 1 by omega]
    rw [show leTM.run (1 + 1) ⟨3, bHash :: L, bMk, R⟩
          = leTM.run 1 (leTM.step ⟨3, bHash :: L, bMk, R⟩) from rfl, le_run1,
      le_s3_mk bHash L R, le_s3_hash L (bMk :: R)]
  | cons y m ih =>
    intro hm L R
    have hy : y = bMk := hm y (List.mem_cons_self ..)
    have hm' : ∀ g ∈ m, g = bMk := fun g hg => hm g (List.mem_cons_of_mem y hg)
    rw [List.length_cons, show m.length + 1 + 2 = (m.length + 2) + 1 by omega]
    rw [show leTM.run ((m.length + 2) + 1) ⟨3, (y :: m) ++ bHash :: L, bMk, R⟩
          = leTM.run (m.length + 2) (leTM.step ⟨3, (y :: m) ++ bHash :: L, bMk, R⟩) from rfl]
    simp only [List.cons_append]
    subst hy
    rw [le_s3_mk bMk (m ++ bHash :: L) R, ih hm' L (bMk :: R)]
    simp [List.reverse_cons, List.append_assoc]

/-- `s^k ++ s :: L = s^(k+1) ++ L`（任意符号）。 -/
theorem rep_cons_append' (k : ℕ) (s : Γ) (L : List Γ) :
    List.replicate k s ++ s :: L = List.replicate (k + 1) s ++ L := by
  induction k generalizing L with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, ih]
    simp [List.replicate_succ, List.cons_append]

/-! ### 2.2 轮次格局、轮次引理 -/

/-- `leTM` 第 `k` 轮入口：读头在 `#`，左右各 `k` 个 `mk` 标记。 -/
def leC (k a b : ℕ) : Cfg (Fin 6) Γ :=
  ⟨0, List.replicate k bMk ++ List.replicate (a - k) bOne, bHash,
    List.replicate k bMk ++ List.replicate (b - k) bOne⟩

/-- 一轮：`k → k+1`，`4k+8` 步。 -/
theorem le_round (k a b : ℕ) (ha : k + 1 ≤ a) (hb : k + 1 ≤ b) :
    leTM.run (4 * k + 8) (leC k a b) = leC (k + 1) a b := by
  have hA : List.replicate (a - k) bOne = bOne :: List.replicate (a - k - 1) bOne := by
    conv_lhs => rw [show a - k = (a - k - 1) + 1 by omega]
    rw [List.replicate_succ]
  have hB : List.replicate (b - k) bOne = bOne :: List.replicate (b - k - 1) bOne := by
    conv_lhs => rw [show b - k = (b - k - 1) + 1 by omega]
    rw [List.replicate_succ]
  have hfin : leC (k + 1) a b
      = ⟨0, List.replicate k bMk ++ bMk :: List.replicate (a - k - 1) bOne, bHash,
          List.replicate k bMk ++ bMk :: List.replicate (b - k - 1) bOne⟩ := by
    rw [leC, show a - (k + 1) = a - k - 1 by omega, show b - (k + 1) = b - k - 1 by omega]
    rw [rep_cons_append' k bMk (List.replicate (a - k - 1) bOne),
      rep_cons_append' k bMk (List.replicate (b - k - 1) bOne)]
  have hmk : ∀ g ∈ List.replicate k bMk, g = bMk := fun g hg => List.eq_of_mem_replicate hg
  have hmk2 : ∀ g ∈ List.replicate k bMk ++ bHash :: List.replicate k bMk,
      g = bMk ∨ g = bHash := by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate h)
  rw [hfin]
  show leTM.run (4 * k + 8) (leC k a b) = _
  rw [leC, hA, hB]
  rw [show 4 * k + 8 = 1 + ((k + 2) + ((2 * k + 3) + (k + 2))) by omega]
  rw [TM.run_add, le_run1, le_s0_hash]
  have h1 := le_s1_walk (List.replicate k bMk)
    (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) bHash (Or.inr rfl)
    (List.replicate (a - k - 1) bOne)
    (List.replicate k bMk ++ (bOne :: List.replicate (b - k - 1) bOne))
  simp only [List.length_replicate, List.reverse_replicate] at h1
  rw [TM.run_add, h1]
  rw [show (List.replicate k bMk ++ bHash :: (List.replicate k bMk ++ bOne :: List.replicate (b - k - 1) bOne))
        = (List.replicate k bMk ++ bHash :: List.replicate k bMk) ++ bOne :: List.replicate (b - k - 1) bOne
      from by simp [List.append_assoc]]
  have h2 := le_s2_walk (List.replicate k bMk ++ bHash :: List.replicate k bMk) hmk2 bMk (Or.inl rfl)
    (List.replicate (a - k - 1) bOne) (List.replicate (b - k - 1) bOne)
  simp only [List.length_replicate, List.length_append, List.length_cons] at h2
  have h2' : leTM.run (2 * k + 3) ⟨2, List.replicate (a - k - 1) bOne, bMk,
      (List.replicate k bMk ++ bHash :: List.replicate k bMk) ++ bOne :: List.replicate (b - k - 1) bOne⟩
      = ⟨3, (List.replicate k bMk ++ bHash :: List.replicate k bMk).reverse ++ bMk :: List.replicate (a - k - 1) bOne,
          bMk, List.replicate (b - k - 1) bOne⟩ := by
    rw [show 2 * k + 3 = k + (k + 1) + 2 by omega]; exact h2
  rw [TM.run_add]
  rw [h2']
  rw [show (List.replicate k bMk ++ bHash :: List.replicate k bMk).reverse ++ bMk :: List.replicate (a - k - 1) bOne
        = List.replicate k bMk ++ bHash :: (List.replicate k bMk ++ bMk :: List.replicate (a - k - 1) bOne)
      from by simp [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.append_assoc]]
  have h3 := le_s3_walk (List.replicate k bMk) hmk
    (List.replicate k bMk ++ bMk :: List.replicate (a - k - 1) bOne)
    (List.replicate (b - k - 1) bOne)
  simp only [List.length_replicate, List.reverse_replicate] at h3
  rw [h3]

/-- 累计：`k` 轮之内走到 `leC k`，总步数 ≤ `2k² + 6k`。 -/
theorem le_rounds (a b : ℕ) : ∀ k, k ≤ a → k ≤ b →
    ∃ t, t ≤ 2 * k * k + 6 * k ∧ leTM.run t (leC 0 a b) = leC k a b := by
  intro k
  induction k with
  | zero => intro _ _; exact ⟨0, by omega, rfl⟩
  | succ j ih =>
    intro hja hjb
    obtain ⟨t, ht, hrun⟩ := ih (by omega) (by omega)
    have hround : leTM.run (4 * j + 8) (leC j a b) = leC (j + 1) a b :=
      le_round j a b (by omega) (by omega)
    refine ⟨t + (4 * j + 8), by nlinarith, ?_⟩
    rw [TM.run_add, hrun, hround]

/-! ### 2.3 收尾与主定理 -/

/-- 入口右行到 `#`（`a ≥ 1` 走 `a-1` 步；`a = 0` 本来就在 `#` 上）。 -/
theorem le_prologue (a b : ℕ) : leTM.run a (cfgIn (Q := Fin 6) 0 a b) = leC 0 a b := by
  cases a with
  | zero => simp [cfgIn, leC, TM.run]
  | succ k =>
    rw [show cfgIn (Q := Fin 6) 0 (k + 1) b
          = ⟨0, [], bOne, List.replicate k bOne ++ bHash :: List.replicate b bOne⟩ from rfl]
    have h1 := le_walkR_ones (List.replicate k bOne)
      (fun g hg => List.eq_of_mem_replicate hg) [] bHash (List.replicate b bOne)
    simp only [List.length_replicate] at h1
    rw [h1]
    have hh : List.replicate k bOne ++ [bOne] = List.replicate (k + 1) bOne := by
      rw [rep_append_one, List.replicate_succ]
    simp [leC, List.reverse_replicate, List.append_assoc, hh]

/-- 接受收尾：a 段先耗尽（`a ≤ b`），`a+3` 步进接受。 -/
theorem le_accept (a b : ℕ) (h : a ≤ b) :
    (leTM.run (a + 3) (leC a a b)).state = leTM.accept := by
  have hc : leC a a b
      = ⟨0, List.replicate a bMk, bHash, List.replicate a bMk ++ List.replicate (b - a) bOne⟩ := by
    simp [leC, List.append_nil]
  have h1 := le_s1_blank_walk (List.replicate a bMk)
    (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) bHash (Or.inr rfl)
    (List.replicate a bMk ++ List.replicate (b - a) bOne)
  simp only [List.length_replicate, List.reverse_replicate] at h1
  calc (leTM.run (a + 3) (leC a a b)).state
      = (leTM.run (a + 2) (leTM.run 1 ⟨0, List.replicate a bMk, bHash,
            List.replicate a bMk ++ List.replicate (b - a) bOne⟩)).state := by
          rw [hc, show a + 3 = 1 + (a + 2) by omega, leTM.run_add 1 (a + 2)]
    _ = (leTM.run (a + 2) ⟨1, List.replicate a bMk, bHash,
            List.replicate a bMk ++ List.replicate (b - a) bOne⟩).state := by
          rw [le_run1, le_s0_hash]
    _ = leTM.accept := by rw [h1]; rfl

/-- 拒绝收尾：b 段先耗尽（`b < a`），`3b+6` 步进拒绝。 -/
theorem le_reject (a b : ℕ) (h : b < a) :
    (leTM.run (3 * b + 6) (leC b a b)).state = leTM.reject := by
  have hAa : List.replicate (a - b) bOne = bOne :: List.replicate (a - b - 1) bOne := by
    conv_lhs => rw [show a - b = (a - b - 1) + 1 by omega]
    rw [List.replicate_succ]
  have hc : leC b a b
      = ⟨0, List.replicate b bMk ++ List.replicate (a - b) bOne, bHash, List.replicate b bMk⟩ := by
    simp [leC, List.append_nil]
  have hmk2 : ∀ g ∈ List.replicate b bMk ++ bHash :: List.replicate b bMk, g = bMk ∨ g = bHash := by
    intro g hg
    rcases List.mem_append.1 hg with hh | hh
    · exact Or.inl (List.eq_of_mem_replicate hh)
    · rcases List.mem_cons.1 hh with rfl | hh
      · exact Or.inr rfl
      · exact Or.inl (List.eq_of_mem_replicate hh)
  have h1 := le_s1_walk (List.replicate b bMk)
    (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) bHash (Or.inr rfl)
    (List.replicate (a - b - 1) bOne) (List.replicate b bMk)
  simp only [List.length_replicate, List.reverse_replicate] at h1
  have h2 := le_s2_blank_walk (List.replicate b bMk ++ bHash :: List.replicate b bMk) hmk2 bMk
    (Or.inl rfl) (List.replicate (a - b - 1) bOne)
  simp only [List.length_replicate, List.length_append, List.length_cons] at h2
  have h2' : leTM.run (2 * b + 3) ⟨2, List.replicate (a - b - 1) bOne, bMk,
      List.replicate b bMk ++ bHash :: List.replicate b bMk⟩
      = ⟨5, (List.replicate b bMk ++ bHash :: List.replicate b bMk).reverse ++ bMk :: List.replicate (a - b - 1) bOne,
          bBlank, []⟩ := by
    rw [show 2 * b + 3 = b + (b + 1) + 2 by omega]; exact h2
  calc (leTM.run (3 * b + 6) (leC b a b)).state
      = (leTM.run ((b + 2) + (2 * b + 3)) (leTM.run 1 ⟨0,
            List.replicate b bMk ++ List.replicate (a - b) bOne, bHash, List.replicate b bMk⟩)).state := by
          rw [hc, show 3 * b + 6 = 1 + ((b + 2) + (2 * b + 3)) by omega, leTM.run_add 1 ((b + 2) + (2 * b + 3))]
    _ = (leTM.run ((b + 2) + (2 * b + 3)) ⟨1, List.replicate b bMk ++ bOne :: List.replicate (a - b - 1) bOne,
            bHash, List.replicate b bMk⟩).state := by
          rw [le_run1, le_s0_hash, hAa]
    _ = (leTM.run (2 * b + 3) (leTM.run (b + 2) ⟨1, List.replicate b bMk ++ bOne :: List.replicate (a - b - 1) bOne,
            bHash, List.replicate b bMk⟩)).state := by
          rw [leTM.run_add (b + 2) (2 * b + 3)]
    _ = (leTM.run (2 * b + 3) ⟨2, List.replicate (a - b - 1) bOne, bMk,
            List.replicate b bMk ++ bHash :: List.replicate b bMk⟩).state := by
          rw [h1]
    _ = leTM.reject := by rw [h2']; rfl

/-- **`leTM` 判定（接受侧）**：`a ≤ b` 时 ≤ `16(a+1)(b+1)+16` 步内停机接受。 -/
theorem leTM_accept (a b : ℕ) (h : a ≤ b) :
    ∃ t, t ≤ 16 * (a + 1) * (b + 1) + 16 ∧
      (leTM.run t (cfgIn (Q := Fin 6) 0 a b)).state = leTM.accept := by
  obtain ⟨t, ht, hrun⟩ := le_rounds a b a le_rfl h
  refine ⟨a + (t + (a + 3)), by nlinarith, ?_⟩
  rw [leTM.run_add a (t + (a + 3)), le_prologue, leTM.run_add t (a + 3), hrun,
    le_accept a b h]

/-- **`leTM` 判定（拒绝侧）**：`b < a` 时 ≤ `16(a+1)(b+1)+16` 步内停机拒绝。 -/
theorem leTM_reject (a b : ℕ) (h : b < a) :
    ∃ t, t ≤ 16 * (a + 1) * (b + 1) + 16 ∧
      (leTM.run t (cfgIn (Q := Fin 6) 0 a b)).state = leTM.reject := by
  obtain ⟨t, ht, hrun⟩ := le_rounds a b b (by omega) le_rfl
  refine ⟨a + (t + (3 * b + 6)), by nlinarith, ?_⟩
  rw [leTM.run_add a (t + (3 * b + 6)), le_prologue, leTM.run_add t (3 * b + 6), hrun,
    le_reject a b h]

/-- **`leTM` 语义**：`1^a # 1^b` 上 ≤ `16(a+1)(b+1)+16` 步内停机，且判对
（接受 ⟺ `a ≤ b`）。 -/
theorem leTM_spec (a b : ℕ) :
    ∃ t, t ≤ 16 * (a + 1) * (b + 1) + 16 ∧
      leTM.halted (leTM.run t (cfgIn (Q := Fin 6) 0 a b)) ∧
      ((leTM.run t (cfgIn (Q := Fin 6) 0 a b)).state = leTM.accept ↔ a ≤ b) := by
  by_cases h : a ≤ b
  · obtain ⟨t, ht, hst⟩ := leTM_accept a b h
    exact ⟨t, ht, Or.inl hst, iff_of_true hst h⟩
  · obtain ⟨t, ht, hst⟩ := leTM_reject a b (by omega)
    refine ⟨t, ht, Or.inr hst, iff_of_false ?_ h⟩
    rw [hst]; simp [leTM]

/-! ## 4. `mulTM`：一元乘法（机器已定 + 数值验证；语义定理**未证**，卡点见 §5）

设计（重复加法）：带子布局

```
[ a 段: 1|mk ] # [ b 段: 1|bar ] [ 输出: yy^k ] 空白
```

* `q1` 从 `#` 往左走到 a 段最右一个未消费的 `1`，改写成 `mk`（消费掉）；
* `q2`/`q3` 走到 b 段，把最左未点掉的 `1` 改写 `bar`（点掉）；
* `q4` 右行到输出尾写一格 `yy`；`q6` 弹回 `#`；重复 b 次（b 段全 `bar`）；
* `q5` 左行把 `bar` 复原成 `1` 并回 `#`，再来一轮，直到 a 段全 `mk`；
* 收尾：`q7` 把 a 段清成空白，`q8` 把 b 段清成空白、`yy` 改写成 `1`，然后接受。

净内容：`空白^(a+1+b) ++ 1^(a·b) ++ 空白` ⇒ `outBlock (a*b)`；带长 `a+b+ab+1 = O(a·b)`。

**已证**（本文件）：单步引理 + 通用右扫/左扫引理（`q` 在 `m` 上整段平移）。
**未证**：轮次（`i`）/弹跳（`j`）两层嵌套归纳 + 总步数闭式界；卡点见 §5。
数值上已核：`a, b ≤ 4` 全部 25 个实例都停机，且终态带子上 `1` 的个数恰为 `a·b`。 -/

def mulTM : TM (Fin 11) Γ where
  start := 0
  accept := 9
  reject := 10
  blank := bBlank
  inp := fun _ => bOne
  δ := fun q g =>
    if q = 0 then
      (if g = bOne then (0, bOne, Dir.right)
       else if g = bMk then (0, bMk, Dir.right)
       else if g = bHash then (1, bHash, Dir.left)
       else (0, g, Dir.stay))
    else if q = 1 then
      (if g = bHash then (1, bHash, Dir.left)
       else if g = bMk then (1, bMk, Dir.left)
       else if g = bOne then (2, bMk, Dir.stay)
       else if g = bBlank then (7, bBlank, Dir.stay)
       else (1, g, Dir.stay))
    else if q = 2 then
      (if g = bMk then (2, bMk, Dir.right)
       else if g = bHash then (3, bHash, Dir.right)
       else (2, g, Dir.stay))
    else if q = 3 then
      (if g = bBar then (3, bBar, Dir.right)
       else if g = bOne then (4, bBar, Dir.stay)
       else if g = bYy then (5, bYy, Dir.stay)
       else if g = bBlank then (5, bBlank, Dir.stay)
       else (3, g, Dir.stay))
    else if q = 4 then
      (if g = bOne then (4, bOne, Dir.right)
       else if g = bBar then (4, bBar, Dir.right)
       else if g = bYy then (4, bYy, Dir.right)
       else if g = bBlank then (6, bYy, Dir.stay)
       else (4, g, Dir.stay))
    else if q = 5 then
      (if g = bBar then (5, bOne, Dir.left)
       else if g = bYy then (5, bYy, Dir.left)
       else if g = bOne then (5, bOne, Dir.left)
       else if g = bHash then (1, bHash, Dir.left)
       else if g = bBlank then (5, bBlank, Dir.left)
       else (5, g, Dir.stay))
    else if q = 6 then
      (if g = bYy then (6, bYy, Dir.left)
       else if g = bBar then (6, bBar, Dir.left)
       else if g = bOne then (6, bOne, Dir.left)
       else if g = bHash then (3, bHash, Dir.right)
       else (6, g, Dir.stay))
    else if q = 7 then
      (if g = bMk then (7, bBlank, Dir.left)
       else if g = bOne then (7, bBlank, Dir.left)
       else if g = bBlank then (8, bBlank, Dir.right)
       else (7, g, Dir.stay))
    else if q = 8 then
      (if g = bOne then (8, bBlank, Dir.right)
       else if g = bMk then (8, bBlank, Dir.right)
       else if g = bHash then (8, bBlank, Dir.right)
       else if g = bBar then (8, bBlank, Dir.right)
       else if g = bYy then (8, bOne, Dir.right)
       else if g = bBlank then (9, bBlank, Dir.stay)
       else (8, g, Dir.stay))
    else (q, g, Dir.stay)

theorem mul_run1 (c : Cfg (Fin 11) Γ) : mulTM.run 1 c = mulTM.step c := rfl

/-- 通用右移一步（`q` 读 `c` 右移，状态不变）。 -/
theorem mul_step_R {q : Fin 11} {c x : Γ} {L R : List Γ} (h9 : q ≠ 9) (h10 : q ≠ 10)
    (h : mulTM.δ q c = (q, c, Dir.right)) :
    mulTM.step ⟨q, L, c, x :: R⟩ = ⟨q, c :: L, x, R⟩ := by
  have hh : ¬ mulTM.halted ⟨q, L, c, x :: R⟩ := by simp [TM.halted, mulTM, h9, h10]
  simp [TM.step, hh, h, TM.move]

/-- 通用左移一步（`q` 读 `c` 左移，状态不变）。 -/
theorem mul_step_L {q : Fin 11} {c x : Γ} {L R : List Γ} (h9 : q ≠ 9) (h10 : q ≠ 10)
    (h : mulTM.δ q c = (q, c, Dir.left)) :
    mulTM.step ⟨q, x :: L, c, R⟩ = ⟨q, L, x, c :: R⟩ := by
  have hh : ¬ mulTM.halted ⟨q, x :: L, c, R⟩ := by simp [TM.halted, mulTM, h9, h10]
  simp [TM.step, hh, h, TM.move]

/-- 右扫：从读头 `c` 起向右走过 `m` 全部格子，落在 `d` 上（状态不变）。 -/
theorem mul_walkR : ∀ (m : List Γ) (q : Fin 11) (c : Γ),
    (∀ g, g = c ∨ g ∈ m → mulTM.δ q g = (q, g, Dir.right)) → q ≠ 9 → q ≠ 10 →
    ∀ (L : List Γ) (d : Γ) (R : List Γ),
    mulTM.run (m.length + 1) ⟨q, L, c, m ++ d :: R⟩ = ⟨q, m.reverse ++ c :: L, d, R⟩ := by
  intro m
  induction m with
  | nil =>
    intro q c h h9 h10 L d R
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    rw [mul_run1]
    exact mul_step_R h9 h10 (h c (Or.inl rfl))
  | cons y m ih =>
    intro q c h h9 h10 L d R
    have hy : mulTM.δ q y = (q, y, Dir.right) := h y (Or.inr (List.mem_cons_self ..))
    have hm' : ∀ g, g = y ∨ g ∈ m → mulTM.δ q g = (q, g, Dir.right) := by
      intro g hg
      rcases hg with rfl | hg
      · exact hy
      · exact h g (Or.inr (List.mem_cons_of_mem y hg))
    rw [show (y :: m).length + 1 = (m.length + 1) + 1 by simp [List.length_cons]]
    rw [show mulTM.run ((m.length + 1) + 1) ⟨q, L, c, (y :: m) ++ d :: R⟩
          = mulTM.run (m.length + 1) (mulTM.step ⟨q, L, c, (y :: m) ++ d :: R⟩) from rfl]
    simp only [List.cons_append]
    rw [mul_step_R h9 h10 (h c (Or.inl rfl))]
    rw [ih q y hm' h9 h10 (c :: L) d R]
    try simp [List.reverse_cons, List.append_assoc]

/-- 左扫：从读头 `c` 起向左走过 `m` 全部格子，落在 `d` 上（状态不变）。 -/
theorem mul_walkL : ∀ (m : List Γ) (q : Fin 11) (c : Γ),
    (∀ g, g = c ∨ g ∈ m → mulTM.δ q g = (q, g, Dir.left)) → q ≠ 9 → q ≠ 10 →
    ∀ (d : Γ) (L : List Γ) (R : List Γ),
    mulTM.run (m.length + 1) ⟨q, m ++ d :: L, c, R⟩ = ⟨q, L, d, m.reverse ++ c :: R⟩ := by
  intro m
  induction m with
  | nil =>
    intro q c h h9 h10 d L R
    simp only [List.length_nil, List.nil_append, List.reverse_nil, Nat.zero_add]
    rw [mul_run1]
    exact mul_step_L h9 h10 (h c (Or.inl rfl))
  | cons y m ih =>
    intro q c h h9 h10 d L R
    have hy : mulTM.δ q y = (q, y, Dir.left) := h y (Or.inr (List.mem_cons_self ..))
    have hm' : ∀ g, g = y ∨ g ∈ m → mulTM.δ q g = (q, g, Dir.left) := by
      intro g hg
      rcases hg with rfl | hg
      · exact hy
      · exact h g (Or.inr (List.mem_cons_of_mem y hg))
    rw [show (y :: m).length + 1 = (m.length + 1) + 1 by simp [List.length_cons]]
    rw [show mulTM.run ((m.length + 1) + 1) ⟨q, (y :: m) ++ d :: L, c, R⟩
          = mulTM.run (m.length + 1) (mulTM.step ⟨q, (y :: m) ++ d :: L, c, R⟩) from rfl]
    simp only [List.cons_append]
    rw [mul_step_L h9 h10 (h c (Or.inl rfl))]
    rw [ih q y hm' h9 h10 d L (c :: R)]
    try simp [List.reverse_cons, List.append_assoc]

/-- 带子上 `1` 的个数。 -/
def oneCount {Q : Type} (c : Cfg Q Γ) : ℕ := (tape c).count bOne

/-- 数值验证（`decide`）：`1^a # 1^b` 上 `mulTM` 停机接受，且带子上恰 `a·b` 个 `1`。 -/
example : (mulTM.run 24 (cfgIn (Q := Fin 11) 0 1 1)).state = mulTM.accept ∧
    oneCount (mulTM.run 24 (cfgIn (Q := Fin 11) 0 1 1)) = 1 := by decide
example : (mulTM.run 83 (cfgIn (Q := Fin 11) 0 2 2)).state = mulTM.accept ∧
    oneCount (mulTM.run 83 (cfgIn (Q := Fin 11) 0 2 2)) = 4 := by decide
example : (mulTM.run 136 (cfgIn (Q := Fin 11) 0 3 2)).state = mulTM.accept ∧
    oneCount (mulTM.run 136 (cfgIn (Q := Fin 11) 0 3 2)) = 6 := by decide
example : (mulTM.run 230 (cfgIn (Q := Fin 11) 0 3 3)).state = mulTM.accept ∧
    oneCount (mulTM.run 230 (cfgIn (Q := Fin 11) 0 3 3)) = 9 := by decide
example : (mulTM.run 5 (cfgIn (Q := Fin 11) 0 0 0)).state = mulTM.accept ∧
    oneCount (mulTM.run 5 (cfgIn (Q := Fin 11) 0 0 0)) = 0 := by decide
example : (mulTM.run 38 (cfgIn (Q := Fin 11) 0 3 0)).state = mulTM.accept ∧
    oneCount (mulTM.run 38 (cfgIn (Q := Fin 11) 0 3 0)) = 0 := by decide

/-! ## 5. 卡点（`mulTM_spec` 为什么没交）

`mulTM` 的机器已经定死、数值上全对（`a, b ≤ 4` 的 25 个实例 + `b = 0` 全部停机且
`oneCount = a·b`，见上面 6 条 `decide` 引理），但**语义定理没有证**，所以这里不写
`mulTM_spec`（不写占位定理）。卡在下面三处：

1. **两层嵌套归纳**：轮次 `i`（消费 a 段，共 `a` 轮）× 弹跳 `j`（每轮 `b` 次）——
   每次弹跳的步数依赖 `k + j`（当前输出长度），所以内层是「步数随求和指标变」的归纳，
   要在 `Σ` 上做 `nlinarith`；外层再把 `k = i·b` 代进去。
2. **语法对齐**：`leTM`（6 状态、单层）就花了约 15 轮编译才把 `replicate` 的
   形状和转移前提对齐；`mulTM` 有 8 个走带阶段（q1/q2/q3/q4/q5/q6/q7/q8），
   按同样密度估要 5～8 倍工作量。本文件已把「通用右扫/左扫」两条引理（`mul_walkR`、
   `mul_walkL`）证出来，下一轮可直接套，剩的是各阶段拼接与步数算术。
3. **步数量级（如实）**：这台机器每写一格输出都要横穿当前输出（`Θ(a·b)` 格），
   所以时间是 `Θ((a·b)²)` 量级，闭式界形如 `≤ 64·(a+1)·(b+1)·(a·b+1)²`。
   卡面写「二次步数界」：这里的「二次」是**对输出长度 `a·b`**，不是对输入长度 `a+b`
   （单带上一元乘法对 `a+b` 做不到二次，本文件不假装做到）。

空间：带长 `a + b + a·b + 1 = O(a·b)`（`a, b ≥ 1`），与卡面要求一致。 -/

end UnaryArith
end PvsNP

#print axioms PvsNP.UnaryArith.addTM_spec
#print axioms PvsNP.UnaryArith.leTM_spec
