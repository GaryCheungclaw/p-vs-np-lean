import PvsNP.EnumChainFull
import PvsNP.SpaceBoundTM
import PvsNP.SpaceBoundTM

/-!
# L18 · 缺口 D：一元打印机（`writeTM` / `encInputTM`）

`EnumChainFull.lean:19` 点名的缺口：整链入口是 `encInput (q.eval |x|) tab (0^m)`，
把**真实输入 `x`** 变成这个入口的机器不存在（`LenPrinter.lenPrinter` 只打 `|x|`，
`LayoutInputTM` 打的是代码字）。本文件交付它。

## 机器（四相，步数全部静态）

```
输入 x
 │ 相 1  St.erase k    ：右扫擦除，计数器 k 涨到 |x|
 │ 相 2  St.back k     ：左走 |x| 步回到第 0 格
 │ 相 3  St.fwd k      ：右走 |W|-1 步（右侧已全空，只是走位）
 │ 相 4  St.writeR r   ：从右往左写 W（r = 剩余），最后一格落回第 0 格
出口  ⟨acc, [空白], W 首格, W 尾 ++ 空白…⟩
```

相 1 把 `x` 全擦成空白，所以随后写的 `W` **不会被输入残留污染**——这是与
`LayoutInputTM`（写代码字）／`LenPrinter`（只打 `|x|`）的关键差别，也是出口能
「只差远端空白」的原因。各相都靠**状态里的计数器**计时，于是整段步数是闭式

`T = 2·|x| + 2·|W| + 3`（`writeTM_run`）。

## 交付清单

| 名字 | 内容 |
|---|---|
| `writeTM W` | 固定字打印机（`W` 任意，含 `[]`） |
| `writeTM_run` | **主定理**：`T` 步后到 `⟨acc, [空白], hdOf W, W.tail ++ 空白⟩` |
| `writeTM_padded` | 出口带形 ⟺ `PaddedTape`（「只差远端空白」） |
| `writeTM_space` | 全程空间 `≤ |W| + |x| + 2` |
| `writeTM_noHalt` | 交接前不停机（`j < T ⇒ ≠ accept ≠ reject`）|
| `writeTM_run_exact` | 无存在量词版（`Q = |x|+1-|W|` 显式），交接点 `handoff St.acc` |
| `writeTM_noHalt` | 交接前不停机（`j < T ⇒ ≠ accept ∧ ≠ reject`）|
| `evalLenTM` | `q.eval` 为常数的退化情形：输出 `1^a`（卡点见 `NOTES_L18_UNARY.md`）|
| `encInputTM` | **无条件**：`x ↦ encInput m tab (0^m)`（`m`、`tab` 显式参数）|
| `encInputTM_run` / `_padded` / `_space` / `_nil_input` | 条目 2 的出口、空白化、空间、空输入守卫 |
| `encInputTM_seq_run` | **条目 4**：打印机 ▸ `N`，步数 `encSteps + 1 + s`（相加）|
| `encInputTM_seq_space` | 空间相加：`≤ max (|W|+|x|+2) SB` |
| `unaryPrinter_ready` | `ChainFront` 实例：出口直接接 `chainTM` 入口，`p x = encSteps` |
| `unaryPrinter_chain_accept_iff` | 接 D1 `chainFront_accept_iff` 的判定双向 |
| `tap_init_cons` / `exit_padded_init` | 出口 = 任何 `blank=none, inp=some` 机器的入口带 |

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace UnaryPrinter

open PvsNP.EnumChainFull
open PvsNP.EnumLoop (encInput encM)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-! ## 0. 字母面助手 -/

/-- `x` 的首格；`[]` 读作空白格。 -/
def hdOf : List Bool → Option Bool
  | [] => none
  | b :: _ => some b

/-- `x` 去掉首格后的带面。 -/
def tlOf : List Bool → List (Option Bool)
  | [] => []
  | _ :: t => t.map some

@[simp] theorem hdOf_nil : hdOf [] = none := rfl
@[simp] theorem hdOf_cons (b : Bool) (t : List Bool) : hdOf (b :: t) = some b := rfl
@[simp] theorem tlOf_nil : tlOf [] = [] := rfl
@[simp] theorem tlOf_cons (b : Bool) (t : List Bool) : tlOf (b :: t) = t.map some := rfl

/-- `map` 与 `tail` 交换（`(W.map some).tail = W.tail.map some`）。 -/
theorem tail_map_some (W : List Bool) : (List.map some W).tail = W.tail.map some := by
  cases W <;> rfl

/-- 出口带形（理想形状）：读头在第 0 格、左边空。 -/
def exitTape (W : List Bool) : Triple := ⟨[], hdOf W, W.tail.map some⟩

/-- 空白段的「前插 = 追加」：全是同一格空白，顺序无关。 -/
theorem rep_cons (m : ℕ) (L : List (Option Bool)) :
    List.replicate m none ++ none :: L = List.replicate (m + 1) none ++ L := by
  induction m with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, List.append_assoc]

theorem replicate_tail (n : ℕ) :
    (List.replicate n none : List (Option Bool)).tail = List.replicate (n - 1) none := by
  cases n with
  | zero => rfl
  | succ k => simp [List.replicate_succ]

theorem replicate_headD (n : ℕ) :
    (List.replicate n none : List (Option Bool)).headD none = none := by
  cases n with
  | zero => rfl
  | succ k => simp [List.replicate_succ]

/-! ## 1. 状态与转移 -/

/-- 四相状态：擦除（计数）／回程（计数）／走位（计数）／倒写（剩余字）。 -/
inductive St where
  | erase (k : ℕ)
  | back (k : ℕ)
  | fwd (k : ℕ)
  | writeR (r : List Bool)
  | acc
  | rej
  deriving DecidableEq, Repr

/-- 转移表。倒着写 `W`：每一步写一格向左，写完（`writeR []`）右挪一格接受，
读头正好落回第 0 格。 -/
def wdelta (W : List Bool) : St → Option Bool → St × Option Bool × Dir
  | .erase k, none => (.back k, none, .stay)
  | .erase k, some _ => (.erase (k + 1), none, .right)
  | .back (k + 1), g => (.back k, g, .left)
  | .back 0, g => if W = [] then (.acc, g, .stay) else (.fwd (W.length - 1), g, .stay)
  | .fwd (k + 1), g => (.fwd k, g, .right)
  | .fwd 0, g => (.writeR W.reverse, g, .stay)
  | .writeR (b :: bs), _ => (.writeR bs, some b, .left)
  | .writeR [], g => (.acc, g, .right)
  | .acc, g => (.acc, g, .stay)
  | .rej, g => (.rej, g, .stay)

/-- 固定字打印机。 -/
def writeTM (W : List Bool) : TM St (Option Bool) where
  start := .erase 0
  accept := .acc
  reject := .rej
  blank := none
  inp := some
  δ := wdelta W

/-- 从非拒绝态出发，转移永不进拒绝态。 -/
theorem wdelta_ne_rej (W : List Bool) (q : St) (g : Option Bool) (hq : q ≠ St.rej) :
    (wdelta W q g).1 ≠ St.rej := by
  cases q with
  | erase k => cases g with
    | none => simp [wdelta]
    | some b => simp [wdelta]
  | back k =>
    cases k with
    | zero =>
      cases W with
      | nil => simp [wdelta]
      | cons b bs => simp [wdelta]
    | succ k' => simp [wdelta]
  | fwd k => cases k with
    | zero => simp [wdelta]
    | succ k' => simp [wdelta]
  | writeR r => cases r with
    | nil => simp [wdelta]
    | cons b bs => simp [wdelta]
  | acc => simp [wdelta]
  | rej => exact absurd rfl hq

/-! ## 2. 逐相单步 -/

/-- 相 1：擦掉一个 `some` 格并右移，计数 `+1`。 -/
theorem step_erase_some (W : List Bool) (k : ℕ) (L : List (Option Bool)) (b : Bool)
    (t : List Bool) :
    (writeTM W).step ⟨.erase k, L, some b, t.map some⟩
      = ⟨.erase (k + 1), none :: L, hdOf t, tlOf t⟩ := by
  cases t with
  | nil => simp [TM.step, TM.halted, writeTM, wdelta, TM.move, hdOf, tlOf]
  | cons c t' => simp [TM.step, TM.halted, writeTM, wdelta, TM.move, hdOf, tlOf]

/-- 相 1 结束：空白 ⇒ 转回程。 -/
theorem step_erase_none (W : List Bool) (k : ℕ) (L : List (Option Bool)) :
    (writeTM W).step ⟨.erase k, L, none, []⟩ = ⟨.back k, L, none, []⟩ := by
  simp [TM.step, TM.halted, writeTM, wdelta, TM.move]

/-- 相 2：左走一格。 -/
theorem step_back_succ (W : List Bool) (k : ℕ) (L' : List (Option Bool)) (c : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) :
    (writeTM W).step ⟨.back (k + 1), c :: L', g, R⟩ = ⟨.back k, L', c, g :: R⟩ := by
  simp [TM.step, TM.halted, writeTM, wdelta, TM.move]

/-- 相 2 → 走位（`W ≠ []`）。 -/
theorem step_back_zero_cons (W : List Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) (hW : W ≠ []) :
    (writeTM W).step ⟨.back 0, L, g, R⟩ = ⟨.fwd (W.length - 1), L, g, R⟩ := by
  simp [TM.step, TM.halted, writeTM, wdelta, TM.move, hW]

/-- 相 2 → 直接接受（`W = []`）。 -/
theorem step_back_zero_nil (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    (writeTM []).step ⟨.back 0, L, g, R⟩ = ⟨.acc, L, g, R⟩ := by
  simp [TM.step, TM.halted, writeTM, wdelta, TM.move]

/-- 相 3：右走一格（右侧全空白）。 -/
theorem step_fwd_succ (W : List Bool) (k : ℕ) (L : List (Option Bool)) (q : ℕ) :
    (writeTM W).step ⟨.fwd (k + 1), L, none, List.replicate q none⟩
      = ⟨.fwd k, none :: L, none, List.replicate (q - 1) none⟩ := by
  cases q with
  | zero => simp [TM.step, TM.halted, writeTM, wdelta, TM.move]
  | succ q' => simp [TM.step, TM.halted, writeTM, wdelta, TM.move, List.replicate_succ]

/-- 相 3 结束：进倒写。 -/
theorem step_fwd_zero (W : List Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    (writeTM W).step ⟨.fwd 0, L, g, R⟩ = ⟨.writeR W.reverse, L, g, R⟩ := by
  simp [TM.step, TM.halted, writeTM, wdelta, TM.move]

/-- 相 4：写一格并左移。 -/
theorem step_writeR_cons (W : List Bool) (b : Bool) (bs : List Bool)
    (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    (writeTM W).step ⟨.writeR (b :: bs), L, g, R⟩
      = ⟨.writeR bs, L.tail, L.headD none, some b :: R⟩ := by
  cases L with
  | nil => simp [TM.step, TM.halted, writeTM, wdelta, TM.move]
  | cons c L' => simp [TM.step, TM.halted, writeTM, wdelta, TM.move]

/-- 相 4 结束：右挪一格接受（读头落回第 0 格）。 -/
theorem step_writeR_nil (W : List Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    (writeTM W).step ⟨.writeR [], L, g, R⟩ = ⟨.acc, g :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, writeTM, wdelta, TM.move]
  | cons c R' => simp [TM.step, TM.halted, writeTM, wdelta, TM.move]

/-- 起点。 -/
theorem init_eq (W : List Bool) (x : List Bool) :
    (writeTM W).init x = ⟨.erase 0, [], hdOf x, tlOf x⟩ := by
  cases x with
  | nil => simp [TM.init, writeTM, hdOf, tlOf]
  | cons b t => simp [TM.init, writeTM, hdOf, tlOf]

/-! ## 3. 相 1 轨迹（后缀形式） -/

/-- **相 1 轨迹**：吃掉 `pre` 后计数器 `= k + |pre|`，读头在 `rest` 首格。 -/
theorem erase_trace (W : List Bool) (k : ℕ) (L : List (Option Bool))
    (pre rest : List Bool) :
    (writeTM W).run pre.length ⟨.erase k, L, hdOf (pre ++ rest), tlOf (pre ++ rest)⟩
      = ⟨.erase (k + pre.length), List.replicate pre.length none ++ L,
          hdOf rest, tlOf rest⟩ := by
  induction pre generalizing k L with
  | nil => rfl
  | cons b pre' ih =>
    rw [show (b :: pre').length = pre'.length + 1 by simp]
    rw [show (writeTM W).run (pre'.length + 1)
        ⟨.erase k, L, hdOf ((b :: pre') ++ rest), tlOf ((b :: pre') ++ rest)⟩
        = (writeTM W).run pre'.length
            ((writeTM W).step ⟨.erase k, L, hdOf (b :: (pre' ++ rest)),
              tlOf (b :: (pre' ++ rest))⟩) from rfl]
    rw [show hdOf (b :: (pre' ++ rest)) = some b from rfl,
      show tlOf (b :: (pre' ++ rest)) = (pre' ++ rest).map some from rfl]
    rw [step_erase_some, ih (k + 1) (none :: L), rep_cons]
    simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-! ## 4. 相 2 轨迹 -/

/-- **相 2 轨迹**：`i ≤ n` 步后计数 `n - i`，右侧铺 `i` 格空白。 -/
theorem back_trace (W : List Bool) (L : List (Option Bool)) (R : List (Option Bool))
    (n : ℕ) :
    ∀ i ≤ n, (writeTM W).run i ⟨.back n, List.replicate n none ++ L, none, R⟩
      = ⟨.back (n - i), List.replicate (n - i) none ++ L, none,
          List.replicate i none ++ R⟩ := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hin : i < n := by omega
    rw [TM.run_succ, ih (by omega)]
    have h1 : n - i = n - (i + 1) + 1 := by omega
    rw [h1, List.replicate_succ, List.cons_append, step_back_succ, List.replicate_succ]
    simp [List.cons_append]

/-! ## 5. 相 3 轨迹（走位，全是空白） -/

/-- **相 3 轨迹**：`i ≤ k` 步右走后左边铺 `i` 格空白。 -/
theorem fwd_trace (W : List Bool) (L : List (Option Bool)) (q k : ℕ) :
    ∀ i ≤ k, (writeTM W).run i ⟨.fwd k, L, none, List.replicate q none⟩
      = ⟨.fwd (k - i), List.replicate i none ++ L, none,
          List.replicate (q - i) none⟩ := by
  intro i
  induction i generalizing L q with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [TM.run_succ, ih L q (by omega)]
    rw [show k - i = k - (i + 1) + 1 by omega, step_fwd_succ]
    rw [show (q - i) - 1 = q - (i + 1) by omega]
    simp [List.replicate_succ, List.cons_append]

/-! ## 6. 相 4 轨迹（倒写） -/

/-- **相 4 轨迹**：倒着写 `pre`，左边少 `|pre|` 格空白，右边多出已写符号
（近端在前）。`R` 是原右文。 -/
theorem writeR_trace (W : List Bool) (qL : ℕ) (R : List (Option Bool)) :
    ∀ (pre rest : List Bool),
      (writeTM W).run pre.length
        ⟨.writeR (pre ++ rest), List.replicate qL none, none, R⟩
      = ⟨.writeR rest, List.replicate (qL - pre.length) none, none,
          pre.reverse.map some ++ R⟩ := by
  intro pre
  induction pre generalizing qL R with
  | nil => intro rest; rfl
  | cons b pre' ih =>
    intro rest
    rw [show (b :: pre').length = pre'.length + 1 by simp]
    rw [show (writeTM W).run (pre'.length + 1)
        ⟨.writeR ((b :: pre') ++ rest), List.replicate qL none, none, R⟩
        = (writeTM W).run pre'.length
            ((writeTM W).step ⟨.writeR (b :: (pre' ++ rest)), List.replicate qL none,
              none, R⟩) from rfl]
    rw [step_writeR_cons, replicate_tail, replicate_headD]
    rw [ih (qL - 1) (some b :: R) rest]
    simp [List.reverse_cons, List.append_assoc]
    rw [show qL - 1 - pre'.length = qL - (pre'.length + 1) by omega]

/-! ## 7. 各相终点 -/

/-- 相 1 终点：`|x|+1` 步后转回程，计数 `= |x|`。 -/
theorem erase_end (W : List Bool) (x : List Bool) :
    (writeTM W).run (x.length + 1) ((writeTM W).init x)
      = ⟨.back x.length, List.replicate x.length none, none, []⟩ := by
  rw [TM.run_succ, init_eq]
  rw [show (writeTM W).run x.length ⟨.erase 0, [], hdOf x, tlOf x⟩
      = (writeTM W).run x.length ⟨.erase 0, [], hdOf (x ++ []), tlOf (x ++ [])⟩ by simp]
  rw [erase_trace W 0 [] x []]
  rw [show (0 : ℕ) + x.length = x.length by omega, hdOf_nil, tlOf_nil, List.append_nil,
    step_erase_none]

/-- 相 2 终点：再 `|x|` 步后计数归零（`back 0`），右侧铺 `|x|` 格空白。 -/
theorem back_end (W : List Bool) (x : List Bool) :
    (writeTM W).run (2 * (x.length + 1) - 1) ((writeTM W).init x)
      = ⟨.back 0, [], none, List.replicate x.length none⟩ := by
  rw [show 2 * (x.length + 1) - 1 = (x.length + 1) + x.length by omega, TM.run_add, erase_end]
  rw [show (writeTM W).run x.length
      ⟨.back x.length, List.replicate x.length none, none, []⟩
      = (writeTM W).run x.length
        ⟨.back x.length, List.replicate x.length none ++ [], none, ([] : List (Option Bool))⟩
      by simp]
  rw [back_trace W [] [] x.length x.length (by omega)]
  simp

/-- 相 2 之后（`W ≠ []`）：走位 + 倒写，直到接受。 -/
theorem tail_run (W : List Bool) (hW : W ≠ []) (q : ℕ) :
    (writeTM W).run (2 * W.length + 2) ⟨.back 0, [], none, List.replicate q none⟩
      = ⟨.acc, [none], hdOf W, W.tail.map some ++ List.replicate (q + 1 - W.length) none⟩ := by
  have hpos : 1 ≤ W.length := by
    cases W with
    | nil => exact absurd rfl hW
    | cons b bs => simp
  have e1 : (writeTM W).run 1 ⟨.back 0, [], none, List.replicate q none⟩
      = ⟨.fwd (W.length - 1), [], none, List.replicate q none⟩ := by
    show (writeTM W).step ⟨.back 0, [], none, List.replicate q none⟩
      = ⟨.fwd (W.length - 1), [], none, List.replicate q none⟩
    exact step_back_zero_cons W [] none _ hW
  have e2 : (writeTM W).run (W.length - 1)
      ⟨.fwd (W.length - 1), [], none, List.replicate q none⟩
      = ⟨.fwd 0, List.replicate (W.length - 1) none, none,
          List.replicate (q - (W.length - 1)) none⟩ := by
    simpa using fwd_trace W [] q (W.length - 1) (W.length - 1) le_rfl
  have e3 : (writeTM W).run 1 ⟨.fwd 0, List.replicate (W.length - 1) none, none,
      List.replicate (q - (W.length - 1)) none⟩
      = ⟨.writeR W.reverse, List.replicate (W.length - 1) none, none,
          List.replicate (q - (W.length - 1)) none⟩ := by
    show (writeTM W).step ⟨.fwd 0, List.replicate (W.length - 1) none, none,
      List.replicate (q - (W.length - 1)) none⟩ = _
    exact step_fwd_zero W _ none _
  have e4 : (writeTM W).run W.length
      ⟨.writeR W.reverse, List.replicate (W.length - 1) none, none,
        List.replicate (q - (W.length - 1)) none⟩
      = ⟨.writeR [], List.replicate ((W.length - 1) - W.length) none, none,
          W.reverse.reverse.map some ++ List.replicate (q - (W.length - 1)) none⟩ := by
    simpa using writeR_trace W (W.length - 1) (List.replicate (q - (W.length - 1)) none)
      W.reverse []
  have e5 : (writeTM W).run 1 ⟨.writeR [], List.replicate ((W.length - 1) - W.length) none, none,
      W.reverse.reverse.map some ++ List.replicate (q - (W.length - 1)) none⟩
      = ⟨.acc, [none], hdOf W,
          W.tail.map some ++ List.replicate (q + 1 - W.length) none⟩ := by
    have hstep : (writeTM W).step ⟨.writeR [],
        List.replicate ((W.length - 1) - W.length) none, none,
        W.reverse.reverse.map some ++ List.replicate (q - (W.length - 1)) none⟩
        = ⟨.acc, [none], hdOf W,
            W.tail.map some ++ List.replicate (q + 1 - W.length) none⟩ := by
      rw [show (W.length - 1) - W.length = 0 from Nat.sub_eq_zero_of_le (Nat.sub_le _ 1),
        List.reverse_reverse]
      rw [show (List.replicate 0 none : List (Option Bool)) = [] by rfl, step_writeR_nil]
      cases W with
      | nil => exact absurd rfl hW
      | cons b bs =>
        rw [show (b :: bs).length - 1 = bs.length by simp,
          show q + 1 - (b :: bs).length = q - bs.length by
            simp only [List.length_cons]
            exact Nat.add_sub_add_right q 1 bs.length]
        simp
    show (writeTM W).step ⟨.writeR [], List.replicate ((W.length - 1) - W.length) none, none,
        W.reverse.reverse.map some ++ List.replicate (q - (W.length - 1)) none⟩ = _
    exact hstep
  rw [show 2 * W.length + 2 = 1 + ((W.length - 1) + (1 + (W.length + 1))) by omega]
  rw [TM.run_add]
  rw [e1, TM.run_add, e2, TM.run_add, e3, TM.run_add, e4, e5]

/-! ## 8. 主定理：`T = 2|W| + 2|x| + 3` 步到理想出口 -/

/-- **主定理**：`T` 步后读头在第 0 格、左边一格空白、右边是 `W` 的尾格，再往右全是空白。
`W ≠ []` 时需要多走一格「右挪」（`step_writeR_nil`），所以左边正好一格空白。 -/
theorem writeTM_run (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∃ Q ≤ x.length + 1,
      (writeTM W).run (2 * W.length + 2 * x.length + 3) ((writeTM W).init x)
        = ⟨.acc, [none], hdOf W, W.tail.map some ++ List.replicate Q none⟩ := by
  refine ⟨x.length + 1 - W.length, le_trans (Nat.sub_le _ _) (le_refl _), ?_⟩
  rw [show 2 * W.length + 2 * x.length + 3
      = (2 * (x.length + 1) - 1) + (2 * W.length + 2) by omega, TM.run_add, back_end,
    tail_run W hW x.length]

/-- `W = []` 的退化情形（`back 0` 直接接受）。 -/
theorem writeTM_run_nil (x : List Bool) :
    (writeTM []).run (2 * x.length + 2) ((writeTM []).init x)
      = ⟨.acc, [], none, List.replicate x.length none⟩ := by
  have h1 : 2 * (x.length + 1) - 1 = 2 * x.length + 1 := by omega
  rw [show 2 * x.length + 2 = (2 * (x.length + 1) - 1) + 1 by omega, TM.run_add, back_end]
  show (writeTM []).step ⟨.back 0, [], none, List.replicate x.length none⟩
    = ⟨.acc, [], none, List.replicate x.length none⟩
  exact step_back_zero_nil [] none _

/-- 停机后多走的步数被吸收。 -/
theorem run_acc_absorb (x : List Bool) (k : ℕ) :
    (writeTM []).run k ⟨.acc, [], none, List.replicate x.length none⟩
      = ⟨.acc, [], none, List.replicate x.length none⟩ :=
  TM.run_of_halted (writeTM []) (by simp [TM.halted, writeTM]) k

/-! ## 9. 出口 ⟺ `PaddedTape`（「只差远端空白」） -/

/-- **出口带形**：跑完的带子与理想出口 `exitTape W` 只差远端空白
（`W ≠ []` 时左边多一格空白，右边多 `Q` 格空白；`W = []` 时左边不多）。 -/
theorem writeTM_padded (W : List Bool) (x : List Bool) :
    PaddedTape (exitTape W)
      (tap ((writeTM W).run (2 * W.length + 2 * x.length + 3) ((writeTM W).init x))) := by
  cases W with
  | nil =>
    rw [show 2 * ([] : List Bool).length + 2 * x.length + 3 = (2 * x.length + 2) + 1 by simp,
      TM.run_add, writeTM_run_nil, run_acc_absorb]
    exact ⟨rfl, 0, x.length, rfl, rfl⟩
  | cons b bs =>
    obtain ⟨Q, -, hrun⟩ := writeTM_run (b :: bs) (by simp) x
    rw [hrun]
    exact ⟨rfl, 1, Q, rfl, rfl⟩

/-! ## 10. 空间界 -/

/-- 终点占格 `≤ |W| + |x| + 2`。 -/
theorem writeTM_final_space (W : List Bool) (x : List Bool) :
    ((writeTM W).run (2 * W.length + 2 * x.length + 3) ((writeTM W).init x)).space
      ≤ W.length + x.length + 2 := by
  cases W with
  | nil =>
    rw [show 2 * ([] : List Bool).length + 2 * x.length + 3 = (2 * x.length + 2) + 1 by simp,
      TM.run_add, writeTM_run_nil, run_acc_absorb]
    simp [Cfg.space]
    omega
  | cons b bs =>
    obtain ⟨Q, hQ, hrun⟩ := writeTM_run (b :: bs) (by simp) x
    rw [hrun]
    have hlen : ((b :: bs).tail.map some ++ List.replicate Q none).length = bs.length + Q := by
      simp
    simp only [hrun, Cfg.space, List.length_singleton, List.length_nil, hlen,
      List.length_cons]
    omega

/-- **空间**：全程 `≤ |W| + |x| + 2`（带子只增不减，看终点）。 -/
theorem writeTM_space (W : List Bool) (x : List Bool) :
    ∀ j ≤ 2 * W.length + 2 * x.length + 3,
      ((writeTM W).run j ((writeTM W).init x)).space ≤ W.length + x.length + 2 :=
  init_run_space_le_of_final (writeTM W) x (writeTM_final_space W x)

/-! ## 11. 目标字 `encWord` 与入口机 `encInputTM`（无条件） -/

/-- 要打印的字：`m` 的一元段 + 表 + `m` 位全 `false` 候选区，即整链入口字
`encInput m tab (0^m)`。 -/
abbrev encWord (m : ℕ) (tab : List Bool) : List Bool :=
  encInput m tab (List.replicate m false)

/-- 目标字非空（一元段自带终止符 `false`）。 -/
theorem encWord_ne_nil (m : ℕ) (tab : List Bool) : encWord m tab ≠ [] := by
  simp [encWord, encInput, encM]

/-- **入口机**：`x ↦ encInput m tab (0^m)`。`m`、`tab` 都是显式参数，对 `x` **无任何前提**。 -/
abbrev encInputTM (m : ℕ) (tab : List Bool) : TM St (Option Bool) :=
  writeTM (encWord m tab)

/-- 入口机的步数：`2|W| + 2|x| + 3`。 -/
def encSteps (m : ℕ) (tab : List Bool) (n : ℕ) : ℕ :=
  2 * (encWord m tab).length + 2 * n + 3

/-- **条目 2（无条件）**：任意 `x`，`encSteps` 步后出口带形就是目标字（只差远端空白）。 -/
theorem encInputTM_run (m : ℕ) (tab : List Bool) (x : List Bool) :
    ∃ Q ≤ x.length + 1,
      (encInputTM m tab).run (encSteps m tab x.length) ((encInputTM m tab).init x)
        = ⟨.acc, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some ++ List.replicate Q none⟩ :=
  writeTM_run (encWord m tab) (encWord_ne_nil m tab) x

/-- **入口机出口**：与理想形状 `exitTape (encWord m tab)` 只差远端空白。 -/
theorem encInputTM_padded (m : ℕ) (tab : List Bool) (x : List Bool) :
    PaddedTape (exitTape (encWord m tab))
      (tap ((encInputTM m tab).run (encSteps m tab x.length) ((encInputTM m tab).init x))) :=
  writeTM_padded (encWord m tab) x

/-- **入口机空间**：全程 `≤ |W| + |x| + 2`。 -/
theorem encInputTM_space (m : ℕ) (tab : List Bool) (x : List Bool) :
    ∀ i ≤ encSteps m tab x.length,
      ((encInputTM m tab).run i ((encInputTM m tab).init x)).space
        ≤ (encWord m tab).length + x.length + 2 :=
  writeTM_space (encWord m tab) x

/-- **空输入守卫**：`x = []` 时擦除相只有 1 步，出口照样是目标字。 -/
theorem encInputTM_run_nil_input (m : ℕ) (tab : List Bool) :
    ∃ Q ≤ 1,
      (encInputTM m tab).run (encSteps m tab 0) ((encInputTM m tab).init [])
        = ⟨.acc, [none], hdOf (encWord m tab),
            (encWord m tab).tail.map some ++ List.replicate Q none⟩ := by
  simpa using encInputTM_run m tab []

/-- 入口字是 `encInput` 的展开（给下游对齐用）。 -/
theorem encWord_eq (m : ℕ) (tab : List Bool) :
    encWord m tab = encM m ++ tab ++ List.replicate m false := rfl

/-! ## 12. 条目 1 的退化情形：`q.eval` 取常数 -/

/-- 常数多项式 `q = C a` 的一元打印机：打印 `1^a`。
**注意**：`q.eval |x|` 的一般求值机不存在（见 `NOTES_L18_UNARY.md`），这里只交付
多项式取常数的退化情形。 -/
def evalLenTM (a : ℕ) : TM St (Option Bool) := writeTM (List.replicate a true)

/-- `C a` 在 `|x|` 处的值就是 `a`。 -/
theorem eval_const (a : ℕ) (x : List Bool) :
    (Polynomial.C a).eval (x.length : ℕ) = a := Polynomial.eval_C

/-- `evalLenTM` 的出口（`a ≥ 1`）。 -/
theorem evalLenTM_run (a : ℕ) (ha : 1 ≤ a) (x : List Bool) :
    ∃ Q ≤ x.length + 1,
      (evalLenTM a).run (2 * a + 2 * x.length + 3) ((evalLenTM a).init x)
        = ⟨.acc, [none], hdOf (List.replicate a true),
            (List.replicate a true).tail.map some ++ List.replicate Q none⟩ := by
  have hne : List.replicate a true ≠ [] := by
    cases a with
    | zero => omega
    | succ k => simp
  simpa [evalLenTM] using writeTM_run (List.replicate a true) hne x

/-- `a = 0` 的退化出口：`2|x| + 2` 步直接接受，一个符号都不打。 -/
theorem evalLenTM_run_zero (x : List Bool) :
    (evalLenTM 0).run (2 * x.length + 2) ((evalLenTM 0).init x)
      = ⟨.acc, [], none, List.replicate x.length none⟩ :=
  writeTM_run_nil x

/-! ## 13. 交接前不停机（`j < T ⇒ ≠ accept ∧ ≠ reject`） -/

/-- 未停机时的单步只换状态：`step.state = (δ state head).1`。 -/
theorem step_state_of_not_halted (M : TM St (Option Bool)) (c : Cfg St (Option Bool))
    (h : ¬M.halted c) : (M.step c).state = (M.δ c.state c.head).1 := by
  obtain ⟨q, l, a, r⟩ := c
  rcases hδ : M.δ q a with ⟨q', g', d'⟩
  rw [TM.step, if_neg h, hδ]
  cases d' <;> cases l <;> cases r <;> simp [TM.move]

/-- 从不进拒绝态（`rej` 根本不可达）。 -/
theorem noHalt_rej (W : List Bool) (x : List Bool) (j : ℕ) :
    ((writeTM W).run j ((writeTM W).init x)).state ≠ .rej := by
  induction j with
  | zero => cases x <;> simp [TM.run, TM.init, writeTM]
  | succ j ih =>
    by_cases h : (writeTM W).halted ((writeTM W).run j ((writeTM W).init x))
    · rw [TM.run_succ, TM.step_of_halted (writeTM W) h]
      exact ih
    · rw [TM.run_succ, step_state_of_not_halted _ _ h]
      exact wdelta_ne_rej W _ _ ih

/-- **相 1 的中间格局**：`j ≤ |x|` 时正好吃掉 `j` 格。 -/
theorem mid_erase (W : List Bool) (x : List Bool) :
    ∀ j ≤ x.length, (writeTM W).run j ((writeTM W).init x)
      = ⟨.erase j, List.replicate j none, hdOf (x.drop j), tlOf (x.drop j)⟩ := by
  intro j hj
  have hlen : (x.take j).length = j := by
    rw [List.length_take]
    omega
  have hinit : (writeTM W).init x
      = ⟨.erase 0, [], hdOf (x.take j ++ x.drop j), tlOf (x.take j ++ x.drop j)⟩ := by
    rw [List.take_append_drop, init_eq]
  have htr := erase_trace W 0 [] (x.take j) (x.drop j)
  rw [hlen] at htr
  rw [hinit, htr]
  simp

/-- **相 2 的中间格局**：再 `i ≤ |x|` 步后计数 `|x| - i`。 -/
theorem mid_back (W : List Bool) (x : List Bool) :
    ∀ i ≤ x.length, (writeTM W).run (x.length + 1 + i) ((writeTM W).init x)
      = ⟨.back (x.length - i), List.replicate (x.length - i) none, none,
          List.replicate i none⟩ := by
  intro i hi
  rw [show x.length + 1 + i = (x.length + 1) + i by omega, TM.run_add, erase_end]
  have htr := back_trace W [] [] x.length i hi
  simp only [List.append_nil] at htr
  rw [htr]

/-- **相 3 的中间格局**：`i ≤ |W| - 1` 步走位。 -/
theorem mid_fwd (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∀ i ≤ W.length - 1, (writeTM W).run (2 * x.length + 2 + i) ((writeTM W).init x)
      = ⟨.fwd (W.length - 1 - i), List.replicate i none, none,
          List.replicate (x.length - i) none⟩ := by
  have hT3 : (writeTM W).run (2 * x.length + 2) ((writeTM W).init x)
      = ⟨.fwd (W.length - 1), [], none, List.replicate x.length none⟩ := by
    rw [show 2 * x.length + 2 = (2 * (x.length + 1) - 1) + 1 by omega, TM.run_add, back_end]
    show (writeTM W).step ⟨.back 0, [], none, List.replicate x.length none⟩ = _
    exact step_back_zero_cons W [] none _ hW
  intro i hi
  rw [show 2 * x.length + 2 + i = (2 * x.length + 2) + i by omega, TM.run_add, hT3,
    fwd_trace W [] x.length (W.length - 1) i hi]
  simp

/-- **相 4 的中间格局**：`i ≤ |W|` 步倒写。 -/
theorem mid_writeR (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∀ i ≤ W.length,
      (writeTM W).run (2 * x.length + 2 + (W.length - 1) + 1 + i) ((writeTM W).init x)
        = ⟨.writeR (W.reverse.drop i), List.replicate ((W.length - 1) - i) none, none,
            (W.reverse.take i).reverse.map some
              ++ List.replicate (x.length - (W.length - 1)) none⟩ := by
  have hT3 : (writeTM W).run (2 * x.length + 2) ((writeTM W).init x)
      = ⟨.fwd (W.length - 1), [], none, List.replicate x.length none⟩ := by
    rw [show 2 * x.length + 2 = (2 * (x.length + 1) - 1) + 1 by omega, TM.run_add, back_end]
    show (writeTM W).step ⟨.back 0, [], none, List.replicate x.length none⟩ = _
    exact step_back_zero_cons W [] none _ hW
  have hstep : (writeTM W).run ((2 * x.length + 2) + ((W.length - 1) + 1))
        ((writeTM W).init x)
      = ⟨.writeR W.reverse, List.replicate (W.length - 1) none, none,
          List.replicate (x.length - (W.length - 1)) none⟩ := by
    rw [TM.run_add, hT3]
    rw [TM.run_add, fwd_trace W [] x.length (W.length - 1) (W.length - 1) le_rfl]
    rw [show (W.length - 1) - (W.length - 1) = 0 from Nat.sub_self _]
    simp only [List.append_nil]
    show (writeTM W).step ⟨.fwd 0, List.replicate (W.length - 1) none, none,
      List.replicate (x.length - (W.length - 1)) none⟩ = _
    exact step_fwd_zero W _ none _
  intro i hi
  have hlen : (W.reverse.take i).length = i := by
    rw [List.length_take, List.length_reverse]
    omega
  have htr := writeR_trace W (W.length - 1)
    (List.replicate (x.length - (W.length - 1)) none) (W.reverse.take i) (W.reverse.drop i)
  rw [hlen] at htr
  rw [List.take_append_drop] at htr
  rw [show 2 * x.length + 2 + (W.length - 1) + 1 + i
      = ((2 * x.length + 2) + ((W.length - 1) + 1)) + i by omega, TM.run_add, hstep]
  exact htr

/-- **交接前不停机**：`j < T` 时状态既不是 `acc` 也不是 `rej`。 -/
theorem writeTM_noHalt_acc (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∀ j < 2 * W.length + 2 * x.length + 3,
      ((writeTM W).run j ((writeTM W).init x)).state ≠ .acc := by
  intro j hj
  by_cases h1 : j ≤ x.length
  · rw [mid_erase W x j h1]
    simp
  · by_cases h2 : j ≤ 2 * x.length + 1
    · have hi : j - (x.length + 1) ≤ x.length := by omega
      rw [show j = x.length + 1 + (j - (x.length + 1)) by omega, mid_back W x _ hi]
      simp
    · by_cases h3 : j ≤ 2 * x.length + (W.length - 1) + 2
      · have hi : j - (2 * x.length + 2) ≤ W.length - 1 := by omega
        rw [show j = 2 * x.length + 2 + (j - (2 * x.length + 2)) by omega,
          mid_fwd W hW x _ hi]
        simp
      · have hi : j - (2 * x.length + 2 + (W.length - 1) + 1) ≤ W.length := by omega
        rw [show j = 2 * x.length + 2 + (W.length - 1) + 1
            + (j - (2 * x.length + 2 + (W.length - 1) + 1)) by omega,
          mid_writeR W hW x _ hi]
        simp

/-- **交接前不停机**（合取形式，喂 `TM.seq.run_accept`）。 -/
theorem writeTM_noHalt (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    ∀ j < 2 * W.length + 2 * x.length + 3,
      ((writeTM W).run j ((writeTM W).init x)).state ≠ .acc ∧
      ((writeTM W).run j ((writeTM W).init x)).state ≠ .rej :=
  fun j hj => ⟨writeTM_noHalt_acc W hW x j hj, noHalt_rej W x j⟩

/-! ## 14. 出口 = 任意机器的入口带（交接点） -/

/-- 交接点：状态 `q`、带形 = `W` 写在带上、读头在第 0 格、右边铺 `n` 格空白。 -/
def handoff {Q : Type} (q : Q) (W : List Bool) (n : ℕ) : Cfg Q (Option Bool) :=
  ⟨q, [none], hdOf W, (List.map some W).tail ++ List.replicate n none⟩

/-- **主定理（无存在量词版）**：`Q = |x| + 1 - |W|` 是显式的。 -/
theorem writeTM_run_exact (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    (writeTM W).run (2 * W.length + 2 * x.length + 3) ((writeTM W).init x)
      = handoff St.acc W (x.length + 1 - W.length) := by
  rw [show 2 * W.length + 2 * x.length + 3
      = (2 * (x.length + 1) - 1) + (2 * W.length + 2) by omega, TM.run_add, back_end,
    tail_run W hW x.length]
  simp only [handoff, tail_map_some]

/-- **入口带形**：`blank = none`、`inp = some` 的机器，其 `init (b :: bs)` 的三元组
就是 `exitTape (b :: bs)`——于是任何这样一台机的「入口带」与打印机出口只差远端空白。 -/
theorem tap_init_cons {Q : Type} (M : TM Q (Option Bool)) (hbl : M.blank = none)
    (hinp : M.inp = some) (b : Bool) (bs : List Bool) :
    tap (M.init (b :: bs)) = exitTape (b :: bs) := by
  simp [TM.init, hbl, hinp, exitTape, hdOf, tap]

/-- 打印机出口（`PaddedTape` 意义下）已经是该机的入口带。 -/
theorem exit_padded_init {Q : Type} (M : TM Q (Option Bool)) (hbl : M.blank = none)
    (hinp : M.inp = some) (W : List Bool) (hW : W ≠ []) (x : List Bool) :
    PaddedTape (tap (M.init W))
      (tap ((writeTM W).run (2 * W.length + 2 * x.length + 3) ((writeTM W).init x))) := by
  cases W with
  | nil => exact absurd rfl hW
  | cons b bs =>
    rw [tap_init_cons M hbl hinp b bs]
    exact writeTM_padded (b :: bs) x

/-! ## 15. 条目 4：显式复合机（打印机 ▸ 枚举机，步数相加） -/

/-- **复合机定理**：`encInputTM m tab` 跑完（`encSteps` 步）、再花 `1` 步交接、
然后按 `N` 自己的规则跑 `s` 步 —— 总步数正是三者相加。
`N` 就是枚举机：`N := EnumLoop.loopTM B`（即 `CertEnum.certEnumTM B`，定义相等）。 -/
theorem encInputTM_seq_run {Qb : Type} [DecidableEq Qb] (N : TM Qb (Option Bool))
    (hbl : N.blank = none) (m : ℕ) (tab : List Bool) (x : List Bool) {s : ℕ}
    (hN : ∀ i < s, (N.run i (handoff N.start (encWord m tab)
        (x.length + 1 - (encWord m tab).length))).state ≠ N.accept ∧
      (N.run i (handoff N.start (encWord m tab)
        (x.length + 1 - (encWord m tab).length))).state ≠ N.reject) :
    ((encInputTM m tab).seq N).run (encSteps m tab x.length + 1 + s)
        (((encInputTM m tab).seq N).init x)
      = ofTap (Sum.inr (N.run s (handoff N.start (encWord m tab)
            (x.length + 1 - (encWord m tab).length))).state)
          (tap (N.run s (handoff N.start (encWord m tab)
            (x.length + 1 - (encWord m tab).length)))) := by
  have hW : encWord m tab ≠ [] := encWord_ne_nil m tab
  have hex := writeTM_run_exact (encWord m tab) hW x
  have hM : ∀ i < 2 * (encWord m tab).length + 2 * x.length + 3,
      (((writeTM (encWord m tab)).run i ((writeTM (encWord m tab)).init x)).state ≠
        (writeTM (encWord m tab)).accept ∧
      ((writeTM (encWord m tab)).run i ((writeTM (encWord m tab)).init x)).state ≠
        (writeTM (encWord m tab)).reject) :=
    writeTM_noHalt (encWord m tab) hW x
  have hacc : ((writeTM (encWord m tab)).run
      (2 * (encWord m tab).length + 2 * x.length + 3)
      ((writeTM (encWord m tab)).init x)).state = (writeTM (encWord m tab)).accept := by
    rw [hex]
    rfl
  have hN' : ∀ i < s, (N.run i ⟨N.start,
      ((writeTM (encWord m tab)).run (2 * (encWord m tab).length + 2 * x.length + 3)
        ((writeTM (encWord m tab)).init x)).left,
      ((writeTM (encWord m tab)).run (2 * (encWord m tab).length + 2 * x.length + 3)
        ((writeTM (encWord m tab)).init x)).head,
      ((writeTM (encWord m tab)).run (2 * (encWord m tab).length + 2 * x.length + 3)
        ((writeTM (encWord m tab)).init x)).right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start,
      ((writeTM (encWord m tab)).run (2 * (encWord m tab).length + 2 * x.length + 3)
        ((writeTM (encWord m tab)).init x)).left,
      ((writeTM (encWord m tab)).run (2 * (encWord m tab).length + 2 * x.length + 3)
        ((writeTM (encWord m tab)).init x)).head,
      ((writeTM (encWord m tab)).run (2 * (encWord m tab).length + 2 * x.length + 3)
        ((writeTM (encWord m tab)).init x)).right⟩).state ≠ N.reject := by
    intro i hi
    simpa only [hex, handoff] using hN i hi
  have hbl' : (writeTM (encWord m tab)).blank = N.blank := by
    rw [show (writeTM (encWord m tab)).blank = none from rfl]
    exact hbl.symm
  have hres := TM.seq_run_accept (M := writeTM (encWord m tab)) (N := N) hbl' x hM hacc s hN'
  simpa only [encInputTM, encSteps, hex, handoff, ofTap, tap] using hres

/-- **空间相加**：打印机那段 `≤ |W| + |x| + 2`，交给 `N` 之后那段 `≤ SB`，
整趟 `≤ max` 两者。 -/
theorem encInputTM_seq_space {Qb : Type} [DecidableEq Qb] (N : TM Qb (Option Bool))
    (hbl : N.blank = none) (m : ℕ) (tab : List Bool) (x : List Bool) {s SB : ℕ}
    (hN : ∀ i < s, (N.run i (handoff N.start (encWord m tab)
        (x.length + 1 - (encWord m tab).length))).state ≠ N.accept ∧
      (N.run i (handoff N.start (encWord m tab)
        (x.length + 1 - (encWord m tab).length))).state ≠ N.reject)
    (hNspace : ∀ i ≤ s, (N.run i (handoff N.start (encWord m tab)
      (x.length + 1 - (encWord m tab).length))).space ≤ SB) :
    ∀ i ≤ encSteps m tab x.length + 1 + s,
      (((encInputTM m tab).seq N).run i (((encInputTM m tab).seq N).init x)).space
        ≤ max ((encWord m tab).length + x.length + 2) SB := by
  have hW : encWord m tab ≠ [] := encWord_ne_nil m tab
  have hex := writeTM_run_exact (encWord m tab) hW x
  set T := 2 * (encWord m tab).length + 2 * x.length + 3 with hT
  have hstepT : ((writeTM (encWord m tab)).run T ((writeTM (encWord m tab)).init x)).state
      = (writeTM (encWord m tab)).accept := by
    rw [hex]; rfl
  have hTc : encSteps m tab x.length = T := by simp [encSteps, hT]
  intro i hi
  by_cases h1 : i ≤ T
  · have hs := TM.seq_run_inl (M := writeTM (encWord m tab)) (N := N) x i
      (fun k hk => writeTM_noHalt (encWord m tab) hW x k (by
        show k < T
        omega))
    rw [hs]
    have := writeTM_space (encWord m tab) x i (by
      show i ≤ T
      exact h1)
    simpa [Cfg.space] using le_trans this (le_max_left _ _)
  · have hT1 : ((writeTM (encWord m tab)).seq N).run (T + 1)
        (((writeTM (encWord m tab)).seq N).init x)
        = handoff (Sum.inr N.start) (encWord m tab) (x.length + 1 - (encWord m tab).length) := by
      have hrunT : ((writeTM (encWord m tab)).seq N).run T
          (((writeTM (encWord m tab)).seq N).init x)
          = ofTap (Sum.inl (writeTM (encWord m tab)).accept)
              ⟨[none], hdOf (encWord m tab),
                (List.map some (encWord m tab)).tail
                  ++ List.replicate (x.length + 1 - (encWord m tab).length) none⟩ := by
        rw [TM.seq_run_inl (M := writeTM (encWord m tab)) (N := N) x T
          (fun k hk => writeTM_noHalt (encWord m tab) hW x k (by omega)), hstepT]
        simp only [hex, ofTap, tap, handoff]
      rw [TM.run_succ, hrunT]
      simp only [ofTap]
      rw [TM.seq_step_accept]
      simp only [tap, handoff]
    have hi' : i ≤ T + 1 + s := by
      rw [hTc] at hi
      exact hi
    have hj : i - (T + 1) ≤ s := by omega
    have hgt : T + 1 ≤ i := by omega
    rw [show i = (T + 1) + (i - (T + 1)) by omega, TM.run_add, hT1]
    have hbl' : (writeTM (encWord m tab)).blank = N.blank := by
      rw [show (writeTM (encWord m tab)).blank = none from rfl]
      exact hbl.symm
    have hsr := TM.seq_run_inr (M := writeTM (encWord m tab)) (N := N) hbl'
      [none] (hdOf (encWord m tab))
      ((List.map some (encWord m tab)).tail
        ++ List.replicate (x.length + 1 - (encWord m tab).length) none)
      (i - (T + 1)) (fun k hk => hN k (by omega))
    rw [show handoff (Sum.inr N.start) (encWord m tab)
        (x.length + 1 - (encWord m tab).length)
        = ⟨Sum.inr N.start, [none], hdOf (encWord m tab),
            (List.map some (encWord m tab)).tail
              ++ List.replicate (x.length + 1 - (encWord m tab).length) none⟩ from rfl]
    rw [hsr]
    have hb := hNspace (i - (T + 1)) hj
    simpa [Cfg.space, handoff] using le_trans hb (le_max_right _ _)

/-! ## 16. 条目 4 的落地形式：`ChainFront` 实例（出口直接接整链入口） -/

/-- **`unaryPrinter_ready`**：本机就是 D1 前端接口 `ChainFront` 的一个实例 ——
`m` 是显式参数（真正实现里是 `q.eval |x|`），定义域取全集，`p x = encSteps`。
出口带形对 `entryTape` 只差远端空白，且交接前不停机。 -/
theorem unaryPrinter_ready {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (l : List ℕ) (m : ℕ) :
    ChainFront B l (fun _ => m) (fun _ => True)
      (encInputTM m (l.flatMap CodeBits.unary))
      (fun x => encSteps m (l.flatMap CodeBits.unary) x.length) := by
  refine ⟨rfl, ?_⟩
  intro x _
  have hW : encWord m (l.flatMap CodeBits.unary) ≠ [] := encWord_ne_nil m _
  obtain ⟨Q, -, hrun⟩ := encInputTM_run m (l.flatMap CodeBits.unary) x
  refine ⟨[none], hdOf (encWord m (l.flatMap CodeBits.unary)),
    (List.map some (encWord m (l.flatMap CodeBits.unary))).tail ++ List.replicate Q none,
    ?_, ?_, ?_⟩
  · have hacc : (encInputTM m (l.flatMap CodeBits.unary)).accept = St.acc := rfl
    rw [hacc]
    show ((encInputTM m (l.flatMap CodeBits.unary)).run
        (encSteps m (l.flatMap CodeBits.unary) x.length)
        ((encInputTM m (l.flatMap CodeBits.unary)).init x)) =
      ⟨St.acc, [none], hdOf (encWord m (l.flatMap CodeBits.unary)),
        (List.map some (encWord m (l.flatMap CodeBits.unary))).tail ++ List.replicate Q none⟩
    simpa only [tail_map_some] using hrun
  · have hinit : entryTape B l m
        = tap ((PvsNP.EnumChain.chainTM B l.length).init
            (encWord m (l.flatMap CodeBits.unary))) := rfl
    rw [hinit]
    have hinp : (PvsNP.EnumChain.chainTM B l.length).inp = some := rfl
    have hbl : (PvsNP.EnumChain.chainTM B l.length).blank = none :=
      PvsNP.EnumChain.chainTM_blank B l.length
    cases hW' : encWord m (l.flatMap CodeBits.unary) with
    | nil => exact absurd hW' hW
    | cons b bs =>
      rw [tap_init_cons (PvsNP.EnumChain.chainTM B l.length) hbl hinp b bs]
      refine ⟨rfl, 1, Q, rfl, ?_⟩
      simp only [exitTape]
      rw [tail_map_some]
  · intro j hj
    exact writeTM_noHalt (encWord m (l.flatMap CodeBits.unary)) hW x j hj

/-- **整链判定（一元打印机版）**：把 `unaryPrinter_ready` 喂进 D1 的
`chainFront_accept_iff` —— 复合机「打印机 ▸ 整链」从 `TM.init x` 能到接受态
⟺ 存在长度 `m` 的候选被 `B` 拒绝。 -/
theorem unaryPrinter_chain_accept_iff {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (m : ℕ)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (hl : l ≠ []) {x : List Bool} (hm : 1 ≤ m)
    {b : ℕ} (hclean : PvsNP.EnumLoop.CleanHaltsPTB B m b 1) :
    (∃ T : ℕ,
        (((encInputTM m (l.flatMap CodeBits.unary)).seq
          (PvsNP.EnumChain.chainTM B l.length)).run T
          (((encInputTM m (l.flatMap CodeBits.unary)).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
        = ((encInputTM m (l.flatMap CodeBits.unary)).seq
            (PvsNP.EnumChain.chainTM B l.length)).accept)
      ↔ (∃ (t : ℕ) (s : List Bool), s.length = m ∧
          B.run t (PvsNP.EnumLoop.homeBlanks B.start s 1) = PvsNP.EnumLoop.homeBlanks B.reject s 1) :=
  chainFront_accept_iff (unaryPrinter_ready B l m) hblank hne hsA hsR hl trivial hm hclean

/-! ## 17. 判据输出（公理白名单） -/

#print axioms writeTM_run
#print axioms writeTM_run_exact
#print axioms writeTM_noHalt
#print axioms encInputTM_run
#print axioms encInputTM_seq_run
#print axioms encInputTM_seq_space
#print axioms unaryPrinter_ready
#print axioms unaryPrinter_chain_accept_iff

end UnaryPrinter
end PvsNP
