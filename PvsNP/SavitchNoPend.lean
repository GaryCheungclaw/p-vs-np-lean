/-
# L7dy · 拆掉 `pend`：写相改成「帧留带上、逐格拷贝」

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 病因（`cefd8e2` 钉死的）

`pend` 要装整帧 = `2·frameWidth n = 6·log₂n+14` 比特，**无界**
（`SavitchGapClose.pend_bits_unbounded`）；当缓冲则状态数 ≥ `4^(frameWidth n)`，
同样无界（`pend_states_unbounded`）。所以 `pend` **不能**进有限状态。

## 正解（本文件交付）

1. **无队列写相**：帧留在带上（`scratch` = 帧被算出来的位置，`stack` = 目标位置）。
   `pushRd` 把源段头格读进 `carry`（**一格** `SG`，4 个值），`pushWr` 写到目标段头格；
   一周期 2 步，`frameWidth n` 格 = `2·frameWidth n` 步，**没有队列**。→ `pushNoPend_run`
2. **状态有限且固定**：相位 `Ph` 8 个（`pushW` 拆 `pushRd/pushWr`），
   状态 = 相位 × 进位符 = `8 × 4 = 32`，**不随 `n` 变**。
   → `phaseCountFor_eq` / `stateCountFor_eq` / `stateCountFor_indep`
3. **空间账不退化**：写相期间源帧边读边消，带格总数**守恒**，`Cfg.space` 恒等于
   第 `d+1` 层闭式账 `(d+1)(frameBits+1)+1`，与 `24cfdbd` 的 `downRun_space_closed` 逐字一致。
   → `frame_on_tape_ok`
4. `popE`（逐格擦）/ `back`（1 比特进位）：`popNoPend_run` / `pop_push_noPend`。

## 与旧设计的账差（说清楚，不藏）

旧设计 `pend` 在有限状态里**不数**，压相期间 `spaceOfStack = d(fb+1)+1`；
新设计把源帧算在带上，峰值 `(d+1)(fb+1)+1` —— 差**恰好一帧**，
正是 `doublingSpace` 比 `downRun_space_closed` 多出的那格控制位。不是「做崩」，是把旧账里漏数的格子补上。
-/

import PvsNP.SavitchGapClose
import PvsNP.SavitchSpaceBridge

set_option linter.unusedVariables false

namespace PvsNP
namespace SavitchNoPend

open SavitchStackTM SavitchSpaceBridge SavitchGapClose

/-! ## §1 相位集：8 个，固定，不随 `n` 变 -/

/-- δ 表相位。`pushW` 被拆成两个微相位（读带 / 写带），所以是 8 不是 7。 -/
inductive Ph
  | init | test | pushRd | pushWr | descend | popE | back | halt
  deriving DecidableEq, Repr

/-- 相位的显式枚举（有限集的「上界」）。 -/
def phaseList : List Ph :=
  [.init, .test, .pushRd, .pushWr, .descend, .popE, .back, .halt]

theorem mem_phaseList (p : Ph) : p ∈ phaseList := by
  cases p <;> simp [phaseList]

theorem phaseList_length : phaseList.length = 8 := rfl

theorem phaseList_nodup : phaseList.Nodup := by decide

/-- 进位符：状态里最多带**一格**符号（4 个值）。 -/
def carryList : List SG := [.bl, .md, .z0, .z1]

theorem mem_carryList (a : SG) : a ∈ carryList := by
  cases a <;> simp [carryList]

theorem carryList_length : carryList.length = 4 := rfl

/-- 相位个数（写成 `n` 的函数，证它其实与 `n` 无关）。 -/
def phaseCountFor (_n : ℕ) : ℕ := phaseList.length

theorem phaseCountFor_eq (n : ℕ) : phaseCountFor n = 8 := rfl

/-- **不随 `n` 变**：任意两个 `n` 的相位个数相同。 -/
theorem phaseCountFor_indep (n m : ℕ) : phaseCountFor n = phaseCountFor m := rfl

/-- 状态个数 = 相位 × 进位符 = `8 × 4`。 -/
def stateCountFor (_n : ℕ) : ℕ := phaseList.length * carryList.length

theorem stateCountFor_eq (n : ℕ) : stateCountFor n = 32 := rfl

/-- **不随 `n` 变**：32 是常数。 -/
theorem stateCountFor_indep (n m : ℕ) : stateCountFor n = stateCountFor m := rfl

/-- 任一机器状态 `(相位, 进位符)` 都在这 32 个里（有限集的「下界」）。 -/
theorem every_state_mem (q : Ph) (a : SG) : (q, a) ∈ phaseList.product carryList :=
  List.mem_product.mpr ⟨mem_phaseList q, mem_carryList a⟩

/-- 旧设计若把整帧塞状态，要 ≥ `4^(frameWidth n)` 个，无界（接 `L7dx`）。 -/
theorem pend_states_not_constant (B : ℕ) : ∃ n : ℕ, B < 4 ^ frameWidth n :=
  pend_states_unbounded B

/-- 新的 32 个状态，比旧设计对同一 `n` 的状态下界**小得多**。 -/
theorem new_state_count_small (n : ℕ) : stateCountFor n < 4 ^ frameWidth n := by
  rw [stateCountFor_eq]
  have h7 : 7 ≤ frameWidth n := by rw [frame_width_arith]; omega
  have hmono : 4 ^ 7 ≤ 4 ^ frameWidth n := Nat.pow_le_pow_right (by norm_num) h7
  norm_num at hmono
  omega

/-! ## §2 带上配置与空间账（`Cfg.space` 口径） -/

/-- 无队列写相配置：`stack` = 栈面（最近格在前，同 `MSt.stack`），
`scratch` = 带上源帧段，`carry` = **一格**符号（有限状态），`ph` = 相位。 -/
structure K where
  carry : SG
  ph : Ph
  stack : List SG
  scratch : List SG
  deriving DecidableEq, Repr

/-- 带格数，口径 = `Cfg.space`（`left + 1 + right`）；`carry`/`ph` 是有限状态，不数。 -/
def spaceOfK (s : K) : ℕ := s.stack.length + 1 + s.scratch.length

/-- 装成旧机格局（`pend := []`，正好说明队列没了）。 -/
def toMSt (s : K) : MSt := ⟨[], s.stack, s.scratch⟩

/-- **逐字对齐**：`spaceOfK` 就是 `Cfg.space`，`rfl` 级（与 `spaceOfStack` 同口径）。 -/
theorem spaceOfK_eq_cfgSpace (s : K) : spaceOfK s = Cfg.space (toCfg (toMSt s)) := rfl

/-! ## §3 无队列写相：读一格 → 写一格，两步一格 -/

/-- 单步：`pushRd` 从带（`scratch` 头格）读一格进 `carry`；`pushWr` 把 `carry`
写到带（`stack` 头格）。其余相位不动。 -/
def copyStep (s : K) : K :=
  match s.ph with
  | .pushRd =>
      match s.scratch with
      | [] => { s with ph := .halt }
      | a :: t => { s with carry := a, scratch := t, ph := .pushWr }
  | .pushWr => { s with stack := s.carry :: s.stack, ph := .pushRd }
  | _ => s

/-- 一个「读一格 + 写一格」周期（恰好两格动作）。 -/
def copyOne (s : K) : K := copyStep (copyStep s)

theorem copyOne_cons (a : SG) (t stk : List SG) (c : SG) :
    copyOne ⟨c, .pushRd, stk, a :: t⟩ = ⟨a, .pushRd, a :: stk, t⟩ := by
  simp [copyOne, copyStep]

/-- **`k` 个周期的精确轨迹**：源段头 `k` 格倒序搬上目标段，进位符随最后一次读。 -/
theorem copyN_spec (k : ℕ) (c : SG) (src stk : List SG) (h : k ≤ src.length) :
    (copyOne^[k] ⟨c, .pushRd, stk, src⟩).stack = (src.take k).reverse ++ stk ∧
    (copyOne^[k] ⟨c, .pushRd, stk, src⟩).scratch = src.drop k ∧
    (copyOne^[k] ⟨c, .pushRd, stk, src⟩).ph = .pushRd := by
  induction k generalizing c src stk with
  | zero => simp
  | succ k ih =>
      cases src with
      | nil => simp at h
      | cons a t =>
          have h' : k ≤ t.length := by simpa using h
          rw [Function.iterate_succ_apply, copyOne_cons]
          obtain ⟨h1, h2, h3⟩ := ih a t (a :: stk) h'
          exact ⟨by rw [h1]; simp [List.take_succ_cons, List.reverse_cons, List.append_assoc],
                 by rw [h2]; simp [List.drop_succ_cons],
                 by rw [h3]⟩

/-- **无队列压帧**：源帧放带上（`scratch`），`2·frameWidth n` 步逐格搬到栈顶。
`s.carry` 只当初始占位（第一次读就被覆盖），`s.scratch` 进来时须为空。 -/
def pushNoPend (n l r c : ℕ) (s : K) : K :=
  copyOne^[frameWidth n] ⟨s.carry, .pushRd, s.stack, (frame n l r c).reverse⟩

/-- **`pushNoPend_run`**：压帧后栈顶多一整帧、源段清空、相位回到 `pushRd`。
与旧 `push_run` 同形，但**状态里没有队列**。 -/
theorem pushNoPend_run (n l r c : ℕ) (s : K) :
    (pushNoPend n l r c s).stack = frame n l r c ++ s.stack ∧
    (pushNoPend n l r c s).scratch = [] ∧
    (pushNoPend n l r c s).ph = .pushRd := by
  unfold pushNoPend
  have hlen : frameWidth n ≤ (frame n l r c).reverse.length := by simp [frame_length]
  obtain ⟨h1, h2, h3⟩ := copyN_spec (frameWidth n) s.carry (frame n l r c).reverse s.stack hlen
  refine ⟨?_, ?_, h3⟩
  · rw [h1]
    have htake : List.take (frameWidth n) (frame n l r c).reverse = (frame n l r c).reverse :=
      List.take_of_length_le (by simp [frame_length])
    rw [htake, List.reverse_reverse]
  · rw [h2]
    exact List.drop_eq_nil_of_le (by simp [frame_length])

/-- 同帧叠放的长度：`d` 帧 = `d * frameWidth n` 格。 -/
theorem flatten_replicate_length (f : List SG) (d : ℕ) :
    (List.flatten (List.replicate d f)).length = d * f.length := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      ring

/-- 纯算术：`k + d·fw + 1 + (fw-k) = (d+1)·fw + 1`（`k ≤ fw`）。 -/
theorem space_arith (fw d k : ℕ) (hk : k ≤ fw) :
    k + d * fw + 1 + (fw - k) = (d + 1) * fw + 1 := by
  have h : k + (fw - k) = fw := Nat.add_sub_of_le hk
  calc k + d * fw + 1 + (fw - k)
      = (k + (fw - k)) + d * fw + 1 := by ac_rfl
    _ = fw + d * fw + 1 := by rw [h]
    _ = (d + 1) * fw + 1 := by ring

/-! ## §4 空间账不退化（`frame_on_tape_ok`） -/

/-- **写相第 `k` 格时的 `Cfg.space`**：源帧边读边消，总数守恒 ——
恒为 `(d+1)·frameWidth n + 1`，与 `k` 无关。 -/
theorem pushNoPend_space_mid (n l r c d k : ℕ) (hk : k ≤ frameWidth n) :
    spaceOfK (copyOne^[k] ⟨SG.bl, .pushRd,
        List.flatten (List.replicate d (frame n l r c)), (frame n l r c).reverse⟩)
      = (d + 1) * frameWidth n + 1 := by
  have hsrc : (frame n l r c).reverse.length = frameWidth n := by simp [frame_length]
  have hk' : k ≤ (frame n l r c).reverse.length := by rw [hsrc]; exact hk
  obtain ⟨h1, h2, _⟩ := copyN_spec k SG.bl (frame n l r c).reverse
    (List.flatten (List.replicate d (frame n l r c))) hk'
  unfold spaceOfK
  rw [h1, h2]
  simp only [List.length_append, List.length_reverse, List.length_take, List.length_drop,
    flatten_replicate_length, frame_length, hsrc, Nat.min_eq_left hk]
  exact space_arith (frameWidth n) d k hk

/-- **`frame_on_tape_ok`**：帧留在带上时，`Cfg.space` 恰等于第 `d+1` 层的闭式账，
与 `24cfdbd` 的 `downRun_space_closed` **逐字一致**。空间账不退化。 -/
theorem frame_on_tape_ok (n l r c d k : ℕ) (hk : k ≤ frameWidth n) :
    spaceOfK (copyOne^[k] ⟨SG.bl, .pushRd,
        List.flatten (List.replicate d (frame n l r c)), (frame n l r c).reverse⟩)
      = Cfg.space (toCfg (downRun n l r c (d + 1) ⟨[], [], []⟩)) := by
  rw [pushNoPend_space_mid n l r c d k hk, downRun_space_closed, frameWidth_eq]

/-- 压帧完成后的账（`k = frameWidth n`）：与旧栈机同深度 `d+1` 的闭式账相等。 -/
theorem pushNoPend_no_degrade (n l r c d : ℕ) :
    spaceOfK (pushNoPend n l r c ⟨SG.bl, .pushRd,
        List.flatten (List.replicate d (frame n l r c)), []⟩)
      = Cfg.space (toCfg (downRun n l r c (d + 1) ⟨[], [], []⟩)) := by
  unfold pushNoPend
  exact frame_on_tape_ok n l r c d (frameWidth n) le_rfl

/-- **仍在预算内**：写第 `d+1` 帧的峰值 ≤ `doublingSpace (doublingDepth n) n`。 -/
theorem frame_on_tape_in_budget (n d : ℕ) (hd : d + 1 ≤ doublingDepth n) :
    (d + 1) * (frameBits n + 1) + 1 ≤ doublingSpace (doublingDepth n) n := by
  unfold doublingSpace
  have hw : 1 ≤ frameBits n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  calc (d + 1) * (frameBits n + 1) + 1
      ≤ (d + 1) * (frameBits n + 1) + (frameBits n + 1) := Nat.add_le_add_left hw _
    _ = (d + 2) * (frameBits n + 1) := by ring
    _ ≤ (doublingDepth n + 1) * (frameBits n + 1) :=
        Nat.mul_le_mul_right _ (by omega)

/-- 与旧账的差额恰好一帧（旧账把 `pend` 漏数了）。 -/
theorem new_account_peak_slack (n d : ℕ) :
    (d + 1) * (frameBits n + 1) + 1 = d * (frameBits n + 1) + 1 + (frameBits n + 1) := by
  ring

/-! ## §5 `popE` / `back`（额度内补齐） -/
/-- 擦相单步：擦栈顶一格。 -/
def eraseStep (s : K) : K := { s with stack := s.stack.drop 1 }

theorem eraseN_spec (k : ℕ) (s : K) :
    (eraseStep^[k] s).stack = s.stack.drop k ∧ (eraseStep^[k] s).scratch = s.scratch := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨h1, h2⟩ := ih (eraseStep s)
      refine ⟨?_, ?_⟩
      · rw [h1]
        show List.drop k (List.drop 1 s.stack) = List.drop (k + 1) s.stack
        rw [List.drop_drop, Nat.add_comm]
      · rw [h2]; rfl

/-- 弹一帧：`frameWidth n` 步逐格擦。 -/
def popNoPend (n : ℕ) (s : K) : K := eraseStep^[frameWidth n] s

/-- **`popNoPend_run`**：擦相后栈面 = 原栈去掉顶上一帧。 -/
theorem popNoPend_run (n : ℕ) (s : K) :
    (popNoPend n s).stack = s.stack.drop (frameWidth n) ∧
    (popNoPend n s).scratch = s.scratch :=
  eraseN_spec (frameWidth n) s

/-- **压-弹互逆**：弹掉刚压的帧，栈面回原样（源段本来就是空的）。 -/
theorem pop_push_noPend (n l r c : ℕ) (s : K) (hs : s.scratch = []) :
    (popNoPend n (pushNoPend n l r c s)).stack = s.stack := by
  rw [(popNoPend_run n _).1, (pushNoPend_run n l r c s).1, ← frame_length n l r c, List.drop_left]

/-- `back` 相位只带 1 比特（`z0`/`z1` 二选一），不引入增长的状态。 -/
def backStep (b : SG) (s : K) : K := { s with carry := b }

theorem back_carry_bit (b : SG) (hb : b = SG.z0 ∨ b = SG.z1) (s : K) :
    (backStep b s).carry = SG.z0 ∨ (backStep b s).carry = SG.z1 := by
  rw [backStep]; simpa using hb

/-! ## §6 数值自检 -/

example : phaseList.length = 8 := rfl
example : stateCountFor 1024 = 32 := rfl
example : frameWidth 4 = 13 := by decide

/-! ## §7 公理自检 -/

#print axioms phaseCountFor_eq
#print axioms phaseCountFor_indep
#print axioms stateCountFor_eq
#print axioms stateCountFor_indep
#print axioms every_state_mem
#print axioms new_state_count_small
#print axioms spaceOfK_eq_cfgSpace
#print axioms copyN_spec
#print axioms pushNoPend_run
#print axioms pushNoPend_space_mid
#print axioms frame_on_tape_ok
#print axioms pushNoPend_no_degrade
#print axioms frame_on_tape_in_budget
#print axioms popNoPend_run
#print axioms pop_push_noPend

end SavitchNoPend
end PvsNP
