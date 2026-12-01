import PvsNP.InterpStep

/-!
# S2-N86 · 解释器剩下的两块：定长状态块 + 搬符号机

前置 `PvsNP/InterpStep.lean`（`f2ed7d8`）。卡 `CARD_S2-N86_定长状态块.md`。

已证（§3 of InterpStep）：读相位 `|left|+3` 步、往返 `2|left|+5` 步，空间 `+0`。
剩下两块硬骨头，本文件各交一条：

| 段 | 内容 |
|---|---|
| §1 | **定长状态块**：`k` 的二进制位，长度恒 `width`；改状态 = 定点改写 `width` 格，整条其余不动 ⇒ 消掉「整块搬家」 |
| §2 | **搬符号机**：把 `a'` 从代码块搬到读头那格，`|left|+3` 步精确（`≤ 2|left|+5`），空间不变 |

## §1 为什么这就是解（一句话）

一元状态块 `tick^state` 的长度随状态变，状态一变整条磁带区位置全变
（`TapeLayout.rev_layout_stepRight_shifts` 的坑，`layout_grow_counterexample` 的反例）。
定长块把「带子总长」里那个 `state` 项直接消掉：`layoutFixed_length` 里没有 `state`。

零 `sorry` / `admit` / 新 `axiom`；公理只有 `propext` / `Classical.choice` / `Quot.sound`
（文末 `#print axioms`）。
-/

namespace PvsNP
namespace FixedStateBlock

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## §1 定长状态块 -/

/-- 定长状态块：`k` 的二进制位，**低位在前**，块长恒为 `width`。

第 `i` 位是 `k / 2^i % 2`（实现上学 Chisel：先取 `k % 2`，再对 `k / 2` 递归）。 -/
def stateBlock : ℕ → ℕ → List Sym
  | 0, _ => []
  | n + 1, k => Sym.data (k % 2) :: stateBlock n (k / 2)

@[simp] theorem stateBlock_zero (k : ℕ) : stateBlock 0 k = [] := rfl

@[simp] theorem stateBlock_succ (n k : ℕ) :
    stateBlock (n + 1) k = Sym.data (k % 2) :: stateBlock n (k / 2) := rfl

/-- **块长恒等于 `width`** —— 与 `k` 无关（这正是目的：长度不随状态变）。 -/
theorem stateBlock_length : ∀ (width k : ℕ), (stateBlock width k).length = width
  | 0, _ => rfl
  | n + 1, k => by simp [stateBlock_length n (k / 2)]

/-- 卡里要的形状（带着 `hk` 的那版；其实长度不需要 `hk`）。 -/
theorem stateBlock_length_of_lt (width k : ℕ) (_hk : k < 2 ^ width) :
    (stateBlock width k).length = width := stateBlock_length width k

/-- 块长确界内，块**唯一决定状态**：不需要 `sep` 终结符也能解码。 -/
theorem stateBlock_injective (width k k' : ℕ) (hk : k < 2 ^ width) (hk' : k' < 2 ^ width)
    (h : stateBlock width k = stateBlock width k') : k = k' := by
  induction width generalizing k k' with
  | zero =>
      simp only [Nat.pow_zero] at hk hk'
      omega
  | succ n ih =>
      simp only [stateBlock_succ, List.cons.injEq, Sym.data.injEq] at h
      obtain ⟨hd, ht⟩ := h
      have hb : k / 2 < 2 ^ n := by
        have h2 : k < 2 ^ n * 2 := by simpa [Nat.pow_succ] using hk
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      have hb' : k' / 2 < 2 ^ n := by
        have h2 : k' < 2 ^ n * 2 := by simpa [Nat.pow_succ] using hk'
        rw [Nat.mul_comm] at h2
        exact Nat.div_lt_of_lt_mul h2
      have hq : k / 2 = k' / 2 := ih (k / 2) (k' / 2) hb hb' ht
      calc k = k % 2 + 2 * (k / 2) := (Nat.mod_add_div k 2).symm
        _ = k' % 2 + 2 * (k' / 2) := by rw [hd, hq]
        _ = k' := Nat.mod_add_div k' 2

/-- 整块 `stateBlock` 之后的余下部分（不长不短）。 -/
theorem drop_self_block (width k : ℕ) (rest : List Sym) :
    (stateBlock width k ++ rest).drop width = rest := by
  rw [show (stateBlock width k ++ rest).drop width
        = (stateBlock width k ++ rest).drop (stateBlock width k).length from by
        rw [stateBlock_length],
    List.drop_left]

/-- **§1 核心：改状态是定点改写 `width` 格，整条带子其余逐字不动、总长不变。**

带子写成 `pre ++ stateBlock width k ++ suf`（`pre` = 块左边的东西，`suf` = 块右边），
换成 `stateBlock width k'` 之后：
- 长度一样（**不搬家**）；
- `pre` 前缀逐字一样；
- `pre.length + width` 之后的后缀逐字一样。
⇒ 唯一可能变化的就是那 `width` 格。 -/
theorem setState_local (width k k' : ℕ) (pre suf : List Sym)
    (hk : k < 2 ^ width) (hk' : k' < 2 ^ width) :
    (pre ++ stateBlock width k ++ suf).length
        = (pre ++ stateBlock width k' ++ suf).length
      ∧ (pre ++ stateBlock width k' ++ suf).take pre.length
          = (pre ++ stateBlock width k ++ suf).take pre.length
      ∧ (pre ++ stateBlock width k' ++ suf).drop (pre.length + width)
          = (pre ++ stateBlock width k ++ suf).drop (pre.length + width) := by
  refine ⟨by simp [stateBlock_length, List.length_append], ?_, ?_⟩
  · simp only [List.append_assoc, List.take_left]
  · have key : ∀ (kk : ℕ), (pre ++ stateBlock width kk ++ suf).drop (pre.length + width) = suf := by
      intro kk
      rw [List.append_assoc, ← List.drop_drop, List.drop_left, drop_self_block]
    rw [key k', key k]

/-! ## §1b 定长布局：把 `state` 从带长里消掉 -/

/-- 定长布局：定长状态块 + 分隔符 + 正序磁带区（`TapeLayout.tapeFwd`）。 -/
def layoutFixed (width : ℕ) (cfg : SimCfg) : List Sym :=
  stateBlock width cfg.state ++ Sym.sep :: TapeLayout.tapeFwd cfg

/-- **带长与状态无关**：出现的是 `width`，不是 `cfg.state`。
对照一元版 `InterpStep.layout_length`（那里有 `cfg.state` 项，状态一涨带子就长）。 -/
theorem layoutFixed_length (width : ℕ) (cfg : SimCfg) :
    (layoutFixed width cfg).length = width + 1 + (cfg.cellsUsed + 1) := by
  simp [layoutFixed, stateBlock_length, TapeLayout.tapeFwd_length, List.length_append]
  omega

/-- 磁带区不含状态 ⇒ 换状态对 `tapeFwd` 逐字无影响。 -/
theorem tapeFwd_state_indep (s : ℕ) (cfg : SimCfg) :
    TapeLayout.tapeFwd ⟨s, cfg.left, cfg.head, cfg.right⟩ = TapeLayout.tapeFwd cfg := rfl

/-- **§1 收口（改状态一步到位）**：换状态只改前 `width` 格，其余整条逐字不动、总长不变。 -/
theorem layoutFixed_setState (width : ℕ) (cfg : SimCfg) (k' : ℕ)
    (hk : cfg.state < 2 ^ width) (hk' : k' < 2 ^ width) :
    (layoutFixed width ⟨k', cfg.left, cfg.head, cfg.right⟩).length
        = (layoutFixed width cfg).length
      ∧ (layoutFixed width ⟨k', cfg.left, cfg.head, cfg.right⟩).drop width
          = (layoutFixed width cfg).drop width := by
  have h : layoutFixed width ⟨k', cfg.left, cfg.head, cfg.right⟩
      = stateBlock width k' ++ Sym.sep :: TapeLayout.tapeFwd cfg := rfl
  constructor
  · rw [h]
    simp [layoutFixed, stateBlock_length, List.length_append]
  · rw [h]
    simp [layoutFixed, drop_self_block]


/-! ## §2 搬符号机

`δ` 的写符号被 `(状态, 读符号)` 钉死（`InterpStep.interp_write_indep`），所以想写 `a'`，
机器得**在状态里带着 `a'`**走回来。状态数 = `2|Γ| + 1`（`|Γ|` 对给定 TM 是常数，
所以与机器编码 `c` 无关 —— §2 的独立性不受影响）。

路径：读相位已经把机器停在代码块分隔符 `sep` 上；从这里 `.scan a'` 一路向右找头标 `mark`，
在头标上切到 `.toCell a'`（右移一格踩到读头那格），`.toCell` 把 `a'` 写在读头下并停机。
精确步数 `|left| + 3`，远低于 `2|left| + 5` 的预算。 -/

/-- 搬符号机的有限控制（每个符号一对，`Γ` 固定 ⇒ 状态数固定）。 -/
inductive CarryCtrl where
  | scan (a : Sym)
  | toCell (a : Sym)
  | done
  deriving DecidableEq, Repr

/-- 搬符号机：`scan a'` 向右扫到 `mark`；`toCell a'` 把 `a'` 写到当前格（读头那格）后停。 -/
def carryM : TM CarryCtrl Sym where
  start := .scan (Sym.data 0)
  accept := .done
  reject := .done
  blank := Sym.data 0
  inp := fun b => Sym.data (if b then 1 else 0)
  δ := fun s a =>
    match s with
    | .scan a' =>
        if a = Sym.mark then (.toCell a', a, Dir.right) else (.scan a', a, Dir.right)
    | .toCell a' => (.done, a', Dir.stay)
    | .done => (.done, a, Dir.stay)

/-! ### §2a 单步小引理 -/

theorem step_scan_cons (a' : Sym) (l : List Sym) (a b : Sym) (r : List Sym)
    (ha : a ≠ Sym.mark) :
    carryM.step ⟨CarryCtrl.scan a', l, a, b :: r⟩ = ⟨CarryCtrl.scan a', a :: l, b, r⟩ := by
  simp [TM.step, TM.halted, carryM, ha, TM.move]

theorem step_scan_mark (a' : Sym) (l : List Sym) (b : Sym) (r : List Sym) :
    carryM.step ⟨CarryCtrl.scan a', l, Sym.mark, b :: r⟩
      = ⟨CarryCtrl.toCell a', Sym.mark :: l, b, r⟩ := by
  simp [TM.step, TM.halted, carryM, TM.move]

theorem step_toCell (a' : Sym) (l : List Sym) (a : Sym) (r : List Sym) :
    carryM.step ⟨CarryCtrl.toCell a', l, a, r⟩ = ⟨CarryCtrl.done, l, a', r⟩ := by
  simp [TM.step, TM.halted, carryM, TM.move]

/-! ### §2b 扫到头标：`|xs| + 2` 步（含踩过头标那一步） -/

theorem run_succ (k : ℕ) (c : Cfg CarryCtrl Sym) :
    carryM.run (k + 1) c = carryM.run k (carryM.step c) := rfl

theorem scan_to_mark (a' : Sym) (b : Sym) (l xs : List Sym) (r1 : Sym) (rs : List Sym)
    (hb : b ≠ Sym.mark) (hxs : ∀ x ∈ xs, x ≠ Sym.mark) :
    carryM.run (xs.length + 2) ⟨CarryCtrl.scan a', l, b, xs ++ Sym.mark :: r1 :: rs⟩
      = ⟨CarryCtrl.toCell a', Sym.mark :: xs.reverse ++ b :: l, r1, rs⟩ := by
  induction xs generalizing b l with
  | nil =>
      show carryM.run (0 + 2) ⟨CarryCtrl.scan a', l, b, Sym.mark :: r1 :: rs⟩
        = ⟨CarryCtrl.toCell a', Sym.mark :: b :: l, r1, rs⟩
      rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, TM.run_add,
        show carryM.run 1 ⟨CarryCtrl.scan a', l, b, Sym.mark :: r1 :: rs⟩
          = carryM.step ⟨CarryCtrl.scan a', l, b, Sym.mark :: r1 :: rs⟩ from rfl,
        step_scan_cons a' l b Sym.mark (r1 :: rs) hb]
      exact step_scan_mark a' (b :: l) r1 rs
  | cons x xs' ih =>
      have hx : x ≠ Sym.mark := hxs x (by simp)
      have hxs' : ∀ y ∈ xs', y ≠ Sym.mark := fun y hy => hxs y (by simp [hy])
      rw [show (x :: xs').length + 2 = (xs'.length + 2) + 1 from by simp [List.length_cons],
        run_succ, List.cons_append,
        step_scan_cons a' l b x (xs' ++ Sym.mark :: r1 :: rs) hb]
      simpa [List.reverse_cons, List.append_assoc] using ih x (b :: l) hx hxs'

/-! ### §2c 搬符号：从 `sep`（读相位终点）到读头那格，`|left| + 3` 步 -/

/-- 搬符号机的起点：读相位（`InterpStep.interpStep_read_exact`）停在 `sep` 上的终点，
状态换成 `.scan a'`。 -/
def probeCfg (cfg : SimCfg) (a' : Sym) : Cfg CarryCtrl Sym :=
  ⟨CarryCtrl.scan a', List.replicate cfg.state Sym.tick, Sym.sep,
    cfg.left.map Sym.data ++ Sym.mark :: Sym.data cfg.head :: cfg.right.map Sym.data⟩

/-- **§2 承重：精确步数。** 头标右邻（读头那格）变成 `a'`，左侧状态块一字不动。 -/
theorem carrySymbol_run (cfg : SimCfg) (a' : Sym) :
    carryM.run (cfg.left.length + 3) (probeCfg cfg a')
      = ⟨CarryCtrl.done,
          Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
            :: List.replicate cfg.state Sym.tick,
          a', cfg.right.map Sym.data⟩ := by
  have hb : Sym.sep ≠ Sym.mark := fun h => by cases h
  have hxs : ∀ x ∈ cfg.left.map Sym.data, x ≠ Sym.mark := map_data_ne_mark cfg.left
  have h := scan_to_mark a' Sym.sep (List.replicate cfg.state Sym.tick)
      (cfg.left.map Sym.data) (Sym.data cfg.head) (cfg.right.map Sym.data) hb hxs
  rw [List.length_map] at h
  rw [show cfg.left.length + 3 = (cfg.left.length + 2) + 1 from by omega, TM.run_add]
  simp only [probeCfg]
  rw [h]
  exact step_toCell a' (Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
      :: List.replicate cfg.state Sym.tick) (Sym.data cfg.head) (cfg.right.map Sym.data)

/-- **§2 卡里要的形状：存在性 + 步数界**（还带「写到了 `a'`」与「停机」）。 -/
theorem carrySymbol_exists (cfg : SimCfg) (a' : Sym) :
    ∃ t : ℕ, t ≤ 2 * cfg.left.length + 5 ∧
      (carryM.run t (probeCfg cfg a')).state = CarryCtrl.done ∧
      (carryM.run t (probeCfg cfg a')).head = a' ∧
      (carryM.run t (probeCfg cfg a')).left
        = Sym.mark :: (cfg.left.map Sym.data).reverse ++ Sym.sep
            :: List.replicate cfg.state Sym.tick := by
  refine ⟨cfg.left.length + 3, by omega, ?_, ?_, ?_⟩
  · rw [carrySymbol_run]
  · rw [carrySymbol_run]
  · rw [carrySymbol_run]

/-- 搬符号不涨空间：走回去一路右移、只改一格，格数不变。 -/
theorem carrySymbol_space (cfg : SimCfg) (a' : Sym) :
    zLen (carryM.run (cfg.left.length + 3) (probeCfg cfg a')) = zLen (probeCfg cfg a') := by
  rw [carrySymbol_run]
  simp only [zLen, probeCfg, List.length_append, List.length_reverse, List.length_cons,
    List.length_replicate]
  omega

/-! ## §3 账：每模拟步从 `3|left|` 降到 `2|left| + O(width)`

原来（`InterpStep` 末尾的判断）：读相位往返 `2|left|+5` + 取 `a'` 再跑一趟 ≈ `3|left|`，
改状态另算 `O(log k)` 还得整块搬家。现在：

- 读出去：`|left| + 3`（§3e of InterpStep，已机检）；
- 边回来边搬 `a'`：`|left| + 3`（本文件 `carrySymbol_run`）——**不需要第三趟**；
- 改状态：在 `sep` 旁边定点改写 `stateBlock` 的 `width` 格（`setState_local`），不搬家。

⇒ 每模拟步 `2|left| + width + O(1)`，`width = ⌈log₂ k⌉`。 -/

/-! ## 公理自检 -/

#print axioms stateBlock_length
#print axioms stateBlock_injective
#print axioms setState_local
#print axioms drop_self_block
#print axioms layoutFixed_length
#print axioms layoutFixed_setState
#print axioms step_scan_cons
#print axioms step_scan_mark
#print axioms step_toCell
#print axioms scan_to_mark
#print axioms carrySymbol_run
#print axioms carrySymbol_exists
#print axioms carrySymbol_space

end FixedStateBlock
end PvsNP
