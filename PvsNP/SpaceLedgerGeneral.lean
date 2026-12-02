import PvsNP.SpaceLedgerV3

/-!
# L7bw · 空间账通用 k：闭式、双边夹、单步空间增长

交接卡：`CARD_L7bw_空间账通用.md`。审计（`AUDIT_K_GENERAL.md` 第 37/38 行）判
`SpaceLedgerV3` 两条属「易」档：**签名已通用，只差拼装**。本文件核实该判断并补两块：

1. **通用重述**：`tapeLen` 的闭式 / 上界 / 步后相等，全部显式 `∀ k m n`；
2. **下界（审计第 2 条）**：`tapeLen` 不是某个上界估计，而是**精确长度**
   （`tapeLen_eq_append_length` 是等式），故不需要再证「≥ 实际格数」；本文件把
   有用的话写成**双边夹**：精确主项系数 `5(k+1)·m + (k+1)·n` 是下界、`C = 10` 是上界，
   且 `k = 1` 时 `C = 10` 不可再降（引用 `tapeLen_sharp_k1`）；
3. **通用 k 空间主定理（审计第 3 条）**：`stepV2_space` —— 编码层 `xstep` 一步
   **至多涨一格**（只有左/右撞墙那两支插 blank），`t` 步后数据格数 `≤ n + t`，
   于是整带 `≤ 10·(m·k + (n+t)·k + k + 1)`；若一步不撞墙则**逐字不变**。

## 审计判断的回答

对：`tapeLen_closed / tapeLen_affine / tapeLen_bound / tapeLen_step_eq'`
的签名本来就在 `k` 上自由，推广只是换名重申，**没有重证任何东西**。
真正缺的是「一步涨多少格」这条**机器层**事实（§3），它跟 `k` 无关但也从未在本
账里出现。
-/

set_option autoImplicit false

namespace PvsNP
namespace SpaceLedgerGeneral

open PvsNP.SimStepExact PvsNP.TableLookup PvsNP.TableOnTape PvsNP.TapeV3
open PvsNP.SpaceLedgerV3

/-! ## 1. 通用重述（`∀ k m n`，零重证） -/

/-- 闭式，显式 `∀ k m n`：`5mk + nk + 2k + 5m + n + 6`。 -/
theorem tapeLen_general (k m n : ℕ) :
    tapeLen k m n = 5 * (m * k) + n * k + 2 * k + 5 * m + n + 6 :=
  SpaceLedgerV3.tapeLen_closed k m n

/-- 仿射形：`(5(k+1))·m + (k+1)·n + (2k+6)` —— 对 `m`、`n` 的**精确系数**。 -/
theorem tapeLen_affine_general (k m n : ℕ) :
    tapeLen k m n = (5 * (k + 1)) * m + (k + 1) * n + (2 * k + 6) :=
  SpaceLedgerV3.tapeLen_affine k m n

/-- 上界，显式 `∀ k m n`（`1 ≤ k`）。 -/
theorem tapeLen_bound_general (k m n : ℕ) (hk : 1 ≤ k) :
    tapeLen k m n ≤ 10 * (m * k + n * k + k + 1) :=
  SpaceLedgerV3.tapeLen_bound k m n hk

/-- 步后相等，显式 `∀ k n`：数据格数不变 ⇒ 编码长度逐字相等。 -/
theorem tapeLen_step_general (k n : ℕ) {c c' : XCfg}
    (hc : c.left.length + c.right.length = n)
    (hc' : c'.left.length + c'.right.length = n) :
    (encodeV3 k c').length = (encodeV3 k c).length :=
  SpaceLedgerV3.tapeLen_step_eq' k n hc hc'

/-- 整带长度 = `tapeLen`（表项数、数据格数都代进去）。 -/
theorem space_eq_tapeLen (k m n : ℕ) (T : List TableEntry) (c : XCfg)
    (hm : T.length = m) (hn : c.left.length + c.right.length = n) :
    (tableTape k T ++ encodeV3 k c).length = tapeLen k m n := by
  rw [tapeLen_eq_append_length, hm, hn]

/-! ## 2. 下界：`tapeLen` 是精确值，主项系数即下界 -/

/-- 表区单项下界：`5(k+1)·m` 一格不少（`tapeLen_affine` 的前项）。 -/
theorem tableLen_ge (k m : ℕ) : 5 * (k + 1) * m ≤ tapeLen k m 0 + 0 := by
  rw [tapeLen_affine_general]
  omega

/-- 配置区单项下界：`(k+1)·n` 一格不少。 -/
theorem cfg_part_ge (k n : ℕ) : (k + 1) * n ≤ tapeLen k 0 n := by
  rw [tapeLen_affine_general]
  omega

/-- **双边夹**：`5mk + nk + 2k + 6 ≤ tapeLen k m n ≤ 10·(mk + nk + k + 1)`（`1 ≤ k`）。
左边是闭式丢掉 `5m + n`；右边是审计的 `C = 10`。 -/
theorem tapeLen_sandwich (k m n : ℕ) (hk : 1 ≤ k) :
    5 * (m * k) + n * k + 2 * k + 6 ≤ tapeLen k m n ∧
      tapeLen k m n ≤ 10 * (m * k + n * k + k + 1) := by
  constructor
  · rw [tapeLen_general]; omega
  · exact tapeLen_bound_general k m n hk

/-- `C = 10` 在 `k = 1` 处不可降：`k = n = 1` 时上界 − 实值恒为 `20`，
比值随 `m → ∞` 趋于 `10`（即 `tapeLen k m n` 对 `m` 的斜率是 `5(k+1)`，
`k = 1` 就是 `10`）。 -/
theorem tapeLen_sharp_general (m : ℕ) :
    tapeLen 1 m 1 + 20 = 10 * (m * 1 + 1 * 1 + 1 + 1) :=
  SpaceLedgerV3.tapeLen_sharp_k1 m

/-! ## 3. 通用 k 空间主定理：一步至多涨一格 -/

/-- 数据格数（左带 + 右带，不含读头格）。 -/
def cells (c : XCfg) : ℕ := c.left.length + c.right.length

/-- **`xmove` 至多涨一格**：只有左/右撞墙那两支插 blank；原地与两侧非空逐字相等。 -/
theorem xmove_cells_le (b st' a' : ℕ) (c : XCfg) (d : Dir) :
    cells (xmove b st' a' c d) ≤ cells c + 1 := by
  obtain ⟨l, hd, r, st⟩ := c
  cases d with
  | stay => simp [xmove, cells]
  | left =>
    cases l with
    | nil => simp [xmove, cells]
    | cons x l' => simp [xmove, cells]; omega
  | right =>
    cases r with
    | nil => simp [xmove, cells]
    | cons x r' => simp [xmove, cells]; omega

/-- 单步：`xstep` 命中一条转移 ⇒ 格数至多 `+1`。 -/
theorem xstep_cells_le (T : XTM) {c c' : XCfg} (h : xstep T c = some c') :
    cells c' ≤ cells c + 1 := by
  unfold xstep at h
  cases hl : lookup T.table c.st c.head with
  | none => simp [hl] at h
  | some p =>
    simp only [hl, Option.map_some, Option.some.injEq] at h
    rw [← h]
    exact xmove_cells_le T.blank p.1 p.2.1 c (dirOf p.2.2)

/-- `t` 步：格数至多 `n + t`。 -/
theorem xrun_cells_le (T : XTM) (t : ℕ) {c c' : XCfg}
    (h : xrun T t c = some c') : cells c' ≤ cells c + t := by
  induction t generalizing c with
  | zero =>
    rw [xrun_zero] at h
    simp only [Option.some.injEq] at h
    subst h
    simp [cells]
  | succ n ih =>
    rw [xrun_succ] at h
    cases h₁ : xstep T c with
    | none => simp [h₁] at h
    | some c₁ =>
      simp only [h₁, Option.bind_some] at h
      have hA := xstep_cells_le T h₁
      have hB := ih h
      omega

/-- **`stepV2_space`（通用 `k` 空间主定理）**：从表项数 `m`、数据格数 `n` 的编码配置
出发跑 `t` 步，整带长 `≤ 10·(m·k + (n+t)·k + k + 1)`。
即：单步开销 `O(k)`、`t` 步累计只多 `t` 格（撞墙插 blank 的总账）。 -/
theorem stepV2_space (k m t n : ℕ) (hk : 1 ≤ k) (T : XTM) {c c' : XCfg}
    (hm : T.table.length = m) (hn : cells c = n)
    (h : xrun T t c = some c') :
    (tableTape k T.table ++ encodeV3 k c').length
      ≤ 10 * (m * k + (n + t) * k + k + 1) := by
  have hcell : cells c' ≤ n + t := by
    have := xrun_cells_le T t h
    omega
  calc (tableTape k T.table ++ encodeV3 k c').length
      = tapeLen k T.table.length (cells c') :=
        tapeLen_eq_append_length k T.table c'
    _ = tapeLen k m (cells c') := by rw [hm]
    _ ≤ tapeLen k m (n + t) := SpaceLedgerV3.tapeLen_mono_config k m hcell
    _ ≤ 10 * (m * k + (n + t) * k + k + 1) :=
        SpaceLedgerV3.tapeLen_bound k m (n + t) hk

/-- **精确版**：若 `t` 步后数据格数原样不变，整带长恰是 `tapeLen k m n`，
不是估计。这就是审计第 2 条要的「下界即实值」——`tapeLen` 是长度本身。 -/
theorem stepV2_space_exact (k m n : ℕ) (T : XTM) {c c' : XCfg}
    (hm : T.table.length = m) (_hn : cells c = n) (hn' : cells c' = n) :
    (tableTape k T.table ++ encodeV3 k c').length = tapeLen k m n :=
  space_eq_tapeLen k m n T.table c' hm hn'

end SpaceLedgerGeneral
end PvsNP

#print axioms PvsNP.SpaceLedgerGeneral.tapeLen_general
#print axioms PvsNP.SpaceLedgerGeneral.tapeLen_affine_general
#print axioms PvsNP.SpaceLedgerGeneral.tapeLen_bound_general
#print axioms PvsNP.SpaceLedgerGeneral.tapeLen_step_general
#print axioms PvsNP.SpaceLedgerGeneral.space_eq_tapeLen
#print axioms PvsNP.SpaceLedgerGeneral.tapeLen_sandwich
#print axioms PvsNP.SpaceLedgerGeneral.tapeLen_sharp_general
#print axioms PvsNP.SpaceLedgerGeneral.xmove_cells_le
#print axioms PvsNP.SpaceLedgerGeneral.xstep_cells_le
#print axioms PvsNP.SpaceLedgerGeneral.xrun_cells_le
#print axioms PvsNP.SpaceLedgerGeneral.stepV2_space
#print axioms PvsNP.SpaceLedgerGeneral.stepV2_space_exact
