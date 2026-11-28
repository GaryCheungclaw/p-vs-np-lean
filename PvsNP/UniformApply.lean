import PvsNP.UniformPatch

/-!
# 值驱动的写格机（`UniformApply`）—— 第一块：`cmpLe`

`UniformPatch` 交了两个零编译期参数的机器（`posIn` 定位、`patchAt` 就地改写）。
要把它们接到 `applyTM` 的逐字出口上，还缺三件东西：

1. **`cmpLe`**：运行期比较两个一元块 `a ≤ b`（两出口分相 `le` / `gt`）。
   `wsym W g' c = if c ≤ W − (g'+2) then hz else ho` 的判据正是「运行期值 ≤ 运行期值」，
   而 `W − (g'+2)` 也是运行期数出来的 ⇒ 需要这台比较机。
2. `wsymFrom`：右行写 `W−1` 位、写模式由 `g'` 块驱动。
3. `patchSymFrom`：`posIn → patchAt → 按方向摆头`，出口逐字对齐 `applyTM`。

本文件交付 ① `cmpLe` 与 ② `wsymFrom`（③ `patchSymFrom` 的拆段配方见
`NOTES_P17_UNIFORMAPPLY.md`）。

## `cmpLe` 的语义

入口（`a ≥ 1`）：
```
⟨scanA 0, L, hw, hw^(a−1) ++ [ho] ++ hw^b ++ [ho] ++ t⟩
```
即「头在 `a` 块首符号」，两块各以 `ho` 收尾，之后是尾巴 `t`。

相位：
- `scanA k`：右行数 `a` 块（`k` 是已数个数，**运行期计数器，只在状态里**）；
- `checkB k`：跨过 `a` 的收尾 `ho` 后，在 `b` 块里把 `k` 减到 0：
  撞到 `hw` 且 `k = 0` → `le`；撞到 `ho` 且 `k = 0` → `le`；撞到 `ho` 且 `k ≠ 0` → `gt`。

**零改写**：整台机器只移动读头、只改状态 ⇒ 两块原样保留（`cmpLe_space` 直接由此）。

出口（逐字）：
- `a = b`：`⟨le, hw^a ++ [ho] ++ hw^a ++ L, ho, t⟩`，`2a+2` 步；
- `a < b`（`b = a+c, c ≥ 1`）：`⟨le, hw^a ++ [ho] ++ hw^a ++ L, hw, hw^(c−1) ++ [ho] ++ t⟩`，`2a+2` 步；
- `b < a`：`⟨gt, hw^b ++ [ho] ++ hw^a ++ L, ho, t⟩`，`a+b+2` 步。
-/

set_option autoImplicit false

namespace PvsNP
namespace UniformApply

open PvsNP.HeadTM3
open PvsNP.UniformPatch (runOneR runOneS repc rep_split)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-! ## 1. 状态与转移表 -/

/-- 相位：`scanA k` 数 `a` 块；`checkB k` 在 `b` 块里把 `k` 减到 0；
`le` / `gt` 是两个出口（`accept = le`、`reject = gt`）。 -/
inductive CS
  | scanA (k : ℕ)
  | checkB (k : ℕ)
  | le
  | gt
  deriving DecidableEq, Repr

/-- 转移表。没有任何 `a`、`b` 常量：全部从带上读进状态计数器。 -/
def cδ : CS → ΓH → CS × ΓH × Dir
  | .scanA k, g =>
      if g = hw then (.scanA (k + 1), g, Dir.right) else (.checkB k, g, Dir.right)
  | .checkB k, g =>
      if g = hw then
        (if k = 0 then (.le, g, Dir.stay) else (.checkB (k - 1), g, Dir.right))
      else if g = ho then
        (if k = 0 then (.le, g, Dir.stay) else (.gt, g, Dir.stay))
      else (.gt, g, Dir.stay)
  | .le, g => (.le, g, Dir.stay)
  | .gt, g => (.gt, g, Dir.stay)

/-- 两个一元块的 `a ≤ b` 比较机。 -/
def cmpLe : TM CS ΓH where
  start := .scanA 0
  accept := .le
  reject := .gt
  blank := hz
  inp := inpB
  δ := cδ

theorem cmpLe_blank : cmpLe.blank = hz := rfl

/-! ## 2. 转移表的值 -/

theorem dScanA_hw (k : ℕ) : cδ (CS.scanA k) hw = (CS.scanA (k + 1), hw, Dir.right) := by
  simp [cδ]

theorem dScanA_ho (k : ℕ) : cδ (CS.scanA k) ho = (CS.checkB k, ho, Dir.right) := by
  show (if ho = hw then (CS.scanA (k + 1), ho, Dir.right)
      else (CS.checkB k, ho, Dir.right)) = (CS.checkB k, ho, Dir.right)
  rw [if_neg (show ¬ (ho = hw) from by decide)]

theorem dCheckB_hw_pos (k : ℕ) (hk : k ≠ 0) :
    cδ (CS.checkB k) hw = (CS.checkB (k - 1), hw, Dir.right) := by
  show (if hw = hw then
      (if k = 0 then (CS.le, hw, Dir.stay) else (CS.checkB (k - 1), hw, Dir.right))
      else _) = (CS.checkB (k - 1), hw, Dir.right)
  rw [if_pos rfl, if_neg hk]

theorem dCheckB_hw_zero : cδ (CS.checkB 0) hw = (CS.le, hw, Dir.stay) := by
  show (if hw = hw then
      (if (0 : ℕ) = 0 then (CS.le, hw, Dir.stay) else (CS.checkB (0 - 1), hw, Dir.right))
      else _) = (CS.le, hw, Dir.stay)
  rw [if_pos rfl, if_pos rfl]

theorem dCheckB_ho_zero : cδ (CS.checkB 0) ho = (CS.le, ho, Dir.stay) := by
  show (if ho = hw then _
      else if ho = ho then
        (if (0 : ℕ) = 0 then (CS.le, ho, Dir.stay) else (CS.gt, ho, Dir.stay))
      else _) = (CS.le, ho, Dir.stay)
  rw [if_neg (show ¬ (ho = hw) from by decide), if_pos rfl, if_pos rfl]

theorem dCheckB_ho_pos (k : ℕ) (hk : k ≠ 0) :
    cδ (CS.checkB k) ho = (CS.gt, ho, Dir.stay) := by
  show (if ho = hw then _
      else if ho = ho then
        (if k = 0 then (CS.le, ho, Dir.stay) else (CS.gt, ho, Dir.stay))
      else _) = (CS.gt, ho, Dir.stay)
  rw [if_neg (show ¬ (ho = hw) from by decide), if_pos rfl, if_neg hk]

/-! ## 3. 两段走法 -/

/-- **数 `a` 块**：`k` 起数、块里还有 `m+1` 个 `hw`（头格 + `m` 格）⇒ `m+2` 步后
落在 `ho` 之后的那个符号上，状态 `checkB (k+m+1)`。 -/
theorem scanAstep (k m : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    cmpLe.run (m + 2)
        ⟨CS.scanA k, L, hw, List.replicate m hw ++ (ho :: (x :: rest))⟩
      = ⟨CS.checkB (k + m + 1), ho :: (List.replicate (m + 1) hw ++ L), x, rest⟩ := by
  induction m generalizing k L with
  | zero =>
    show cmpLe.run 2 ⟨CS.scanA k, L, hw, ho :: (x :: rest)⟩
      = ⟨CS.checkB (k + 0 + 1), ho :: (List.replicate 1 hw ++ L), x, rest⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      runOneR cmpLe (CS.scanA k) (CS.scanA (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dScanA_hw k) L ho (x :: rest),
      runOneR cmpLe (CS.scanA (k + 1)) (CS.checkB (k + 1)) ho ho (by intro h; cases h)
        (by intro h; cases h) (dScanA_ho (k + 1)) (hw :: L) x rest]
    rfl
  | succ i ih =>
    have hstep : cmpLe.run 1
        ⟨CS.scanA k, L, hw, List.replicate (i + 1) hw ++ (ho :: (x :: rest))⟩
        = ⟨CS.scanA (k + 1), hw :: L, hw,
            List.replicate i hw ++ (ho :: (x :: rest))⟩ := by
      rw [List.replicate_succ]
      exact runOneR cmpLe (CS.scanA k) (CS.scanA (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dScanA_hw k) L hw
        (List.replicate i hw ++ (ho :: (x :: rest)))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, hstep,
      ih (k + 1) (hw :: L), repc,
      show k + 1 + i + 1 = k + (i + 1) + 1 from by omega]

/-- **减 `b` 块**：`k` 起减、块里还有 `m+1` 个 `hw` ⇒ `m+1` 步后落在 `x` 上，
状态 `checkB (k−(m+1))`（要求 `(m+1) ≤ k`，中途不会出现 `k = 0` 的早退）。 -/
theorem checkBstep (k m : ℕ) (hkm : m + 1 ≤ k) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    cmpLe.run (m + 1)
        ⟨CS.checkB k, L, hw, List.replicate m hw ++ (x :: rest)⟩
      = ⟨CS.checkB (k - (m + 1)), List.replicate (m + 1) hw ++ L, x, rest⟩ := by
  induction m generalizing k L with
  | zero =>
    have hk : k ≠ 0 := by omega
    show cmpLe.run 1 ⟨CS.checkB k, L, hw, x :: rest⟩
      = ⟨CS.checkB (k - (0 + 1)), List.replicate 1 hw ++ L, x, rest⟩
    exact runOneR cmpLe (CS.checkB k) (CS.checkB (k - 1)) hw hw (by intro h; cases h)
      (by intro h; cases h) (dCheckB_hw_pos k hk) L x rest
  | succ i ih =>
    have hk : k ≠ 0 := by omega
    have hstep : cmpLe.run 1
        ⟨CS.checkB k, L, hw, List.replicate (i + 1) hw ++ (x :: rest)⟩
        = ⟨CS.checkB (k - 1), hw :: L, hw, List.replicate i hw ++ (x :: rest)⟩ := by
      rw [List.replicate_succ]
      exact runOneR cmpLe (CS.checkB k) (CS.checkB (k - 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dCheckB_hw_pos k hk) L hw (List.replicate i hw ++ (x :: rest))
    have hih := ih (k - 1) (by omega) (hw :: L)
    rw [show i + 1 + 1 = 1 + (i + 1) from by omega, TM.run_add, hstep, hih, repc,
      show k - 1 - (i + 1) = k - (i + 1 + 1) from by omega,
      show 1 + (i + 1) = i + 1 + 1 from by omega]

/-! ## 4. 主定理 -/

/-- 入口形（`a ≥ 1`）：头在 `a` 块首符号，`a` 块 `ho` 收尾，`b` 块 `ho` 收尾。 -/
def cmpIn (a b : ℕ) (L t : List ΓH) : Cfg CS ΓH :=
  ⟨CS.scanA 0, L, hw,
    List.replicate (a - 1) hw ++ (ho :: (List.replicate b hw ++ (ho :: t)))⟩

/-- **`a = b` ⇒ `le`**：`2a+2` 步，出口停在 `b` 的收尾 `ho` 上，两块原样。 -/
theorem cmpLe_le_same (a : ℕ) (ha : 1 ≤ a) (L t : List ΓH) :
    cmpLe.run (2 * a + 2) (cmpIn a a L t)
      = ⟨CS.le, List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩ := by
  have htail : List.replicate a hw = hw :: List.replicate (a - 1) hw := by
    conv_lhs => rw [show a = (a - 1) + 1 from by omega]
    rw [List.replicate_succ]
  have h1 : cmpLe.run (a + 1)
      ⟨CS.scanA 0, L, hw,
        List.replicate (a - 1) hw
          ++ (ho :: (hw :: (List.replicate (a - 1) hw ++ (ho :: t))))⟩
      = ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), hw,
          List.replicate (a - 1) hw ++ (ho :: t)⟩ := by
    have h := scanAstep 0 (a - 1) L hw (List.replicate (a - 1) hw ++ (ho :: t))
    rw [show a - 1 + 2 = a + 1 from by omega,
      show 0 + (a - 1) + 1 = a from by omega, show a - 1 + 1 = a from by omega] at h
    exact h
  have h2 : cmpLe.run (a - 1 + 1)
      ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), hw,
        List.replicate (a - 1) hw ++ (ho :: t)⟩
      = ⟨CS.checkB (a - (a - 1 + 1)),
          List.replicate (a - 1 + 1) hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩ :=
    checkBstep a (a - 1) (by omega) (ho :: (List.replicate a hw ++ L)) ho t
  have h3 : cmpLe.run 1
      ⟨CS.checkB 0, List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩
      = ⟨CS.le, List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩ := by
    exact runOneS cmpLe (CS.checkB 0) CS.le ho ho (by intro h; cases h) (by intro h; cases h)
      dCheckB_ho_zero (List.replicate a hw ++ (ho :: (List.replicate a hw ++ L))) t
  rw [show 2 * a + 2 = (a + 1) + ((a - 1 + 1) + 1) from by omega, TM.run_add,
    TM.run_add, show cmpIn a a L t
      = ⟨CS.scanA 0, L, hw,
          List.replicate (a - 1) hw
            ++ (ho :: (hw :: (List.replicate (a - 1) hw ++ (ho :: t))))⟩ from by
      rw [cmpIn, htail]
      rfl,
    h1, h2,
    show a - (a - 1 + 1) = 0 from by omega,
    show a - 1 + 1 = a from by omega, h3]

/-- **`a < b`（`b = a+c`、`c ≥ 1`）⇒ `le`**：`2a+2` 步，停在 `b` 块第 `a+1` 个
符号（必是 `hw`）上。 -/
theorem cmpLe_le_more (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (L t : List ΓH) :
    cmpLe.run (2 * a + 2) (cmpIn a (a + c) L t)
      = ⟨CS.le, List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)), hw,
          List.replicate (c - 1) hw ++ (ho :: t)⟩ := by
  have htail : List.replicate (a + c) hw = hw :: List.replicate (a + c - 1) hw := by
    conv_lhs => rw [show a + c = (a + c - 1) + 1 from by omega]
    rw [List.replicate_succ]
  have hb : List.replicate (a + c - 1) hw ++ (ho :: t)
      = List.replicate (a - 1) hw ++ (hw :: (List.replicate (c - 1) hw ++ (ho :: t))) := by
    have hc1 : List.replicate c hw = hw :: List.replicate (c - 1) hw := by
      conv_lhs => rw [show c = (c - 1) + 1 from by omega]
      rw [List.replicate_succ]
    rw [← List.cons_append, ← hc1, ← List.append_assoc, ← List.replicate_add,
      show a - 1 + c = a + c - 1 from by omega]
  have h1 : cmpLe.run (a + 1)
      ⟨CS.scanA 0, L, hw,
        List.replicate (a - 1) hw
          ++ (ho :: (hw :: (List.replicate (a + c - 1) hw ++ (ho :: t))))⟩
      = ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), hw,
          List.replicate (a + c - 1) hw ++ (ho :: t)⟩ := by
    have h := scanAstep 0 (a - 1) L hw (List.replicate (a + c - 1) hw ++ (ho :: t))
    rw [show a - 1 + 2 = a + 1 from by omega,
      show 0 + (a - 1) + 1 = a from by omega, show a - 1 + 1 = a from by omega] at h
    exact h
  have h2 : cmpLe.run (a - 1 + 1)
      ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), hw,
        List.replicate (a + c - 1) hw ++ (ho :: t)⟩
      = ⟨CS.checkB (a - (a - 1 + 1)),
          List.replicate (a - 1 + 1) hw ++ (ho :: (List.replicate a hw ++ L)), hw,
          List.replicate (c - 1) hw ++ (ho :: t)⟩ := by
    rw [hb]
    exact checkBstep a (a - 1) (by omega) (ho :: (List.replicate a hw ++ L)) hw
      (List.replicate (c - 1) hw ++ (ho :: t))
  have h3 : cmpLe.run 1
      ⟨CS.checkB 0, List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)), hw,
        List.replicate (c - 1) hw ++ (ho :: t)⟩
      = ⟨CS.le, List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)), hw,
          List.replicate (c - 1) hw ++ (ho :: t)⟩ := by
    exact runOneS cmpLe (CS.checkB 0) CS.le hw hw (by intro h; cases h) (by intro h; cases h)
      dCheckB_hw_zero (List.replicate a hw ++ (ho :: (List.replicate a hw ++ L)))
      (List.replicate (c - 1) hw ++ (ho :: t))
  rw [show 2 * a + 2 = (a + 1) + ((a - 1 + 1) + 1) from by omega, TM.run_add,
    TM.run_add, show cmpIn a (a + c) L t
      = ⟨CS.scanA 0, L, hw,
          List.replicate (a - 1) hw
            ++ (ho :: (hw :: (List.replicate (a + c - 1) hw ++ (ho :: t))))⟩ from by
      rw [cmpIn, htail]
      rfl,
    h1, h2,
    show a - (a - 1 + 1) = 0 from by omega,
    show a - 1 + 1 = a from by omega, h3]

/-- **`b < a` ⇒ `gt`**：`a+b+2` 步，停在 `b` 的收尾 `ho` 上，两块原样。 -/
theorem cmpLe_gt (a b : ℕ) (ha : 1 ≤ a) (hb : b < a) (L t : List ΓH) :
    cmpLe.run (a + b + 2) (cmpIn a b L t)
      = ⟨CS.gt, List.replicate b hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩ := by
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    have h1 : cmpLe.run (a + 1)
        ⟨CS.scanA 0, L, hw,
          List.replicate (a - 1) hw ++ (ho :: (ho :: t))⟩
        = ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), ho, t⟩ := by
      have h := scanAstep 0 (a - 1) L ho t
      rw [show a - 1 + 2 = a + 1 from by omega,
        show 0 + (a - 1) + 1 = a from by omega, show a - 1 + 1 = a from by omega] at h
      exact h
    have h2 : cmpLe.run 1
        ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), ho, t⟩
        = ⟨CS.gt, ho :: (List.replicate a hw ++ L), ho, t⟩ := by
      exact runOneS cmpLe (CS.checkB a) CS.gt ho ho (by intro h; cases h)
        (by intro h; cases h) (dCheckB_ho_pos a (by omega))
        (ho :: (List.replicate a hw ++ L)) t
    rw [show a + 0 + 2 = (a + 1) + 1 from by omega, TM.run_add, show cmpIn a 0 L t
      = ⟨CS.scanA 0, L, hw, List.replicate (a - 1) hw ++ (ho :: (ho :: t))⟩ from rfl,
      h1, h2]
    simp
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have htail : List.replicate (c + 1) hw = hw :: List.replicate c hw := by
      rw [List.replicate_succ]
    have h1 : cmpLe.run (a + 1)
        ⟨CS.scanA 0, L, hw,
          List.replicate (a - 1) hw
            ++ (ho :: (hw :: (List.replicate c hw ++ (ho :: t))))⟩
        = ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), hw,
            List.replicate c hw ++ (ho :: t)⟩ := by
      have h := scanAstep 0 (a - 1) L hw (List.replicate c hw ++ (ho :: t))
      rw [show a - 1 + 2 = a + 1 from by omega,
        show 0 + (a - 1) + 1 = a from by omega, show a - 1 + 1 = a from by omega] at h
      exact h
    have h2 : cmpLe.run (c + 1)
        ⟨CS.checkB a, ho :: (List.replicate a hw ++ L), hw,
          List.replicate c hw ++ (ho :: t)⟩
        = ⟨CS.checkB (a - (c + 1)),
            List.replicate (c + 1) hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩ :=
      checkBstep a c (by omega) (ho :: (List.replicate a hw ++ L)) ho t
    have h3 : cmpLe.run 1
        ⟨CS.checkB (a - (c + 1)),
            List.replicate (c + 1) hw ++ (ho :: (List.replicate a hw ++ L)), ho, t⟩
        = ⟨CS.gt, List.replicate (c + 1) hw ++ (ho :: (List.replicate a hw ++ L)),
            ho, t⟩ := by
      exact runOneS cmpLe (CS.checkB (a - (c + 1))) CS.gt ho ho (by intro h; cases h)
        (by intro h; cases h) (dCheckB_ho_pos (a - (c + 1)) (by omega))
        (List.replicate (c + 1) hw ++ (ho :: (List.replicate a hw ++ L))) t
    rw [show a + (c + 1) + 2 = (a + 1) + ((c + 1) + 1) from by omega, TM.run_add,
      TM.run_add, show cmpIn a (c + 1) L t
        = ⟨CS.scanA 0, L, hw,
            List.replicate (a - 1) hw
              ++ (ho :: (hw :: (List.replicate c hw ++ (ho :: t))))⟩ from by
        rw [cmpIn, htail]
        rfl, h1, h2, h3]

/-! ## 5. 空间（`cellCount` 不变：机器只动读头） -/

/-- **空间**：`le`（`a = b`）出口带长 = 入口带长。 -/
theorem cmpLe_space_le_same (a : ℕ) (ha : 1 ≤ a) (L t : List ΓH) :
    PvsNP.ChkStateH.cellCount (cmpLe.run (2 * a + 2) (cmpIn a a L t))
      = PvsNP.ChkStateH.cellCount (cmpIn a a L t) := by
  rw [cmpLe_le_same a ha L t]
  show (List.replicate a hw ++ (ho :: (List.replicate a hw ++ L))).length + 1
        + t.length = L.length + 1
        + (List.replicate (a - 1) hw
            ++ (ho :: (List.replicate a hw ++ (ho :: t)))).length
  simp [List.length_append, List.length_replicate]
  omega

/-- **空间**：`gt` 出口带长 = 入口带长。 -/
theorem cmpLe_space_gt (a b : ℕ) (ha : 1 ≤ a) (hb : b < a) (L t : List ΓH) :
    PvsNP.ChkStateH.cellCount (cmpLe.run (a + b + 2) (cmpIn a b L t))
      = PvsNP.ChkStateH.cellCount (cmpIn a b L t) := by
  rw [cmpLe_gt a b ha hb L t]
  show (List.replicate b hw ++ (ho :: (List.replicate a hw ++ L))).length + 1
        + t.length = L.length + 1
        + (List.replicate (a - 1) hw
            ++ (ho :: (List.replicate b hw ++ (ho :: t)))).length
  simp [List.length_append, List.length_replicate]
  omega

/-! ## 6. `decide` 自检（真跑具体机器） -/

/-- `a = 2 ≤ b = 3`：`2·2+2 = 6` 步到 `le`，停在 `b` 块第 3 个符号上。 -/
theorem cmpLe_ex_le :
    cmpLe.run 6 ⟨CS.scanA 0, [], hw, [hw, ho, hw, hw, hw, ho]⟩
      = ⟨CS.le, [hw, hw, ho, hw, hw], hw, [ho]⟩ := by
  decide

/-- `a = 4 > b = 1`：`4+1+2 = 7` 步到 `gt`，停在 `b` 的 `ho` 上。 -/
theorem cmpLe_ex_gt :
    cmpLe.run 7 ⟨CS.scanA 0, [], hw, [hw, hw, hw, ho, hw, ho]⟩
      = ⟨CS.gt, [hw, ho, hw, hw, hw, hw], ho, []⟩ := by
  decide

/-! ## 7. `wsymFrom`：右行写 `W−1` 位、模式由 `g'` 块驱动 -/

/-!
`applyTM` 的第二相位是「覆写格体 `W−1` 位」，写模式是
`wrwsym (wsym W g') (W−1) = hz^(W−g'−2) ++ ho^(g'+1)`（`written_wsym`）。
这里把它做成值驱动的：`W`、`g'` 都从带上的一元块读进状态计数器。

关键：**不需要算术减法的比较**。写的时候拿两个计数器：`k` = 还要写的位数（从 `W` 数出后
减 1），`j` = 还要写的 `ho` 数（`g'` 数出后加 1）；规则是
「`k = j` 就写 `ho` 并两边同减，否则写 `hz` 只减 `k`」——
于是前 `W−g'−2` 位写 `hz`、后 `g'+1` 位写 `ho`，逐字对齐 `wsym`。

入口（`W ≥ 2`、`1 ≤ g'`、`g'+3 ≤ W`）：
```
⟨scanW 0, L, hw, hw^(W−1) ++ [ho] ++ hw^g' ++ [ho] ++ (x :: (C1 ++ (y :: rest)))⟩
```
其中`x :: C1` 是被写的格体（长 `W−1`），`y :: rest` 是其余带。
-/

/-- 相位：`scanW k` 数 `W` 块；`scanG W j` 数 `g'` 块；`wr k j` 写（`k` 位数、`j` 个 `ho` 左）；
`done` 停机。 -/
inductive WS
  | scanW (k : ℕ)
  | scanG (W j : ℕ)
  | wr (k j : ℕ)
  | done
  deriving DecidableEq, Repr

/-- 转移表：`W`、`g'` 全程只在状态计数器里（从带上读）。 -/
def wδ : WS → ΓH → WS × ΓH × Dir
  | .scanW k, g =>
      if g = hw then (.scanW (k + 1), g, Dir.right) else (.scanG k 0, g, Dir.right)
  | .scanG W j, g =>
      if g = hw then (.scanG W (j + 1), g, Dir.right) else (.wr (W - 1) (j + 1), g, Dir.right)
  | .wr k j, g =>
      if k = 0 then (.done, g, Dir.stay)
      else if k = j then (.wr (k - 1) (j - 1), ho, Dir.right)
      else (.wr (k - 1) j, hz, Dir.right)
  | .done, g => (.done, g, Dir.stay)

/-- 写格体机（值驱动）。 -/
def wsymFrom : TM WS ΓH where
  start := .scanW 0
  accept := .done
  reject := .done
  blank := hz
  inp := inpB
  δ := wδ

theorem wsymFrom_blank : wsymFrom.blank = hz := rfl

/-! ### 7.1 转移表的值 -/

theorem dWsW_hw (k : ℕ) : wδ (WS.scanW k) hw = (WS.scanW (k + 1), hw, Dir.right) := by
  simp [wδ]

theorem dWsW_ho (k : ℕ) : wδ (WS.scanW k) ho = (WS.scanG k 0, ho, Dir.right) := by
  show (if ho = hw then (WS.scanW (k + 1), ho, Dir.right)
      else (WS.scanG k 0, ho, Dir.right)) = (WS.scanG k 0, ho, Dir.right)
  rw [if_neg (show ¬ (ho = hw) from by decide)]

theorem dWsG_hw (W j : ℕ) :
    wδ (WS.scanG W j) hw = (WS.scanG W (j + 1), hw, Dir.right) := by
  simp [wδ]

theorem dWsG_ho (W j : ℕ) :
    wδ (WS.scanG W j) ho = (WS.wr (W - 1) (j + 1), ho, Dir.right) := by
  show (if ho = hw then (WS.scanG W (j + 1), ho, Dir.right)
      else (WS.wr (W - 1) (j + 1), ho, Dir.right)) = (WS.wr (W - 1) (j + 1), ho, Dir.right)
  rw [if_neg (show ¬ (ho = hw) from by decide)]

theorem dWr_ho (k j : ℕ) (hk : k ≠ 0) (hkj : k = j) :
    wδ (WS.wr k j) ho = (WS.wr (k - 1) (j - 1), ho, Dir.right) := by
  show (if k = 0 then (WS.done, ho, Dir.stay)
      else if k = j then (WS.wr (k - 1) (j - 1), ho, Dir.right)
      else (WS.wr (k - 1) j, hz, Dir.right)) = (WS.wr (k - 1) (j - 1), ho, Dir.right)
  rw [if_neg hk, if_pos hkj]

theorem dWr_hz (k j : ℕ) (hk : k ≠ 0) (hkj : ¬ k = j) :
    wδ (WS.wr k j) hz = (WS.wr (k - 1) j, hz, Dir.right) := by
  show (if k = 0 then (WS.done, hz, Dir.stay)
      else if k = j then (WS.wr (k - 1) (j - 1), ho, Dir.right)
      else (WS.wr (k - 1) j, hz, Dir.right)) = (WS.wr (k - 1) j, hz, Dir.right)
  rw [if_neg hk, if_neg hkj]

theorem dWr_any (k j : ℕ) (hk : k ≠ 0) (hkj : k = j) (g : ΓH) :
    wδ (WS.wr k j) g = (WS.wr (k - 1) (j - 1), ho, Dir.right) := by
  show (if k = 0 then (WS.done, g, Dir.stay)
      else if k = j then (WS.wr (k - 1) (j - 1), ho, Dir.right)
      else (WS.wr (k - 1) j, hz, Dir.right)) = (WS.wr (k - 1) (j - 1), ho, Dir.right)
  rw [if_neg hk, if_pos hkj]

theorem dWr_any2 (k j : ℕ) (hk : k ≠ 0) (hkj : ¬ k = j) (g : ΓH) :
    wδ (WS.wr k j) g = (WS.wr (k - 1) j, hz, Dir.right) := by
  show (if k = 0 then (WS.done, g, Dir.stay)
      else if k = j then (WS.wr (k - 1) (j - 1), ho, Dir.right)
      else (WS.wr (k - 1) j, hz, Dir.right)) = (WS.wr (k - 1) j, hz, Dir.right)
  rw [if_neg hk, if_neg hkj]

theorem dWrZero (j : ℕ) (g : ΓH) : wδ (WS.wr 0 j) g = (WS.done, g, Dir.stay) := by
  show (if (0:ℕ) = 0 then (WS.done, g, Dir.stay) else _) = (WS.done, g, Dir.stay)
  rw [if_pos rfl]

/-! ### 7.2 数 `W`、数 `g'` -/

theorem scanWstep (k m : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    wsymFrom.run (m + 2)
        ⟨WS.scanW k, L, hw, List.replicate m hw ++ (ho :: (x :: rest))⟩
      = ⟨WS.scanG (k + m + 1) 0, ho :: (List.replicate (m + 1) hw ++ L), x, rest⟩ := by
  induction m generalizing k L with
  | zero =>
    show wsymFrom.run 2 ⟨WS.scanW k, L, hw, ho :: (x :: rest)⟩
      = ⟨WS.scanG (k + 0 + 1) 0, ho :: (List.replicate (0 + 1) hw ++ L), x, rest⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      runOneR wsymFrom (WS.scanW k) (WS.scanW (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dWsW_hw k) L ho (x :: rest),
      runOneR wsymFrom (WS.scanW (k + 1)) (WS.scanG (k + 1) 0) ho ho (by intro h; cases h)
        (by intro h; cases h) (dWsW_ho (k + 1)) (hw :: L) x rest]
    rfl
  | succ i ih =>
    have hstep : wsymFrom.run 1
        ⟨WS.scanW k, L, hw, List.replicate (i + 1) hw ++ (ho :: (x :: rest))⟩
        = ⟨WS.scanW (k + 1), hw :: L, hw, List.replicate i hw ++ (ho :: (x :: rest))⟩ := by
      rw [List.replicate_succ]
      exact runOneR wsymFrom (WS.scanW k) (WS.scanW (k + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dWsW_hw k) L hw (List.replicate i hw ++ (ho :: (x :: rest)))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, hstep,
      ih (k + 1) (hw :: L), repc,
      show k + 1 + i + 1 = k + (i + 1) + 1 from by omega]

theorem scanGstep (W0 j m : ℕ) (L : List ΓH) (x : ΓH) (rest : List ΓH) :
    wsymFrom.run (m + 2)
        ⟨WS.scanG W0 j, L, hw, List.replicate m hw ++ (ho :: (x :: rest))⟩
      = ⟨WS.wr (W0 - 1) (j + m + 2), ho :: (List.replicate (m + 1) hw ++ L), x, rest⟩ := by
  induction m generalizing j L with
  | zero =>
    show wsymFrom.run 2 ⟨WS.scanG W0 j, L, hw, ho :: (x :: rest)⟩
      = ⟨WS.wr (W0 - 1) (j + 0 + 2), ho :: (List.replicate (0 + 1) hw ++ L), x, rest⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add,
      runOneR wsymFrom (WS.scanG W0 j) (WS.scanG W0 (j + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dWsG_hw W0 j) L ho (x :: rest),
      runOneR wsymFrom (WS.scanG W0 (j + 1)) (WS.wr (W0 - 1) (j + 1 + 1)) ho ho
        (by intro h; cases h) (by intro h; cases h) (dWsG_ho W0 (j + 1)) (hw :: L) x rest]
    rfl
  | succ i ih =>
    have hstep : wsymFrom.run 1
        ⟨WS.scanG W0 j, L, hw, List.replicate (i + 1) hw ++ (ho :: (x :: rest))⟩
        = ⟨WS.scanG W0 (j + 1), hw :: L, hw,
            List.replicate i hw ++ (ho :: (x :: rest))⟩ := by
      rw [List.replicate_succ]
      exact runOneR wsymFrom (WS.scanG W0 j) (WS.scanG W0 (j + 1)) hw hw (by intro h; cases h)
        (by intro h; cases h) (dWsG_hw W0 j) L hw
        (List.replicate i hw ++ (ho :: (x :: rest)))
    rw [show i + 1 + 2 = 1 + (i + 2) from by omega, TM.run_add, hstep,
      ih (j + 1) (hw :: L), repc,
      show j + 1 + i + 2 = j + (i + 1) + 2 from by omega]

/-! ### 7.3 写段（按 `k = j` 分相） -/

theorem hopk (k : ℕ) (L : List ΓH) :
    List.replicate k ho ++ (ho :: L) = List.replicate (k + 1) ho ++ L := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, ih]
    rfl

theorem hzpk (k : ℕ) (L : List ΓH) :
    List.replicate k hz ++ (hz :: L) = List.replicate (k + 1) hz ++ L := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, ih]
    rfl

/-- **写段**：从 `⟨wr (|C1|+1) j, L, w, C1 ++ (y :: rest)⟩` 出发，`|C1|+1` 步写完
这 `|C1|+1` 个位置，左带逆序累积 `ho^j ++ hz^(|C1|+1−j)`，落在 `y` 上。
（`δ` 不看被写格的内容 ⇒ 目标带可任意。） -/
theorem wrStep_go (j : ℕ) (L : List ΓH) (w : ΓH) (C1 : List ΓH) (y : ΓH) (rest : List ΓH)
    (hj : j ≤ C1.length + 1) :
    wsymFrom.run (C1.length + 1) ⟨WS.wr (C1.length + 1) j, L, w, C1 ++ (y :: rest)⟩
      = ⟨WS.wr 0 (j - (C1.length + 1)),
          List.replicate j ho ++ List.replicate (C1.length + 1 - j) hz ++ L, y, rest⟩ := by
  induction C1 generalizing j L w with
  | nil =>
    have hj1 : j ≤ 1 := by simpa using hj
    interval_cases j
    · show wsymFrom.run 1 ⟨WS.wr 1 0, L, w, y :: rest⟩
        = ⟨WS.wr 0 (0 - 1), List.replicate 0 ho ++ List.replicate (0 + 1 - 0) hz ++ L, y, rest⟩
      rw [runOneR wsymFrom (WS.wr 1 0) (WS.wr 0 0) w hz (by intro h; cases h)
        (by intro h; cases h) (dWr_any2 1 0 (by omega) (by omega) w) L y rest]
      simp
    · show wsymFrom.run 1 ⟨WS.wr 1 1, L, w, y :: rest⟩
        = ⟨WS.wr 0 (1 - 1), List.replicate 1 ho ++ List.replicate (0 + 1 - 1) hz ++ L, y, rest⟩
      rw [runOneR wsymFrom (WS.wr 1 1) (WS.wr 0 0) w ho (by intro h; cases h)
        (by intro h; cases h) (dWr_any 1 1 (by omega) rfl w) L y rest]
      simp
  | cons c C1' ih =>
    simp only [List.length_cons, List.cons_append] at hj ⊢
    by_cases hkj : C1'.length + 1 + 1 = j
    · have hδ := dWr_any (1 + (C1'.length + 1)) j (by omega) (by omega) w
      rw [show 1 + (C1'.length + 1) - 1 = C1'.length + 1 from by omega] at hδ
      have hstep : wsymFrom.run 1
          ⟨WS.wr (1 + (C1'.length + 1)) j, L, w, c :: (C1' ++ (y :: rest))⟩
          = ⟨WS.wr (C1'.length + 1) (j - 1), ho :: L, c, C1' ++ (y :: rest)⟩ :=
        runOneR wsymFrom (WS.wr (1 + (C1'.length + 1)) j) (WS.wr (C1'.length + 1) (j - 1))
          w ho (by intro h; cases h) (by intro h; cases h) hδ L c (C1' ++ (y :: rest))
      have hih := ih (j - 1) (ho :: L) c (by omega)
      rw [show C1'.length + 1 + 1 = 1 + (C1'.length + 1) from by omega, TM.run_add,
        hstep, hih, Cfg.mk.injEq]
      refine ⟨by rw [WS.wr.injEq]; omega, ?_, rfl, rfl⟩
      rw [show 1 + (C1'.length + 1) - j = 0 from by omega, List.replicate_zero,
        show C1'.length + 1 - (j - 1) = 0 from by omega, List.replicate_zero,
        List.append_nil, hopk (j - 1) L, show (j - 1) + 1 = j from by omega]
      simp
    · have hδ := dWr_any2 (1 + (C1'.length + 1)) j (by omega) (by omega) w
      rw [show 1 + (C1'.length + 1) - 1 = C1'.length + 1 from by omega] at hδ
      have hstep : wsymFrom.run 1
          ⟨WS.wr (1 + (C1'.length + 1)) j, L, w, c :: (C1' ++ (y :: rest))⟩
          = ⟨WS.wr (C1'.length + 1) j, hz :: L, c, C1' ++ (y :: rest)⟩ :=
        runOneR wsymFrom (WS.wr (1 + (C1'.length + 1)) j) (WS.wr (C1'.length + 1) j)
          w hz (by intro h; cases h) (by intro h; cases h) hδ L c (C1' ++ (y :: rest))
      have hih := ih j (hz :: L) c (by omega)
      rw [show C1'.length + 1 + 1 = 1 + (C1'.length + 1) from by omega, TM.run_add,
        hstep, hih, Cfg.mk.injEq]
      refine ⟨by rw [WS.wr.injEq]; omega, ?_, rfl, rfl⟩
      rw [show 1 + (C1'.length + 1) - j = C1'.length + 1 - j + 1 from by omega,
        List.append_assoc, hzpk (C1'.length + 1 - j) L]
      simp

/-! ### 7.4 主定理 -/

/-- 入口形：`W` 块、`g'` 块、被写格体 `x :: C1`（长 `W−1`）、后续带。 -/
def wsIn (W g' : ℕ) (L : List ΓH) (x : ΓH) (C1 : List ΓH) (y : ΓH) (rest : List ΓH) :
    Cfg WS ΓH :=
  ⟨WS.scanW 0, L, hw,
    List.replicate (W - 1) hw
      ++ (ho :: (List.replicate g' hw ++ (ho :: (x :: (C1 ++ (y :: rest))))))⟩

/-- **`wsymFrom_run`**（`1 ≤ g'`）：`2W+g'+2` 步写满 `W−1` 位；
左带逆序累积 `ho^(g'+1) ++ hz^(W−g'−2)`，恰好是 `(written (wsym W g') (W−1)).reverse`。 -/
theorem wsymFrom_run (W g' : ℕ) (hW : 2 ≤ W) (hg : g' + 3 ≤ W) (hg1 : 1 ≤ g')
    (L : List ΓH) (x : ΓH) (C1 : List ΓH) (hC1 : C1.length = W - 2) (y : ΓH)
    (rest : List ΓH) :
    wsymFrom.run (2 * W + g' + 2) (wsIn W g' L x C1 y rest)
      = ⟨WS.done,
          List.replicate (g' + 1) ho
            ++ (List.replicate (W - 1 - (g' + 1)) hz
                ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))))),
          y, rest⟩ := by
  have htail : List.replicate g' hw = hw :: List.replicate (g' - 1) hw := by
    conv_lhs => rw [show g' = (g' - 1) + 1 from by omega]
    rw [List.replicate_succ]
  -- (1) 数 W：W−1 个 hw 在右，共 W 个
  have h1 : wsymFrom.run (W + 1)
      ⟨WS.scanW 0, L, hw,
        List.replicate (W - 1) hw
          ++ (ho :: (hw :: (List.replicate (g' - 1) hw
              ++ (ho :: (x :: (C1 ++ (y :: rest)))))))⟩
      = ⟨WS.scanG W 0, ho :: (List.replicate W hw ++ L), hw,
          List.replicate (g' - 1) hw ++ (ho :: (x :: (C1 ++ (y :: rest))))⟩ := by
    have h := scanWstep 0 (W - 1) L hw
      (List.replicate (g' - 1) hw ++ (ho :: (x :: (C1 ++ (y :: rest)))))
    rw [show W - 1 + 2 = W + 1 from by omega, show W - 1 + 1 = W from by omega,
      show 0 + (W - 1) + 1 = W from by omega] at h
    exact h
  -- (2) 数 g'
  have h2 : wsymFrom.run (g' + 1)
      ⟨WS.scanG W 0, ho :: (List.replicate W hw ++ L), hw,
        List.replicate (g' - 1) hw ++ (ho :: (x :: (C1 ++ (y :: rest))))⟩
      = ⟨WS.wr (W - 1) (g' + 1), ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L))),
          x, C1 ++ (y :: rest)⟩ := by
    have h := scanGstep W 0 (g' - 1)
      (ho :: (List.replicate W hw ++ L)) x (C1 ++ (y :: rest))
    rw [show g' - 1 + 2 = g' + 1 from by omega,
      show g' - 1 + 1 = g' from by omega, show 0 + (g' - 1) + 2 = g' + 1 from by omega] at h
    exact h
  -- (3) 写 W−1 位
  have h3 := wrStep_go (g' + 1)
    (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))) x C1 y rest
    (by omega)
  -- (4) 收尾一步
  have h4 : wsymFrom.run 1
      ⟨WS.wr 0 (g' + 1 - (C1.length + 1)),
        List.replicate (g' + 1) ho ++ List.replicate (C1.length + 1 - (g' + 1)) hz
          ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))),
        y, rest⟩
      = ⟨WS.done,
          List.replicate (g' + 1) ho ++ List.replicate (C1.length + 1 - (g' + 1)) hz
            ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))),
          y, rest⟩ :=
    runOneS wsymFrom (WS.wr 0 (g' + 1 - (C1.length + 1))) WS.done y y (by intro h; cases h) (by intro h; cases h)
      (dWrZero (g' + 1 - (C1.length + 1)) y) _ rest
  rw [show 2 * W + g' + 2 = (W + 1) + ((g' + 1) + ((C1.length + 1) + 1)) from by omega,
    TM.run_add, TM.run_add, TM.run_add, show wsIn W g' L x C1 y rest
      = ⟨WS.scanW 0, L, hw,
          List.replicate (W - 1) hw
            ++ (ho :: (hw :: (List.replicate (g' - 1) hw
                ++ (ho :: (x :: (C1 ++ (y :: rest)))))))⟩ from by
      rw [wsIn, htail]
      rfl,
    h1, h2, show W - 1 = C1.length + 1 from by omega, h3, h4, hC1,
    show W - 2 + 1 = W - 1 from by omega, List.append_assoc]

/-- **与 `ApplyTM.wsym` 逐字对齐**：出口左带的前缀正是 `(written (wsym W g') (W−1)).reverse`。 -/
theorem wsymFrom_run_written (W g' : ℕ) (hW : 2 ≤ W) (hg : g' + 3 ≤ W) (hg1 : 1 ≤ g')
    (L : List ΓH) (x : ΓH) (C1 : List ΓH) (hC1 : C1.length = W - 2) (y : ΓH)
    (rest : List ΓH) :
    wsymFrom.run (2 * W + g' + 2) (wsIn W g' L x C1 y rest)
      = ⟨WS.done,
          (PvsNP.ApplyTM.written (PvsNP.ApplyTM.wsym W g') (W - 1)).reverse
            ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))),
          y, rest⟩ := by
  rw [wsymFrom_run W g' hW hg hg1 L x C1 hC1 y rest,
    PvsNP.ApplyTM.written_wsym_rev W g' (by omega) hg,
    show W - (g' + 2) = W - 1 - (g' + 1) from by omega, List.append_assoc]

/-- **空间**：写前写后带长不变（改写不改长度）。 -/
theorem wsymFrom_space (W g' : ℕ) (hW : 2 ≤ W) (hg : g' + 3 ≤ W) (hg1 : 1 ≤ g')
    (L : List ΓH) (x : ΓH) (C1 : List ΓH) (hC1 : C1.length = W - 2) (y : ΓH)
    (rest : List ΓH) :
    PvsNP.ChkStateH.cellCount (wsymFrom.run (2 * W + g' + 2) (wsIn W g' L x C1 y rest))
      = PvsNP.ChkStateH.cellCount (wsIn W g' L x C1 y rest) := by
  rw [wsymFrom_run W g' hW hg hg1 L x C1 hC1 y rest]
  show (List.replicate (g' + 1) ho
      ++ (List.replicate (W - 1 - (g' + 1)) hz
          ++ (ho :: (List.replicate g' hw ++ (ho :: (List.replicate W hw ++ L)))))).length
      + 1 + rest.length
    = L.length + 1
      + (List.replicate (W - 1) hw
          ++ (ho :: (List.replicate g' hw ++ (ho :: (x :: (C1 ++ (y :: rest))))))).length
  simp [List.length_append, List.length_replicate, List.length_cons, hC1]
  omega

/-- `decide` 自检：`W = 4`、`g' = 1`、格体 3 位（`x :: C1`，`|C1| = 2`）。
写模式应为 `hz^(4−3) ++ ho^2 = [hz, ho, ho]`（逆序累积 `[ho, ho, hz]`）。 -/
theorem wsymFrom_ex :
    wsymFrom.run 11
        ⟨WS.scanW 0, [], hw, [hw, hw, hw, ho, hw, ho, ho, hz, ho, ho]⟩
      = ⟨WS.done, [ho, ho, hz, ho, hw, ho, hw, hw, hw, hw], ho, []⟩ := by
  decide

end UniformApply
end PvsNP

#print axioms PvsNP.UniformApply.cmpLe_le_same
#print axioms PvsNP.UniformApply.cmpLe_le_more
#print axioms PvsNP.UniformApply.cmpLe_gt
#print axioms PvsNP.UniformApply.cmpLe_space_le_same
#print axioms PvsNP.UniformApply.cmpLe_space_gt
#print axioms PvsNP.UniformApply.wsymFrom_run
#print axioms PvsNP.UniformApply.wsymFrom_run_written
#print axioms PvsNP.UniformApply.wsymFrom_space
#print axioms PvsNP.UniformApply.wrStep_go
#print axioms PvsNP.UniformApply.wsymFrom_ex
#print axioms PvsNP.UniformApply.cmpLe_ex_le
#print axioms PvsNP.UniformApply.cmpLe_ex_gt
