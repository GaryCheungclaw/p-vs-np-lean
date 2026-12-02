/-
# L7c · 用 `liftTM` 把 LSym 机器搬进 V3（批量转述）

`AlphabetEmbed.liftTM`（commit `28da878`）已证：任给 `M : TM Q (Option LSym)`，
`liftTM M : TM Q (Option V3Sym)` **同步数**运行，配置只差逐格 `liftSym = Option.map embLSym`，
状态、接受/拒绝、停机判据全部逐字不动。

本文件把这一定理套到具体机器上，只做「套用 + 转述」，不新增机器、不改已有文件。

## 边界（必读）

`liftTM` 是**字母表层**的重标记，不是布局转换：

* `embLSym (.markL) = V3Sym.sep`——LSym 的左端记号在 V3 里**恰好就是格定界符**；
* `embLSym (.data n) = .b (2n)`、`embLSym (.st n) = .b (2n+1)`，而 V3 的 `cell` 布局
  只认 `.b 0 / .b 1` 两种位格。

所以：`mapCfg liftSym` 之后，LSym 带上的 `b (2n)/b (2n+1)` **会被** V3 布局机器
（`encodeV3` / `cell` 的读者）误读——`data 0 ↦ b 0` 会伪装成「位 0」，
而 `markL ↦ sep` 会伪装成格边界。奇偶打包与 V3 位块语义**冲突**，不可混用。
本文件的定理只在「V3 版机器读自己 lift 过的带子」这一自洽闭环里成立。
-/
import PvsNP.AlphabetEmbed
import PvsNP.SkipEntryTM
import PvsNP.CmpBlkTM
import PvsNP.MatchKeyFull

namespace PvsNP
namespace LiftToV3

open PvsNP.AlphabetEmbed
open PvsNP.TapeL5g (LSym)
open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## 0. 带面通用引理 -/

/-- 一条带（自左向右）：读头左格反序 ++ 读头 ++ 右格。 -/
def tapeOf {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 配置逐格套 `f` ⇒ 带面逐格套 `f`。 -/
theorem tapeOf_mapCfg {Q Γ Γ' : Type} (f : Γ → Γ') (c : Cfg Q Γ) :
    tapeOf (TM.mapCfg f c) = (tapeOf c).map f := by
  simp [tapeOf, TM.mapCfg, List.map_append]

/-- **通用带面定理**：lift 过的机器跑 `n` 步，带面 = 原机跑 `n` 步的带面逐格 `liftSym`。 -/
theorem liftTM_tape {Q : Type} [DecidableEq Q] (M : TM Q (Option LSym))
    (n : ℕ) (c : Cfg Q (Option LSym)) :
    tapeOf ((liftTM M).run n (TM.mapCfg liftSym c))
      = (tapeOf (M.run n c)).map liftSym := by
  rw [liftTM_run, tapeOf_mapCfg]

/-! ## 1. 跳项机 `skipEntryTM` -/

namespace SkipEntry

/-- V3 版跳项机：状态与步数原样，字母表换成 `Option V3Sym`。 -/
def skipEntryV3 (k : ℕ) : TM (Fin (SkipEntryTM.skipN k + 3)) (Option V3Sym) :=
  liftTM (SkipEntryTM.skipEntryTM k)

/-- 步数与 LSym 版完全相同（同步数模拟）。 -/
theorem skipEntryV3_run (k n : ℕ)
    (c : Cfg (Fin (SkipEntryTM.skipN k + 3)) (Option LSym)) :
    (skipEntryV3 k).run n (TM.mapCfg liftSym c)
      = TM.mapCfg liftSym ((SkipEntryTM.skipEntryTM k).run n c) :=
  liftTM_run (SkipEntryTM.skipEntryTM k) n c

/-- 带子 = LSym 版逐格 `liftSym`。 -/
theorem skipEntryV3_tape (k n : ℕ)
    (c : Cfg (Fin (SkipEntryTM.skipN k + 3)) (Option LSym)) :
    tapeOf ((skipEntryV3 k).run n (TM.mapCfg liftSym c))
      = (tapeOf ((SkipEntryTM.skipEntryTM k).run n c)).map liftSym :=
  liftTM_tape (SkipEntryTM.skipEntryTM k) n c

/-- 把 L6v 的主定理原样搬进 V3：恰 `skipN k + 1` 步、读头右移 `skipN k` 格。 -/
theorem skipEntryV3_exact (k : ℕ) (l : List SkipEntryTM.Γ) (a : SkipEntryTM.Γ)
    (B : List SkipEntryTM.Γ) (b : SkipEntryTM.Γ) (rest : List SkipEntryTM.Γ)
    (hlen : (a :: B).length = SkipEntryTM.skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH) :
    (skipEntryV3 k).run (SkipEntryTM.skipN k + 1)
        (TM.mapCfg liftSym (SkipEntryTM.cfgAt k 0 l a (B ++ b :: rest)))
      = TM.mapCfg liftSym (SkipEntryTM.cfgAt k (SkipEntryTM.skipN k + 1)
          ((a :: B).reverse ++ l) b rest) := by
  rw [skipEntryV3_run, SkipEntryTM.skipEntry_run k l a B b rest hlen hgood]

/-- 同上，带面陈述：V3 带面 = LSym 带面逐格 `liftSym`（L6v 的 `skipEntry_tape_eq` 不用重证）。 -/
theorem skipEntryV3_tape_exact (k : ℕ) (l : List SkipEntryTM.Γ) (a : SkipEntryTM.Γ)
    (B : List SkipEntryTM.Γ) (b : SkipEntryTM.Γ) (rest : List SkipEntryTM.Γ)
    (hlen : (a :: B).length = SkipEntryTM.skipN k)
    (hgood : ∀ x ∈ (a :: B), x ≠ none ∧ x ≠ some LSym.markH) :
    tapeOf ((skipEntryV3 k).run (SkipEntryTM.skipN k + 1)
        (TM.mapCfg liftSym (SkipEntryTM.cfgAt k 0 l a (B ++ b :: rest))))
      = (tapeOf (SkipEntryTM.cfgAt k 0 l a (B ++ b :: rest))).map liftSym := by
  have h := SkipEntryTM.skipEntry_tape_eq k l a B b rest hlen hgood
  simp only [SkipEntryTM.tape] at h
  rw [skipEntryV3_tape]
  simp only [tapeOf]
  rw [h]

end SkipEntry

/-! ## 2. 块比对机 `cmpBlkTM` -/

namespace CmpBlk

/-- V3 版块比对机。 -/
def cmpBlkV3 (k n : ℕ) : TM (Fin (k + 2)) (Option V3Sym) :=
  liftTM (CmpBlkTM.cmpBlkTM k n)

/-- 步数相同。 -/
theorem cmpBlkV3_run (k n t : ℕ) (c : Cfg (Fin (k + 2)) (Option LSym)) :
    (cmpBlkV3 k n).run t (TM.mapCfg liftSym c)
      = TM.mapCfg liftSym ((CmpBlkTM.cmpBlkTM k n).run t c) :=
  liftTM_run (CmpBlkTM.cmpBlkTM k n) t c

/-- 带子逐格 `liftSym`。 -/
theorem cmpBlkV3_tape (k n t : ℕ) (c : Cfg (Fin (k + 2)) (Option LSym)) :
    tapeOf ((cmpBlkV3 k n).run t (TM.mapCfg liftSym c))
      = (tapeOf ((CmpBlkTM.cmpBlkTM k n).run t c)).map liftSym :=
  liftTM_tape (CmpBlkTM.cmpBlkTM k n) t c

end CmpBlk

/-! ## 3. 键匹配机 `matchKeyTM`（`MatchKeyFull` 的强版本） -/

namespace MatchKey

/-- V3 版键匹配机（状态集 `QMK k = Fin (k+k+2)` 原样）。 -/
def matchKeyV3 (k q a : ℕ) : TM (PvsNP.MatchKeyTM.QMK k) (Option V3Sym) :=
  liftTM (PvsNP.MatchKeyTM.matchKeyTM k q a)

/-- 步数相同。 -/
theorem matchKeyV3_run (k q a t : ℕ)
    (c : Cfg (PvsNP.MatchKeyTM.QMK k) (Option LSym)) :
    (matchKeyV3 k q a).run t (TM.mapCfg liftSym c)
      = TM.mapCfg liftSym ((PvsNP.MatchKeyTM.matchKeyTM k q a).run t c) :=
  liftTM_run (PvsNP.MatchKeyTM.matchKeyTM k q a) t c

/-- 带子逐格 `liftSym`。 -/
theorem matchKeyV3_tape (k q a t : ℕ)
    (c : Cfg (PvsNP.MatchKeyTM.QMK k) (Option LSym)) :
    tapeOf ((matchKeyV3 k q a).run t (TM.mapCfg liftSym c))
      = (tapeOf ((PvsNP.MatchKeyTM.matchKeyTM k q a).run t c)).map liftSym :=
  liftTM_tape (PvsNP.MatchKeyTM.matchKeyTM k q a) t c

end MatchKey

/-! ## 4. 边界事实（奇偶打包 vs V3 位块语义，**不兼容**） -/

/-- LSym 左端记号在 V3 里就是格定界符——跨语义撞名。 -/
theorem emb_markL_eq_sep : embLSym .markL = V3Sym.sep := rfl

/-- `data 0 ↦ b 0`：会被 V3 位块读者当成「位 0」。 -/
theorem emb_data_zero_is_bit : embLSym (.data 0) = V3Sym.b 0 := rfl

/-- 但 `data 1 ↦ b 2` 不是位格，故不存在逐格位块对应。 -/
theorem emb_data_one_not_bit :
    embLSym (.data 1) ≠ V3Sym.b 0 ∧ embLSym (.data 1) ≠ V3Sym.b 1 := by
  simp [embLSym]

end LiftToV3
end PvsNP
