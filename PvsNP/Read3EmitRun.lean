import PvsNP.Read3Emit
import PvsNP.CfgNormalize

/-!
# L7br · 读机发带整段（按 `emit_gap` 拆四小段）

把读机出口帧 `readerExit` 搬到写机入口帧 `emitFrame`，按 `emit_gap` 列的四件事
逐段做（带面口径，同 L7bl 的拼接口径）：

1. `seg1_walk` / `seg1_flat`：左走整段左带，头落首 `sep`；改写为 `start`。
2. `seg2_walk` / `seg2_flat`：右走 `3(k+1)` 步，头落第 4 个 `sep`（项尾）；
   写 `hd`（机器在项尾右移一格写 `hd`，再按状态重编 `cellm nd`）。
3. `seg3_flat`：尾部补 `endCfg · cellm s · endSt`。
4. `seg4_walk` / `seg4_flat`：左走回 `start`（`left` 清空），得 `emitFrame` 带面。

无 sorry / admit / 新公理；左走右走复用 `CfgNormalize.walkLeft_spec` / `walkRight_spec`。
-/

namespace PvsNP
namespace Read3Emit

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (pref cellm)

/-- 出口帧（同 `readerExit` 的短名）。 -/
abbrev c0 (k nq na nq' na' nd : ℕ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  readerExit k nq na nq' na' nd

/-! ## 0. 带的拼接助手 -/

/-- `cellm` 拆成「块 + 尾 `sep`」。 -/
theorem cellm_eq_blk (k n : ℕ) :
    cellm k n = (PvsNP.TapeV3.blk k n).map some ++ [some V3Sym.sep] := by
  simp [PvsNP.Read3Fixed.cellm, PvsNP.TapeV3.cell]

/-- 「块 + 尾 `sep`」并回 `cellm`。 -/
theorem blk_cons_cellm (k n : ℕ) (t : List Γ) :
    (PvsNP.TapeV3.blk k n).map some ++ (some V3Sym.sep :: t) = cellm k n ++ t := by
  rw [cellm_eq_blk]; simp [List.append_assoc]

/-- 一格的长度。 -/
theorem cellm_length (k n : ℕ) : (cellm k n).length = k + 1 := by
  simp [cellm_eq_blk, PvsNP.TapeV3.blk_length]

/-- `pref` 反向（左到右的逐字形态）。 -/
theorem pref_rev (k n : ℕ) (l0 : Γ) (L' : List Γ) :
    (pref k n l0 L').reverse = L'.reverse ++ (l0 :: (PvsNP.TapeV3.blk k n).map some) := by
  simp [PvsNP.Read3Fixed.pref, List.map_reverse, List.reverse_append,
    List.reverse_reverse, List.append_assoc]

/-- 取前三格（右走 `3(k+1)` 步的落点前缀；右结合口径）。 -/
theorem take_three (k na nq' na' : ℕ) (t : List Γ) :
    (cellm k na ++ (cellm k nq' ++ (cellm k na' ++ t))).take (3 * (k + 1))
      = cellm k na ++ cellm k nq' ++ cellm k na' := by
  have hA : (cellm k na ++ cellm k nq' ++ cellm k na').length = 3 * (k + 1) := by
    rw [List.length_append, List.length_append, cellm_length, cellm_length,
      cellm_length]
    omega
  have h : cellm k na ++ (cellm k nq' ++ (cellm k na' ++ t))
      = (cellm k na ++ cellm k nq' ++ cellm k na') ++ t := by
    simp [List.append_assoc]
  rw [h, List.take_append_of_le_length (by omega), ← hA, List.take_length]

/-- 丢前三格（右走 `3(k+1)` 步后的右带；右结合口径）。 -/
theorem drop_three (k na nq' na' nd : ℕ) :
    (cellm k na ++ (cellm k nq' ++ (cellm k na' ++ cellm k nd))).drop (3 * (k + 1))
      = cellm k nd := by
  have hA : (cellm k na ++ cellm k nq' ++ cellm k na').length = 3 * (k + 1) := by
    rw [List.length_append, List.length_append, cellm_length, cellm_length,
      cellm_length]
    omega
  have h : cellm k na ++ (cellm k nq' ++ (cellm k na' ++ cellm k nd))
      = (cellm k na ++ cellm k nq' ++ cellm k na') ++ cellm k nd := by
    simp [List.append_assoc]
  rw [h, List.drop_append_of_le_length (by omega), ← hA, List.drop_length,
    List.nil_append]

/-! ## 1. 段 1：左走到首 `sep`，改写为 `start` -/

/-- `c0` 左带的反向（左到右）：首格是 `sep`，后接三块（第三块无尾 `sep`，那是读头格）。 -/
theorem c0_left_rev (k nq na nq' na' nd : ℕ) :
    ((c0 k nq na nq' na' nd).left).reverse
      = some V3Sym.sep :: (cellm k na ++ cellm k nq'
          ++ (PvsNP.TapeV3.blk k na').map some) := by
  simp [c0, readerExit, pref_rev, List.append_assoc, cellm_eq_blk]

/-- **段 1**：左走整段左带 ⇒ `left = []`、头落首 `sep`、右带 = 四格全串。 -/
theorem seg1_walk (k nq na nq' na' nd : ℕ) :
    (E k).walkLeft ((c0 k nq na nq' na' nd).left.length) (c0 k nq na nq' na' nd)
      = ⟨(c0 k nq na nq' na' nd).state, [], some V3Sym.sep,
          cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd⟩ := by
  obtain ⟨hs, hleft, hrest⟩ :=
    (E k).walkLeft_spec ((c0 k nq na nq' na' nd).left.length)
      (c0 k nq na nq' na' nd) (Nat.le_refl _)
  cases hw : (E k).walkLeft ((c0 k nq na nq' na' nd).left.length)
      (c0 k nq na nq' na' nd) with
  | mk q l g r =>
    rw [hw] at hs hleft hrest
    subst hs
    subst hleft
    have hgr : g :: r
        = some V3Sym.sep
          :: (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd) := by
      simpa [c0, readerExit, pref_rev, List.map_reverse, List.reverse_append,
        List.reverse_reverse, List.append_assoc, cellm_eq_blk] using hrest
    obtain ⟨hg, hr2⟩ := List.cons.inj hgr
    rw [hg, hr2]
    simp [List.drop_length]

/-- 段 1 的带面：首格已是 `start`。 -/
theorem seg1_flat (k nq na nq' na' nd : ℕ) :
    flat ⟨(c0 k nq na nq' na' nd).state, [], some V3Sym.start,
        cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd⟩
      = some V3Sym.start
        :: (cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd) := by
  simp [flat]

/-! ## 2. 段 2：右走到项尾，写 `hd` -/

/-- 段 1 出口（头 `start`、左空）。 -/
def c1 (k nq na nq' na' nd : ℕ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  ⟨(c0 k nq na nq' na' nd).state, [], some V3Sym.start,
    cellm k na ++ cellm k nq' ++ cellm k na' ++ cellm k nd⟩

/-- 右走 `3(k+1)` 步后的左带（头落到项尾 `sep`）。 -/
def segLeft (k na nq' na' : ℕ) : List Γ :=
  (cellm k na ++ cellm k nq' ++ (PvsNP.TapeV3.blk k na').map some).reverse
    ++ [some V3Sym.start]

/-- **段 2（走）**：右走 `3(k+1)` 步 ⇒ 头落第 4 个 `sep`（项尾），右带只剩 `cellm nd`。 -/
theorem seg2_walk (k nq na nq' na' nd : ℕ) :
    (E k).walkRight (3 * (k + 1)) (c1 k nq na nq' na' nd)
      = ⟨(c0 k nq na nq' na' nd).state, segLeft k na nq' na',
          some V3Sym.sep, cellm k nd⟩ := by
  obtain ⟨hs, hright, hrest⟩ :=
    (E k).walkRight_spec (3 * (k + 1)) (c1 k nq na nq' na' nd) (by
      simp only [c1, List.length_append, cellm_length]
      omega)
  cases hw : (E k).walkRight (3 * (k + 1)) (c1 k nq na nq' na' nd) with
  | mk q l g r =>
    rw [hw] at hs hright hrest
    simp only [c1, List.append_assoc] at hrest hright
    subst hs
    have hrest' : g :: l
        = (cellm k na ++ cellm k nq' ++ cellm k na').reverse
          ++ [some V3Sym.start] := by
      rw [take_three] at hrest
      simpa [c1] using hrest
    have h1 : (cellm k na ++ cellm k nq' ++ cellm k na').reverse
          ++ [some V3Sym.start]
        = some V3Sym.sep :: segLeft k na nq' na' := by
      simp [segLeft, cellm_eq_blk, List.reverse_append, List.append_assoc]
    have hg : g :: l = some V3Sym.sep :: segLeft k na nq' na' :=
      hrest'.trans h1
    have hr : r = cellm k nd := by
      rw [hright]
      exact drop_three k na nq' na' nd
    obtain ⟨hg1, hl1⟩ := List.cons.inj hg
    rw [hg1, hl1, hr]
    simp [c1]

/-- 段 2 出口配置：在项尾右移一格写 `hd`（机器随后按状态重编 `cellm nd`）。 -/
def c2 (k nq na nq' na' nd : ℕ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  ⟨(c0 k nq na nq' na' nd).state, some V3Sym.sep :: segLeft k na nq' na',
    some V3Sym.hd, cellm k nd⟩

/-- **段 2（带面）**：`hd` 已插入在项尾 `sep` 之后、`cellm nd` 之前。 -/
theorem seg2_flat (k nq na nq' na' nd : ℕ) :
    flat (c2 k nq na nq' na' nd)
      = some V3Sym.start
        :: (cellm k na ++ cellm k nq' ++ cellm k na'
          ++ (some V3Sym.hd :: cellm k nd)) := by
  simp [flat, c2, segLeft, cellm_eq_blk, List.reverse_append, List.append_assoc]

/-! ## 3. 段 3：尾部补 `endCfg · cellm s · endSt` -/

/-- 段 3 出口配置：`cellm nd` 之后写出 `endCfg · cellm s · endSt`。 -/
def c3 (k nq na nq' na' nd s : ℕ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  ⟨(c0 k nq na nq' na' nd).state, some V3Sym.sep :: segLeft k na nq' na',
    some V3Sym.hd,
    cellm k nd ++ (some V3Sym.endCfg :: (cellm k s ++ [some V3Sym.endSt]))⟩

/-- **段 3（带面）**：尾三样已补齐。 -/
theorem seg3_flat (k nq na nq' na' nd s : ℕ) :
    flat (c3 k nq na nq' na' nd s)
      = some V3Sym.start
        :: (cellm k na ++ cellm k nq' ++ cellm k na'
          ++ (some V3Sym.hd
            :: (cellm k nd ++ (some V3Sym.endCfg
              :: (cellm k s ++ [some V3Sym.endSt]))))) := by
  simp [flat, c3, segLeft, cellm_eq_blk, List.reverse_append, List.append_assoc]

/-! ## 4. 段 4：走回 `start`（`left` 清空） -/

/-- 段 4 出口配置：`left = []`、头 `start`，右带 = 目标带面（除状态外即 `emitFrame`）。 -/
def c4 (k nq na nq' na' nd s : ℕ) : Cfg (PvsNP.Read3Fixed.QF k) Γ :=
  ⟨(c0 k nq na nq' na' nd).state, [], some V3Sym.start,
    cellm k na ++ cellm k nq' ++ cellm k na'
      ++ (some V3Sym.hd
        :: (cellm k nd ++ (some V3Sym.endCfg
          :: (cellm k s ++ [some V3Sym.endSt]))))⟩

/-- **段 4（走）**：左走整段左带 ⇒ `left = []`、头落首格 `start`。 -/
theorem seg4_walk (k nq na nq' na' nd s : ℕ) :
    (E k).walkLeft ((c3 k nq na nq' na' nd s).left.length)
        (c3 k nq na nq' na' nd s) = c4 k nq na nq' na' nd s := by
  obtain ⟨hs, hleft, hrest⟩ :=
    (E k).walkLeft_spec ((c3 k nq na nq' na' nd s).left.length)
      (c3 k nq na nq' na' nd s) (Nat.le_refl _)
  cases hw : (E k).walkLeft ((c3 k nq na nq' na' nd s).left.length)
      (c3 k nq na nq' na' nd s) with
  | mk q l g r =>
    rw [hw] at hs hleft hrest
    rw [List.take_length] at hrest
    subst hs
    have h1 : ((c3 k nq na nq' na' nd s).left).reverse
          ++ (c3 k nq na nq' na' nd s).head :: (c3 k nq na nq' na' nd s).right
        = some V3Sym.start
          :: (cellm k na ++ cellm k nq' ++ cellm k na'
            ++ (some V3Sym.hd
              :: (cellm k nd ++ (some V3Sym.endCfg
                :: (cellm k s ++ [some V3Sym.endSt]))))) := by
      simp [c3, segLeft, cellm_eq_blk, List.reverse_append, List.append_assoc]
    have hg : g :: r = some V3Sym.start
          :: (cellm k na ++ cellm k nq' ++ cellm k na'
            ++ (some V3Sym.hd
              :: (cellm k nd ++ (some V3Sym.endCfg
                :: (cellm k s ++ [some V3Sym.endSt]))))) :=
      hrest.trans h1
    obtain ⟨hg1, hr2⟩ := List.cons.inj hg
    have hl : l = List.drop (c3 k nq na nq' na' nd s).left.length
        (c3 k nq na nq' na' nd s).left := hleft
    rw [hg1, hr2, hl]
    simp [c4, List.drop_length, List.append_assoc, c3]

/-- **段 4（汇）**：`c4` 的带面逐字等于写机入口帧 `emitFrame`（状态差一步 `accQf`）。 -/
theorem seg4_flat_eq_emitFrame (k nq na nq' na' nd s : ℕ) :
    flat (c4 k nq na nq' na' nd s)
      = flat (emitFrame k [na', nq', na] nd [] s []) := by
  rw [emitFrame_flat]
  simp [flat, c4, cells3_map, posthd_nil, List.append_assoc]

#print axioms seg1_walk
#print axioms seg1_flat
#print axioms seg2_walk
#print axioms seg2_flat
#print axioms seg3_flat
#print axioms seg4_walk
#print axioms seg4_flat_eq_emitFrame

end Read3Emit
end PvsNP
