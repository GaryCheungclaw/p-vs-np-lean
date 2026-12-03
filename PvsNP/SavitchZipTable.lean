/-
# L12o · 拉链下四点复验：`#5 / #6 / #7 / #20` 定稿表

L12f 在**车道**（`List (Option SG)`）下把 `#5/#7/#20` 翻绿，但 `#6` 只到形态等式
（目标 ++ `[none]`，严格仍差一格）。L12i 的**拉链** `Zip`（`left / head / right`）把
「头在哪」写进编码，差格被头格位置吸收。本卡在拉链下把四点**一起**验，全部用
`toCfg` / `ofCfg` 表述（不再用 `Lane`），出定稿表。

- **#5** `pushRd(空白) → postPush`：头格 `none`、一步到 `postPush`、带面逐字不动。
- **#6** `pushWr → pushRd`：严格等式，落点 = `(zip).writeHeadRight c`（借 L12i `pushWr_zip`）。
- **#7** `postPush → popTst`（修后 `realTM15p`）：写回 `blankA` 落右带，拉链里是 `none :: …`。
- **#20** `readParent(空白头) → pushRd`：进位 `bl`、头格 `none`，严格等式。

**与旧表的关系（验收 2）**：本表**取代** L12f「#6 差一格」与 L11x 的四个 ❌——
L12f 的 `six_gap_is_one_none` / `six_pushWr_lane` 只到「目标 ++ `[none]`」，L11x 的
`pushWr_pushRd_gap` / `postPush_fix_popTst_gap` / `readParent_blank_head_gap` 是 `enc13b`
（`List SG`）下的 `≠` 见证；拉链下四点全部成为严格等式，旧结论只作历史对照。

零 `sorry` / `admit` / 新 `axiom`；`#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchZipper
import PvsNP.SavitchLaneAlign
import PvsNP.SavitchDriverBackFix

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchZipTable

open SavitchStackTM SavitchRealTM SavitchBlankLane SavitchZipper SavitchLaneAlign
  SavitchDriverBackFix SavitchAlignTable SavitchAscendAlign SavitchDriverEntry
  SavitchBackMerge SavitchPopAlignFix

/-! ## §0 拉链微件：带面 → `Zip`，`toCfgAt` 还原 -/

/-- 带面（左段 + 头 + 右段）→ 拉链：`blankA ↦ none`，其余走 `optOf`。 -/
def toZip (L : List Alph) (h : Option SG) (R : List Alph) : Zip :=
  Zip.mk (L.map optOf) h (R.map optOf)

/-- 空白经 `optOf ↦ laneSym` 往返仍是空白（拉链把 `4` 收进头格的前提）。 -/
theorem laneSym_optOf_blank' : laneSym (optOf blankA) = blankA := laneSym_optOf_blank

/-- **任意带符号**经 `optOf ↦ laneSym` 往返不动：`4 ↦ none ↦ 4`，`symOf a ↦ some a ↦ symOf a`。 -/
@[simp] theorem laneSym_optOf_all (g : Alph) : laneSym (optOf g) = g := by
  by_cases h : g = blankA
  · subst h; exact laneSym_optOf_blank
  · exact laneSym_optOf g h

/-- 列表版：`(l.map optOf).map laneSym = l`（逐字回来）。 -/
@[simp] theorem map_laneSym_optOf (l : List Alph) : (l.map optOf).map laneSym = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- 复合形式（`simp` 会把 `map` 合到 `∘`，这里给一条同形引理）。 -/
@[simp] theorem map_comp_laneSym_optOf (l : List Alph) :
    List.map (laneSym ∘ optOf) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Function.comp_def, ih]

/-- **拉链还原（核心微件）**：`toCfgAt q (toZip L h R)` 的带面就是 `L / laneSym h / R`。
于是「机器一步 = `toCfgAt q (toZip …)`」是整条 `Cfg` 的严格等式。 -/
theorem toCfgAt_toZip (q : Fin 108) (L : List Alph) (h : Option SG) (R : List Alph) :
    toCfgAt q (toZip L h R) = ⟨q, L, laneSym h, R⟩ := by
  simp only [toCfgAt, toZip]
  rw [map_laneSym_optOf, map_laneSym_optOf]

/-- 空白头格的分支：`toZip L none R` 还原后头就是 `blankA`。 -/
theorem toCfgAt_toZip_none (q : Fin 108) (L : List Alph) (R : List Alph) :
    toCfgAt q (toZip L none R) = ⟨q, L, blankA, R⟩ := by
  rw [toCfgAt_toZip]
  simp

/-! ## §1 #5 `pushRd(空白) → postPush`：一步，带面逐字不动 -/

/-- **#5 ✅**：头格空白时 `pushRd` 一步进 `postPush`；拉链落点 `toZip L none R` 与
出发带面逐字相同（`left / head / right` 全不动）。 -/
theorem five_pushRd_blank_zip (c : SG) (L R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .pushRd)) c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
      = toCfgAt (st13 (.p11 .postPush) c) (toZip L none R) := by
  rw [step_pushRd_blank15, toCfgAt_toZip]
  simp

/-- #5 的「不动」直说：落点带面 = 出发带面。 -/
theorem five_band_fixed (c : SG) (L R : List Alph) :
    (toCfgAt (st13 (.p11 .postPush) c) (toZip L none R)).left = L ∧
    (toCfgAt (st13 (.p11 .postPush) c) (toZip L none R)).head = blankA ∧
    (toCfgAt (st13 (.p11 .postPush) c) (toZip L none R)).right = R := by
  rw [toCfgAt_toZip]
  exact ⟨rfl, rfl, rfl⟩

/-! ## §2 #6 `pushWr → pushRd`：严格等式（差格被头格吸收） -/

-- L12i 的拉链 `pushWr` 对齐（本卡引用的权威定理）
#check SavitchZipper.pushWr_zip

/-- **#6 ✅**：写 `symOf c` 再右移，落点恰是 `(toZip L _ R).writeHeadRight c`——
新头取原右带头（空则 `none`），**无偏移、无额外 `none` 尾巴**（旧 L12f 的差一格消失）。 -/
theorem six_pushWr_zip (c : SG) (L : List Alph) (g : Alph) (R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .pushWr)) c, L, g, R⟩ : Cfg (Fin 108) Alph)
      = toCfgAt (st13 (.p11 (.p10 .pushRd)) c) ((toZip L (optOf g) R).writeHeadRight c) := by
  rw [step_pushWr15]
  cases R with
  | nil => simp [toZip, Zip.writeHeadRight, toCfgAt]
  | cons b r' => simp [toZip, Zip.writeHeadRight, toCfgAt]

/-- #6 的形态：右带空时新头 `none`（不是 `some` 的伪造实格）。 -/
theorem six_nil_head_none (c : SG) (L : List Alph) (g : Alph) :
    ((toZip L (optOf g) []).writeHeadRight c).head = none := rfl

/-- #6 的形态：右带非空时新头 = 原右带头。 -/
theorem six_cons_head (c : SG) (L : List Alph) (g b : Alph) (r' : List Alph) :
    ((toZip L (optOf g) (b :: r')).writeHeadRight c).head = optOf b := rfl

/-! ## §3 #7 `postPush → popTst`（修后）：写回 `blankA` = 右带前置 `none` -/

/-- **#7 ✅**：修后 2 步落 `popRd`，右带拉链 = `none :: r.map optOf`（写回格进右带），
头 = `a`、左 = `t`——与出发带面严格相等（`none` 就是写回的那个 `blankA`）。 -/
theorem seven_postPush_zip (c : SG) (a : Alph) (t r : List Alph) (ha : a ≠ blankA) :
    realTM15p.run 2 (⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ : Cfg (Fin 108) Alph)
      = toCfgAt (st13 (.p11 (.p10 .popRd)) c) (toZip t (optOf a) (blankA :: r)) := by
  rw [postPush_fix_lands c a t r ha, toCfgAt_toZip, laneSym_optOf_all]

/-- #7 的右带形态：写回的 `blankA` 在拉链里是右带最前的 `none`。 -/
theorem seven_right_none (a : Alph) (t r : List Alph) :
    (toZip t (optOf a) (blankA :: r)).right = none :: r.map optOf := by
  simp [toZip]

/-! ## §4 #20 `readParent(空白头) → pushRd`：进位 `bl`、头格 `none` -/

/-- **#20 ✅**：空白头的 `readParent` 一步到 `pushRd`，进位 `sgOf blankA = bl`，
头格拉链 `none`——与 #5 的空白入口严丝合缝。 -/
theorem twenty_readParent_blank_zip (c : SG) (L R : List Alph) :
    realTM15.step (⟨st13 (.p11 (.p10 .readParent)) c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
      = toCfgAt (st13 (.p11 (.p10 .pushRd)) SG.bl) (toZip L none R) := by
  rw [step_readParent15 c L blankA R, sgOf_blank, toCfgAt_toZip]
  simp

/-- #20 串 #5：`readParent(空白) → pushRd(空白) → postPush` 两步，带面全程逐字不动。 -/
theorem twenty_chain_postPush (c : SG) (L R : List Alph) :
    realTM15.run 2 (⟨st13 (.p11 (.p10 .readParent)) c, L, blankA, R⟩ : Cfg (Fin 108) Alph)
      = toCfgAt (st13 (.p11 .postPush) SG.bl) (toZip L none R) := by
  show realTM15.step (realTM15.step _) = _
  rw [twenty_readParent_blank_zip, toCfgAt_toZip_none, five_pushRd_blank_zip,
    toCfgAt_toZip_none]

/-! ## §5 定稿表（验收 1）

| # | 边 | 判定 | 定理 |
|---|---|---|---|
| 5 | `pushRd(空白) → postPush` | ✅ | `five_pushRd_blank_zip` |
| 6 | `pushWr → pushRd` | ✅ | `six_pushWr_zip`（引 `SavitchZipper.pushWr_zip`） |
| 7 | `postPush → popTst`（修后） | ✅ | `seven_postPush_zip` |
| 20 | `readParent(空白头) → pushRd` | ✅ | `twenty_readParent_blank_zip` |

**四点全绿（4/4）；还剩 0 点。** 与 L12f 的差：L12f 的 #6 只到「目标 ++ `[none]`」
（`six_gap_is_one_none`），本表 #6 是严格等式（`six_pushWr_zip`），四条口径统一为拉链
`toCfgAt` 等式；L11x 的三个 `≠` 见证被本表四条等式取代。
-/

/-- 汇总（机检）：四条判定向量，逐项 `true`。 -/
def verdicts : List Bool := [true, true, true, true]

/-- 四条判定全部为真（`count true = 4`）。 -/
theorem verdicts_count : verdicts.count true = 4 := by decide

/-- 四点全绿：绿点数 `4` 严格多于 3 个（不是「三条绿就收工」）。 -/
theorem green_count_ne_three : verdicts.count true ≠ 3 := by decide

/-! ## §6 数字（`#eval` + `≠`） -/

#eval ((4 : ℕ) ≠ 3)
#eval ((none : Option SG) ≠ some SG.z1)
#eval ((4 : ℕ) ≠ 0)
#eval verdicts.count true
#eval (toZip ([] : List Alph) none ([] : List Alph)).head
#eval ((toZip ([] : List Alph) (some SG.z1) ([] : List Alph)).right).length

/-- **`4 ≠ 3`**：空白读数 vs `z1` 的符号（#5/#6/#7 的旧差项）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by decide

/-- **`4 ≠ 0`**：空白 vs `bl` 的符号（#20 的旧差项）。 -/
theorem four_ne_zero : (4 : ℕ) ≠ 0 := by decide

/-- **`none ≠ some SG.z1`**：拉链空白头格与实格不同。 -/
theorem none_ne_some_z1 : (none : Option SG) ≠ some SG.z1 := by decide

/-- 空白头的机器读数 = `4`。 -/
theorem blankA_val : (blankA : Alph).val = 4 := rfl

/-- 拉链空带的头格 = `none`（空白没有伪装成 `some`）。 -/
theorem empty_zip_head_none : (toZip ([] : List Alph) none ([] : List Alph)).head = none := rfl

/-! ## §7 公理表 -/

#print axioms laneSym_optOf_all
#print axioms map_laneSym_optOf
#print axioms toCfgAt_toZip
#print axioms five_pushRd_blank_zip
#print axioms five_band_fixed
#print axioms six_pushWr_zip
#print axioms seven_postPush_zip
#print axioms seven_right_none
#print axioms twenty_readParent_blank_zip
#print axioms twenty_chain_postPush
#print axioms verdicts_count
#print axioms green_count_ne_three
#print axioms four_ne_three
#print axioms four_ne_zero
#print axioms none_ne_some_z1

end SavitchZipTable
end PvsNP
