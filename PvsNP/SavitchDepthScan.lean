/-
# L12v · 判零扫描接进 δ：`depthTst` 逐位扫帧 `c` 段

**首句**：本文件在候选 `delta16g`（L12s）上补出**扫描机** `delta16s`：
`depthTst` 相逐位右移读 `c` 段，见 `z1` 就把进位位置成 `z1`（粘性），
读到非 `z0/z1`（段尾 `blankA`）就落 `depthBr` 并把「是否见过 `z1`」留在进位里；
配一个列表版运行函数 `scanRun`，全证
`scan_run_carry`：从 `depthTst` 的 `z0` 变体起，扫 `W n` 格后落 `depthBr`，
进位 = `if k = 0 then z0 else z1`。

## 诚实边界（本机是候选，沿用 L12s 分机策略）

1. `delta16s` 是**候选 δ**：`descend → depthTst` 仍未进 `delta16`（L12s 已记），
   本文件只从 `delta16g` 的出口接着做扫描段。
2. **差项（带面/起点）**：`delta16g` 的 `descend → depthTst` 保留旧进位
   （`mkNew 108` 不重置），而扫描结果要求进位语义从 `z0` 起算。故扫描主张从
   `depthTst` 的 **carry=`z0` 变体**（状态 `110 = 108 + carryIdx z0`）起算；
   「入口把进位重置为 `z0`」这一步**没进 δ**，如实记为差项，只证「进位读法正确」。
3. 扫描的「段尾」按**读到非 `z0/z1` 符号**判（本机不数格子），与
   `frameC` 后紧跟空白/下一帧标记的布局一致；定理里显式接 `++ [blankA]`。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`W 4 = 4`；`depthTst = 108`、`depthBr = 112`（**112 ≠ 108**）；`4 ≠ 3`。
具体 k：`k=5` 扫完状态号 `115`（进位 `z1`），`k=0` 扫完 `114`（进位 `z0`）。
-/

import PvsNP.SavitchDepthBranch
import PvsNP.SavitchDepthZero
import PvsNP.SavitchCounterAudit

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchDepthScan

open SavitchStackTM SavitchRealTM SavitchDepthBranch SavitchDepthZero SavitchCounterAudit

/-! ## §1 扫描机的状态字面 -/

/-- 扫描起点：`depthTst` 的 carry=`z0` 变体（`108 + carryIdx z0 = 110`）。 -/
def st110 : Fin 116 := ⟨110, by norm_num⟩

/-- 扫到过 `z1` 后的进位态（`108 + carryIdx z1 = 111`）。 -/
def st111 : Fin 116 := ⟨111, by norm_num⟩

/-- `depthBr` 的 carry=`z0` 变体（`112 + 2 = 114`）。 -/
def st114 : Fin 116 := ⟨114, by norm_num⟩

/-- `depthBr` 的 carry=`z1` 变体（`112 + 3 = 115`）。 -/
def st115 : Fin 116 := ⟨115, by norm_num⟩

/-- `depthBr` 带指定进位（`112 + carryIdx c`）。 -/
def depthBrOf (c : SG) : Fin 116 := ⟨112 + carryIdx c, by have := carryIdx_lt c; omega⟩

theorem st110_ne_st111 : st110 ≠ st111 := by decide
theorem depthBrOf_z0 : depthBrOf SG.z0 = st114 := by decide
theorem depthBrOf_z1 : depthBrOf SG.z1 = st115 := by decide

/-! ## §2 扫描 δ：`depthTst` 段的三条边 -/

/-- 扫描机 δ：在 `delta16g` 上把 `depthTst` 相（`108..111`）改成
`z0 → 右移继续`、`z1 → 进位置 z1 + 右移`、其它（段尾）`→ depthBr`（stay，进位保留）。 -/
def delta16s (s : Fin 116) (g : Alph) : Fin 116 × Alph × Dir :=
  if s.val < 108 then delta16g s g
  else if s.val < 112 then
    if g = symOf SG.z0 then (s, g, Dir.right)
    else if g = symOf SG.z1 then (st111, g, Dir.right)
    else (mkNew 112 s.val (by norm_num), g, Dir.stay)
  else delta16 s g

/-- 扫描 δ 在旧状态（`< 108`）上逐字等于 `delta16g`（不改旧边）。 -/
theorem delta16s_extends_delta16g (s : Fin 116) (hs : s.val < 108) (g : Alph) :
    delta16s s g = delta16g s g := by
  unfold delta16s
  rw [ite_eq_left hs]

/-! ## §3 扫描段的三条边（逐条证明，不用 `decide` 展开大表） -/

theorem delta16s_z0 (s : Fin 116) (h1 : 108 ≤ s.val) (h2 : s.val < 112) :
    delta16s s (symOf SG.z0) = (s, symOf SG.z0, Dir.right) := by
  unfold delta16s
  rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_left rfl]

theorem delta16s_z1 (s : Fin 116) (h1 : 108 ≤ s.val) (h2 : s.val < 112) :
    delta16s s (symOf SG.z1) = (st111, symOf SG.z1, Dir.right) := by
  unfold delta16s
  rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_right (by decide), ite_eq_left rfl]

theorem delta16s_end (s : Fin 116) (h1 : 108 ≤ s.val) (h2 : s.val < 112) (g : Alph)
    (hg0 : g ≠ symOf SG.z0) (hg1 : g ≠ symOf SG.z1) :
    delta16s s g = (mkNew 112 s.val (by norm_num), g, Dir.stay) := by
  unfold delta16s
  rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_right hg0, ite_eq_right hg1]

/-! ## §4 列表版运行：`Dir.right` 吃一格继续，`stay` 就停 -/

/-- 扫描相在 `c` 段上的运行（列表视角：每步读当前格）。 -/
def scanRun (s : Fin 116) : List Alph → Fin 116
  | [] => s
  | g :: t =>
      if (delta16s s g).2.2 = Dir.right then scanRun (delta16s s g).1 t
      else (delta16s s g).1

/-- 展开一步（结构递归的定义方程）。 -/
theorem scanRun_cons (s : Fin 116) (g : Alph) (t : List Alph) :
    scanRun s (g :: t)
      = (if (delta16s s g).2.2 = Dir.right then scanRun (delta16s s g).1 t
         else (delta16s s g).1) := rfl

/-- 右移一步：把 δ 的具体结果显式给出，避免投影项卡住改写。 -/
theorem scanRun_cons_right (s : Fin 116) (g : Alph) (t : List Alph) (s' : Fin 116)
    (h : delta16s s g = (s', g, Dir.right)) :
    scanRun s (g :: t) = scanRun s' t := by
  rw [scanRun_cons, h]
  simp

theorem scanRun_cons_stay (s : Fin 116) (g : Alph) (t : List Alph)
    (h : (delta16s s g).2.2 = Dir.stay) :
    scanRun s (g :: t) = (delta16s s g).1 := by
  unfold scanRun
  rw [ite_eq_right (by rw [h]; decide)]

/-! ## §5 主定理：扫满 `W n` 位后，进位 = 是否见过 `z1` -/

/-- **全称版**：从 `depthTst` 的 `b`（`110` 或 `111`）起扫 `w` 位 `cField w k`，
再吃段尾 `blankA`，落 `depthBr`；进位为 `z0` 当且仅当「`k = 0` 且起点是 `z0`」。 -/
theorem scanRun_cField_gen (w k : ℕ) (hk : k < 2 ^ w) (b : Fin 116)
    (hb : b = st110 ∨ b = st111) :
    scanRun b ((cField w k).map symOf ++ [blankA])
      = (if k = 0 ∧ b = st110 then st114 else st115) := by
  induction w generalizing k b with
  | zero =>
      have hk0 : k = 0 := by
        have h : 2 ^ 0 = 1 := rfl
        omega
      subst hk0
      rw [cField_zero, List.map_nil, List.nil_append]
      rcases hb with h | h <;> subst h
      · have hstep : delta16s st110 blankA
            = (mkNew 112 st110.val (by norm_num), blankA, Dir.stay) :=
          delta16s_end st110 (by decide) (by decide) blankA (by decide) (by decide)
        rw [scanRun_cons_stay st110 blankA [] (by rw [hstep])]
        rw [hstep, ite_eq_left (show 0 = 0 ∧ st110 = st110 from ⟨rfl, rfl⟩)]
        apply Fin.ext
        show 112 + 110 % 4 = 114
        norm_num
      · have hstep : delta16s st111 blankA
            = (mkNew 112 st111.val (by norm_num), blankA, Dir.stay) :=
          delta16s_end st111 (by decide) (by decide) blankA (by decide) (by decide)
        rw [scanRun_cons_stay st111 blankA [] (by rw [hstep])]
        rw [hstep, ite_eq_right (show ¬ (0 = 0 ∧ st111 = st110) from by
          intro hc; exact st110_ne_st111 hc.2.symm)]
        apply Fin.ext
        show 112 + 111 % 4 = 115
        norm_num
  | succ w ih =>
      rw [cField_succ, List.map_cons, List.cons_append]
      rcases Nat.mod_two_eq_zero_or_one k with he | ho
      · have hb0 : bitAt k 0 = SG.z0 := by simp [bitAt_zero, he]
        rw [hb0]
        have h1 : 108 ≤ b.val := by rcases hb with h | h <;> subst h <;> decide
        have h2 : b.val < 112 := by rcases hb with h | h <;> subst h <;> decide
        rw [scanRun_cons_right b (symOf SG.z0) _ b (delta16s_z0 b h1 h2)]
        have hk' : k / 2 < 2 ^ w := by
          have hp : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
          rw [hp] at hk; omega
        rw [ih (k / 2) hk' b hb]
        by_cases hk0 : k = 0
        · have hk2 : k / 2 = 0 := by omega
          simp [hk0, hk2]
        · have hk2 : k / 2 ≠ 0 := by omega
          simp [hk0, hk2]
      · have hb0 : bitAt k 0 = SG.z1 := by simp [bitAt_zero, ho]
        rw [hb0]
        have h1 : 108 ≤ b.val := by rcases hb with h | h <;> subst h <;> decide
        have h2 : b.val < 112 := by rcases hb with h | h <;> subst h <;> decide
        rw [scanRun_cons_right b (symOf SG.z1) _ st111 (delta16s_z1 b h1 h2)]
        have hk' : k / 2 < 2 ^ w := by
          have hp : 2 ^ (w + 1) = 2 ^ w * 2 := pow_succ 2 w
          rw [hp] at hk; omega
        rw [ih (k / 2) hk' st111 (Or.inr rfl)]
        have hk0 : k ≠ 0 := by omega
        rw [ite_eq_right (show ¬ (k / 2 = 0 ∧ st111 = st110) from by
          intro hc; exact st110_ne_st111 hc.2.symm)]
        simp [hk0]

/-- **验收 1/2（卡面写法）**：从 `depthTst` 的 `z0` 变体起，扫 `W n` 格后落 `depthBr`，
进位 = `if k = 0 then z0 else z1`。 -/
theorem scan_run_carry (n k : ℕ) (hk : k < 2 ^ W n) :
    scanRun st110 ((cField (W n) k).map symOf ++ [blankA])
      = depthBrOf (if k = 0 then SG.z0 else SG.z1) := by
  rw [scanRun_cField_gen (W n) k hk st110 (Or.inl rfl)]
  by_cases hk0 : k = 0
  · rw [ite_eq_left (show k = 0 ∧ st110 = st110 from ⟨hk0, rfl⟩)]
    rw [ite_eq_left hk0, depthBrOf_z0]
  · rw [ite_eq_right (show ¬ (k = 0 ∧ st110 = st110) from by
      intro hc; exact hk0 hc.1)]
    rw [ite_eq_right hk0, depthBrOf_z1]

/-- **验收 3（与 spec 接口）**：扫描落点的进位 = `z1` ⟺ `c` 段非全零。 -/
theorem carry_z1_iff_scan (n k : ℕ) (hk : k < 2 ^ W n) :
    (scanRun st110 ((cField (W n) k).map symOf ++ [blankA]) = depthBrOf SG.z1)
      ↔ scanIsZero (cField (W n) k) = false := by
  have hval : (scanRun st110 ((cField (W n) k).map symOf ++ [blankA])).val
      = 112 + (if k = 0 then 2 else 3) := by
    rw [scan_run_carry n k hk]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0, depthBrOf_z0, ite_eq_left hk0]
      decide
    · rw [ite_eq_right hk0, depthBrOf_z1, ite_eq_right hk0]
      decide
  have hL : (scanRun st110 ((cField (W n) k).map symOf ++ [blankA]) = depthBrOf SG.z1)
      ↔ k ≠ 0 := by
    rw [Fin.ext_iff, hval, show (depthBrOf SG.z1).val = 115 from by decide]
    constructor
    · intro h hk0
      rw [ite_eq_left hk0] at h
      omega
    · intro hk0
      rw [ite_eq_right hk0]
  have hR : scanIsZero (cField (W n) k) = false ↔ k ≠ 0 := by
    constructor
    · intro hf hk0
      have ht : scanIsZero (cField (W n) k) = true :=
        (scanIsZero_cField (W n) k hk).2 hk0
      rw [hf] at ht
      exact (by decide : (false : Bool) ≠ true) ht
    · intro hk0
      have hne : scanIsZero (cField (W n) k) ≠ true :=
        fun ht => hk0 ((scanIsZero_cField (W n) k hk).1 ht)
      cases h : scanIsZero (cField (W n) k)
      · rfl
      · exact absurd h hne
  exact hL.trans hR.symm

/-! ## §6 数字（`#eval` + 定理） -/

#eval W 4
#eval (depthTst : Fin 116).val
#eval (depthBr : Fin 116).val
#eval (scanRun st110 ((cField 4 5).map symOf ++ [blankA])).val
#eval (scanRun st110 ((cField 4 0).map symOf ++ [blankA])).val

/-- `W 4 = 4`（`log₂ 4 + 2`）。 -/
theorem W4_eq : W 4 = 4 := by decide

/-- 两个新相号不同：**112 ≠ 108**。 -/
theorem depthBr_ne_108 : (112 : ℕ) ≠ 108 := by norm_num

/-- `4 ≠ 3`（`W 4` 不是 3）。 -/
theorem four_ne_three : (4 : ℕ) ≠ 3 := by norm_num

theorem W4_ne_three : W 4 ≠ 3 := by rw [W4_eq]; norm_num

/-- 具体 `k = 5`（`0b0101`，有 `z1`）：扫完落 `depthBr` 的 `z1` 变体（115）。 -/
theorem scan_k5_val :
    (scanRun st110 ((cField 4 5).map symOf ++ [blankA])).val = 115 := by decide

/-- 具体 `k = 0`（全零）：扫完落 `depthBr` 的 `z0` 变体（114）。 -/
theorem scan_k0_val :
    (scanRun st110 ((cField 4 0).map symOf ++ [blankA])).val = 114 := by decide

/-- 两条落点确实不同：`114 ≠ 115`（进位读法可分）。 -/
theorem scan_114_ne_115 : (114 : ℕ) ≠ 115 := by norm_num

/-! ## §7 公理自检 -/

#print axioms delta16s_extends_delta16g
#print axioms delta16s_z0
#print axioms delta16s_z1
#print axioms delta16s_end
#print axioms scanRun_cField_gen
#print axioms scan_run_carry
#print axioms carry_z1_iff_scan
#print axioms W4_eq
#print axioms depthBr_ne_108
#print axioms four_ne_three
#print axioms scan_k5_val
#print axioms scan_k0_val

end SavitchDepthScan
end PvsNP
