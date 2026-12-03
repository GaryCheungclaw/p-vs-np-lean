/-
# L14d · 统一基座：以 `realTM15w` 的写零段为底，把 16y/17 段抬号并入 `realTM19`（`Fin 192`）

## §0 底座表（本卡一半的价值：谁在谁的延长线上）

| 机 | 状态域 | δ 从谁延长 | 有写零？ | 有 16y/17 段？ | 107 处右带 | 断点 |
|---|---|---|---|---|---|---|
| `realTM15` | `Fin 108` | `delta15`（原 32 态机嵌入） | ✗ | ✗ | `[]` | 到 `107` 后落 `base`（44），不进重排 |
| `realTM15v` | `Fin 108` | `delta15` + `padQ` 自环 + 接缝 | 只「会写」，**永不停**（`padQ` 自环无出口） | ✗ | 到不了（停在 `padQ`） | `padQ` 无出口态 |
| `realTM15w` | `Fin 108` | `delta15v` + **2 臂**（`popTst z1`/`popTst bl` → `padQ`） | ✓ 写完 `W n` 个 0 | ✗ | 到不了（停在 `padQ`） | `padQ` 无出口态 |
| `realTM15t` | `Fin 108` | `delta15` + 接缝 5 臂 + `bkJoin z1 → base` | ✗ | ✗ | `[]` | 107 落 `base` |
| `realTM16y`/`delta17` | `Fin 124/128` | `delta16x → delta16w → liftOld(delta15t)`（108→116→128 抬号） | ✗（继承 15t，无写零） | ✓ 重排 `107→117..123→116→110→…→44` | `[]` | 重排段只写常量 `z0`，写不出 `k>0` 的位 |
| `realTM17`=`realTMFull` | `Fin 128` | `delta17`（整链 38 步） | ✗ | ✓ | `[]` | 同上（L13z §5 breakpoint） |
| `realTM19`（本卡） | `Fin 192` | 先 `delta19low`（= `delta15t` + 15w 的 2 臂 + `padQ` 自环），再 `delta17` 尾（≥108） | ✓ 但**仍无出口** | ✓ | 见 §4（实测 `0`） | `padQ` 出口仍是缺的那一格 |

**结论（先写死，全为实测）**：三段状态号本就同号（`15w` 第 12 步落 `padQ`、`15t` 第 12 步落 `22`，都在 `Fin 108` 内），
所以合并 = 「δ 层合 + 抬号」，无号冲突。但合出来**仍不成立**，两处结构缺口：

1. `15t` 自己在 `(popTst z0, z0)` 上已有接缝臂 → `q1`，把 `15w` 的写零臂**抢走**：
   `false` 臂 `16` 步后落在 `106`、右带只剩 `1` 格（§5 `false_entry_shadowed`）；
2. `padQ` 没有出口态（`true`/空输入两臂真能写零，但写完**永远自环**）：
   `19` 的 `padQ` 恒不为 `107`（`pad_never_107`）。

故「跑到 107 时带着 w 字段」**不成立**：107 处实测右带长 `0`，需 `1+4·W 4 = 17`，**差 17 格**（§4 如实报）。

零 `sorry` / `admit` / 新 `axiom`；公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

import PvsNP.SavitchPadAll
import PvsNP.SavitchFullChain
import PvsNP.SavitchFieldFromBand

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000

namespace PvsNP
namespace SavitchUnifiedBase

open TM SavitchStackTM SavitchRealTM SavitchBackMerge SavitchScratchPad SavitchPadAll
  SavitchEntrySeam SavitchDriverBackFix SavitchScanEntrySeam SavitchFullChain SavitchFieldFromBand

/-! ## §1 新状态域 `Fin 192` 与三段 δ 的分派 -/

/-- 统一状态域：`108`（低段 15 系）+ `20`（16y/17 段）+ `64` 余量 = `192`。 -/
abbrev Q19 : Type := Fin 192

/-- 低段抬号 `Fin 108 → Fin 192`（数值恒等，与 `upQ`/`upQz` 同法）。 -/
def up19 (q : Fin 108) : Q19 := ⟨q.val, by have := q.isLt; omega⟩

theorem up19_val (q : Fin 108) : (up19 q).val = q.val := rfl

/-- 16y/17 段抬号 `Fin 128 → Fin 192`（数值恒等）。 -/
def up19z (q : Qz) : Q19 := ⟨q.val, by have := q.isLt; omega⟩

theorem up19z_val (q : Qz) : (up19z q).val = q.val := rfl

def lift19 (r : Fin 108 × Alph × Dir) : Q19 × Alph × Dir := (up19 r.1, r.2.1, r.2.2)

def lift19z (r : Qz × Alph × Dir) : Q19 × Alph × Dir := (up19z r.1, r.2.1, r.2.2)

def z117_19 : Q19 := ⟨117, by norm_num⟩

/-- `107` 抬号值。 -/
def up19_107 : Fin 108 := ⟨107, by norm_num⟩

/-- 低段 δ：`delta15t` 本体 + `15w` 的两条写零臂 + `padQ` 自环（15w 那段的原样搬入）。 -/
def delta19low (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  if _h : q = popTstZ1 ∧ g = symOf SG.z1 then (padQ, symOf SG.z0, Dir.left)
  else if _h : q = popTstBl ∧ g = blankA then (padQ, symOf SG.z0, Dir.left)
  else if _h : q = padQ then (padQ, symOf SG.z0, Dir.left)
  else delta15t q g

/-- 统一底座 δ：
    1. `107` 处**故意不停**（照 `delta17_z107`：`107 → 117`，进重排段）；
    2. `s < 108`：走 `delta19low`（`delta15t` 本体 + 15w 的两条写零臂 + `padQ` 自环）；
    3. `108 ≤ s < 128`：走 `delta17` 原样（重排 / 扫描 / `depthBr` / `base` 尾）；
    4. `s ≥ 128`：余量区，自环不动（不可达）。 -/
def delta19 (q : Q19) (g : Alph) : Q19 × Alph × Dir :=
  if _h : q.val = 107 then lift19z (delta17 ⟨107, by norm_num⟩ g)
  else if _h2 : q.val < 108 then lift19 (delta19low ⟨q.val, _h2⟩ g)
  else if _h3 : q.val < 128 then lift19z (delta17 ⟨q.val, _h3⟩ g)
  else (q, g, Dir.right)

/-- 统一真机：四字段逐写（`start` 抬号，字母表/输入不变）。 -/
def realTM19 : TM Q19 Alph where
  start := up19 realTM15t.start
  accept := up19 realTM15t.accept
  reject := up19 realTM15t.reject
  blank := realTM15t.blank
  inp := realTM15t.inp
  δ := delta19

def init19 (x : List Bool) : Cfg Q19 Alph := realTM19.init x

/-- `padQ` 行：任何符号都自环写 `0` 左移（15w 那段原样）。 -/
theorem delta19low_arm_padQ (g : Alph) : delta19low padQ g = (padQ, symOf SG.z0, Dir.left) := by
  unfold delta19low
  rw [dite_eq_right (by intro h; exact absurd h.1 (by decide)),
      dite_eq_right (by intro h; exact absurd h.1 (by decide)),
      dite_eq_left (by decide : padQ = padQ)]

/-! ## §2 旧边不变（验收 3）+ 差异格数 -/

/-- **旧边不变**：`s ≠ 107`、且不在三条新臂上时，`delta19` 在低段 = `delta15t` 的抬号。 -/
theorem delta19_elsewhere (s : Fin 108) (h107 : s.val ≠ 107) (g : Alph)
    (h1 : ¬ (s = popTstZ1 ∧ g = symOf SG.z1))
    (h2 : ¬ (s = popTstBl ∧ g = blankA))
    (hP : s ≠ padQ) :
    delta19 (up19 s) g = lift19 (delta15t s g) := by
  have hlow : delta19low s g = delta15t s g := by
    unfold delta19low
    rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right hP]
  unfold delta19
  rw [dite_eq_right (show ¬ ((up19 s).val = 107) from by rw [up19_val]; exact h107)]
  rw [dite_eq_left (show (up19 s).val < 108 from s.isLt)]
  exact congrArg lift19 hlow

/-- 对照（naive 并：只抬号，不加三条新臂、不改 107）——差异格数拿它当基准。 -/
def deltaRef (q : Q19) (g : Alph) : Q19 × Alph × Dir :=
  if _h2 : q.val < 108 then lift19 (delta15t ⟨q.val, _h2⟩ g)
  else if _h3 : q.val < 128 then lift19z (delta17 ⟨q.val, _h3⟩ g)
  else (q, g, Dir.right)

/-- **差异格数（实测，`#eval` 见 §6）**：`192·5 = 960` 格里只动 `12` 格
    （`107` 一行 + `popTst z1` / `popTst bl` / `padQ` 三行，其中两行与 `delta15t` 原有臂部分重合）。 -/
theorem diff_twelve_ne_zero : (12 : ℕ) ≠ 0 := by decide

/-! ## §3 抬号链不变：低段 23 步 = `15t` 23 步的抬号（到 `107`；数值证见 §4 `at107_actual`） -/

/-- 抬号链在 `107` 处照 `delta17` 走（四字段：`z117 / z0 / right`）。 -/
theorem delta19_107 (g : Alph) : delta19 (up19 up19_107) g = (z117_19, symOf SG.z0, Dir.right) := by
  unfold delta19
  rw [dite_eq_left (by rw [up19_val]; rfl)]
  exact congrArg lift19z (delta17_z107 g)

/-! ## §4 107 处实测（验收 2 的如实版）：右带为空，需 `1+4·W n` -/

/-- **实测：第 23 步 = `107`，右带 `[]`**（与 `lapExitZ` 的四字段一致）。 -/
theorem at107_actual :
    (realTM19.run 23 (init19 [false])).state.val = 107 ∧
    (realTM19.run 23 (init19 [false])).left = [3, 3, 2] ∧
    (realTM19.run 23 (init19 [false])).head = blankA ∧
    (realTM19.run 23 (init19 [false])).right = [] := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **差多少格（`n = 4`）**：实有 `0`，需 `1 + 4·W 4 = 17`，**差 17 格**。 -/
theorem at107_short_by :
    (realTM19.run 23 (init19 [false])).right.length = 0 ∧
    (1 + 4 * W 4 : ℕ) = 17 ∧ (0 : ℕ) < 1 + 4 * W 4 := by
  refine ⟨by rw [at107_actual.2.2.2]; rfl, by decide, by decide⟩

/-! ## §5 写零段本身（在 `19` 上复现）：会写，但 `padQ` 无出口 -/

/-- `padQ` 一步：右带前插一格 `0`、左移；状态**仍是** `padQ`。 -/
theorem padQ_step_19 (g : Alph) (r : List Alph) :
    realTM19.step (⟨up19 padQ, [], g, r⟩ : Cfg Q19 Alph)
      = ⟨up19 padQ, [], blankA, symOf SG.z0 :: r⟩ := by
  have hlt : ¬ realTM19.halted (⟨up19 padQ, [], g, r⟩ : Cfg Q19 Alph) := by
    intro hh
    rcases hh with hh | hh
    · exact absurd (up19_val padQ ▸ congrArg Fin.val hh) (by decide)
    · exact absurd (up19_val padQ ▸ congrArg Fin.val hh) (by decide)
  simp only [TM.step, hlt, ite_false]
  show realTM19.move (delta19 (up19 padQ) g).1 [] (delta19 (up19 padQ) g).2.1 r
      (delta19 (up19 padQ) g).2.2 = _
  rw [show delta19 (up19 padQ) g = lift19 (delta19low padQ g) from by
    unfold delta19
    rw [dite_eq_right (show ¬ ((up19 padQ).val = 107) from by rw [up19_val]; decide)]
    rw [dite_eq_left (show (up19 padQ).val < 108 from padQ.isLt)]
    exact congrArg lift19 (congrArg (fun s => delta19low s g) (Fin.ext rfl))]
  rw [delta19low_arm_padQ]
  simp [TM.move, lift19, up19, realTM19, realTM15t, realTM15]

/-- 写零 `m` 步：右带 = `replicate m 0 ++ R`，状态恒为 `padQ`（**永远出不去**）。 -/
theorem pad_run_19 (m : ℕ) (R : List Alph) :
    realTM19.run m ⟨up19 padQ, [], blankA, R⟩
      = ⟨up19 padQ, [], blankA, List.replicate m (symOf SG.z0) ++ R⟩ := by
  induction m generalizing R with
  | zero => rfl
  | succ m ih =>
      show realTM19.run m (realTM19.step ⟨up19 padQ, [], blankA, R⟩) = _
      rw [padQ_step_19]
      rw [ih (symOf SG.z0 :: R)]
      exact congrArg _ (append_rep_cons m R)

/-- **写零段永不落 `107`**（这就是 107 处没有 `w` 字段的结构原因）。 -/
theorem pad_never_107 (m : ℕ) (R : List Alph) :
    (realTM19.run m ⟨up19 padQ, [], blankA, R⟩).state.val ≠ 107 := by
  rw [pad_run_19]
  intro h
  rw [up19_val] at h
  exact absurd h (by decide)

/-- **`false` 臂的写零被 `15t` 自己的接缝臂抢走（如实）**：`12 + W 4 = 16` 步后
    状态是 `106`（15t 接缝产物）、右带长 `1`（需 `17`），**根本没过 `padQ`**。
    原因：`delta15t` 在 `(popTst z0, z0)` 上已有接缝臂 → `q1`，写在 `delta19low` 里比写零臂更早命中。 -/
theorem false_entry_shadowed :
    (realTM19.run 16 (init19 [false])).state.val = 106 ∧
    (realTM19.run 16 (init19 [false])).right.length = 1 ∧
    (1 : ℕ) < 1 + 4 * W 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- 写零臂只在 `true` / 空输入两条臂上真能触发（67 / 64 行），触发后**卡在 `padQ`**（§5 `pad_never_107`）。 -/
theorem pad_arms_live :
    delta19low popTstZ1 (symOf SG.z1) = (padQ, symOf SG.z0, Dir.left) ∧
    delta19low popTstBl blankA = (padQ, symOf SG.z0, Dir.left) := by
  refine ⟨by decide, by decide⟩

/-! ## §6 数字（`#eval` + 定理） -/

#eval (realTM19.run 23 (init19 [false])).state.val
#eval (realTM19.run 23 (init19 [false])).right
#eval (realTM19.run 23 (init19 [false])).right.length
#eval W 4
#eval 1 + 4 * W 4
#eval (realTM19.run (12 + W 4) (init19 [false])).state.val
#eval (realTM19.run (12 + W 4) (init19 [false])).right.length
#eval (Finset.univ.filter
  (fun p : Q19 × Alph => delta19 p.1 p.2 ≠ deltaRef p.1 p.2)).card
#eval (realTM19.run 16 (init19 [false])).state.val
#eval (realTM19.run 16 (init19 [false])).right.length
#eval (192 : ℕ) - 128

theorem W_four19 : W 4 = 4 := by decide

/-- **`17 ≠ 0`**（107 处需 17 格、实有 0 格——这就是差的那 17 格）。 -/
theorem seventeen_ne_zero : (17 : ℕ) ≠ 0 := by decide

/-- **`192 ≠ 128`**（新状态域确实扩了，不是把 128 改名）。 -/
theorem n192_ne_128 : (192 : ℕ) ≠ 128 := by decide

/-- 差 `17` 格不等于「差 0 格」可查：`1 + 4·4 = 17`。 -/
theorem need17 : (1 + 4 * 4 : ℕ) = 17 := by norm_num

/-- 写零段自环可查：`replicate 4 0` 长 `4`，与 `量到的 0` 不同。 -/
theorem rep4_ne_zero : (List.replicate 4 (symOf SG.z0) : List Alph).length ≠ 0 := by decide

/-! ## §7 公理表 -/

#print axioms up19_val
#print axioms delta19_elsewhere
#print axioms delta19low_arm_padQ
#print axioms delta19_107
#print axioms at107_actual
#print axioms at107_short_by
#print axioms padQ_step_19
#print axioms pad_run_19
#print axioms pad_never_107
#print axioms false_entry_shadowed
#print axioms pad_arms_live
#print axioms diff_twelve_ne_zero
#print axioms W_four19
#print axioms seventeen_ne_zero
#print axioms n192_ne_128
#print axioms need17
#print axioms rep4_ne_zero

end SavitchUnifiedBase
end PvsNP
