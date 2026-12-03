/-
# L13u · 重排段：`107 → 造 cField + 置 z0 → 18`

**首句**：本文件新建候选机 `delta16y`（`Fin 124` = 116 + 8 个新状态号，2 个新相）：在 `delta16x`
（L13s）上把 `bkJoin z1`（`107`）的出口从「一步落 `descend bl`（`16`）」改成
「**8 步重排段**」：右行在 4 格上铺 `cField 4 0` 的 4 位（全 `z0`），再左回 4 格，
落 `descend z0`（`18`）；落点**逐字段对上**：状态 `18`、左带 `[3,3,2]`（原样）、
头 `z0`、右带 `[z0,z0,z0,blankA]`（即 `(cField 4 0).map symOf ++ [blankA]` 去掉头那一位）。

## 要造几位 `c`（位数由源码定）

扫描相读的是帧的 `c` 字段，宽 `W n` 格（`SavitchStackTM.W n = log₂ n + 2`；
`SavitchCounterAudit` 定位「第 `1+2·W n` 格起、低位在前」）。本机跑 `n = 4`
（`W 4 = 4`，`SavitchDepthScan.W4_eq`）⇒ 要造 **4 位** `c`。

## 为什么 8 步 / 2 个新相（诚实边界 1）

单带每步只能写当前头格：写 4 位至少 4 步（每位一格，无法插格）；把 head 从第 4 位
挪回第 1 位、且让左带 `[3,3,2]` **一位不丢**地复原，必须回满 4 步（回 3 步时原头格
还留在左带上）。故 4 + 4 = **8 步**，用 2 个新相 × 4 进位 = 8 个状态号
（写相 `117..119` + `107` 自己写第 1 位、回相 `120..123`）。比卡面「2–4 个态」多，
是单带最短步数压不下去，如实记。

## 诚实边界 2（铺的是常量 field）

本段铺的是 `k = 0` 的字面常量（全 `z0`）：`k` **没有**从带面/进位算出，
只做「把 field 铺上带 + 头挪到 `z0`」这一步；`k` 的读数仍是后面扫描相的事。
`k = 0` 这一格也**没有**接控制边：`18`（`descend z0`）在本机里仍走旧块
`delta15t` → `pushRd z0`（`10`），**不改 `descend` 出口**（卡面禁令；`descend`
相被入口共用，见 L13s 的 `entry_needs_pushRd`）。

零 `sorry` / `admit` / 新 `axiom`；文末公理表 ⊆ `[propext, Classical.choice, Quot.sound]`。

## 数字

`107 ≠ 16`、`18 ≠ 16`、`4 ≠ 2`；重排 **8** 步；整机 `init →(23) 107 →(8) 18`（闭式 `31`）；
差异格（`delta16y` vs 抬号的 `delta16x`，旧状态 116 格 × 5 字母）实测 **5** = `107` × 5 字母。
-/

import PvsNP.SavitchDepthEntrySeam
import PvsNP.SavitchDepthScan
import PvsNP.SavitchFrameDepth

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace PvsNP
namespace SavitchRewriteSeg

open SavitchStackTM SavitchRealTM SavitchBackMerge SavitchDepthBranch SavitchDepthScan
  SavitchDepthEntrySeam SavitchFrameDepth SavitchMachineK0 SavitchCounterAudit

/-! ## §1 扩状态机 `Fin 124`：抬号 + 8 个重排态 -/

/-- 新状态空间：`116 + 8`（第 30/31 相各 4 个进位：写相 `116..119`、回相 `120..123`）。 -/
abbrev Qy : Type := Fin 124

/-- 旧 `Fin 116` 状态抬进 `Fin 124`（只抬状态号）。 -/
def upQy (q : Fin 116) : Fin 124 := ⟨q.val, by have := q.isLt; omega⟩

theorem upQy_val (q : Fin 116) : (upQy q).val = q.val := rfl

theorem upQy_inj {a b : Fin 116} (h : upQy a = upQy b) : a = b :=
  Fin.ext (congrArg (fun q : Fin 124 => q.val) h)

/-- δ 三元组抬号（字母 / 方向不动）。 -/
def liftTriple (r : Fin 116 × Alph × Dir) : Fin 124 × Alph × Dir :=
  (upQy r.1, r.2.1, r.2.2)

/-- 构型抬号（只有状态抬，带面不动）。 -/
def liftCfgY (c : Cfg (Fin 116) Alph) : Cfg (Fin 124) Alph :=
  ⟨upQy c.state, c.left, c.head, c.right⟩

def y107 : Qy := ⟨107, by norm_num⟩
def y117 : Qy := ⟨117, by norm_num⟩
def y118 : Qy := ⟨118, by norm_num⟩
def y119 : Qy := ⟨119, by norm_num⟩
def y120 : Qy := ⟨120, by norm_num⟩
def y121 : Qy := ⟨121, by norm_num⟩
def y122 : Qy := ⟨122, by norm_num⟩
def y123 : Qy := ⟨123, by norm_num⟩
def y18 : Qy := ⟨18, by norm_num⟩

/-! ## §2 `delta16y`：`107` 走重排段，其余逐字 `delta16x` -/

/-- **`delta16y`**：`107` → 写第 1 位（`z0`）+ 右移；`117..119` 写余下 3 位；
`120..123` 左回；末步落 `18`。旧状态（`≠ 107`、`< 116`）逐字 `delta16x` 抬号；
`≥ 116` 的新相只有上面 8 条边，其余（`116`）恒等。 -/
def delta16y (s : Qy) (g : Alph) : Qy × Alph × Dir :=
  if s.val = 107 then (y117, symOf SG.z0, Dir.right)
  else if h : s.val < 116 then liftTriple (delta16x ⟨s.val, h⟩ g)
  else if s.val = 117 then (y118, symOf SG.z0, Dir.right)
  else if s.val = 118 then (y119, symOf SG.z0, Dir.right)
  else if s.val = 119 then (y120, symOf SG.z0, Dir.right)
  else if s.val = 120 then (y121, g, Dir.left)
  else if s.val = 121 then (y122, g, Dir.left)
  else if s.val = 122 then (y123, g, Dir.left)
  else if s.val = 123 then (y18, g, Dir.left)
  else (s, g, Dir.stay)

/-- 接缝真机：起/停/拒 = `realTM16x` 抬号，只换 `δ`。 -/
def realTM16y : TM Qy Alph where
  start := upQy realTM16x.start
  accept := upQy realTM16x.accept
  reject := upQy realTM16x.reject
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := delta16y

/-- 重排段入口边：`107` → `117`，写 `z0`、右移。 -/
theorem delta16y_y107 (g : Alph) :
    delta16y y107 g = (y117, symOf SG.z0, Dir.right) := by
  unfold delta16y
  rw [ite_eq_left (by decide : y107.val = 107)]

/-- 写相第 2–4 位：`117` / `118` / `119` 都写 `z0`、右移。 -/
theorem delta16y_y117 (g : Alph) :
    delta16y y117 g = (y118, symOf SG.z0, Dir.right) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y117.val = 107),
    dite_eq_right (by decide : ¬ y117.val < 116), ite_eq_left (by decide : y117.val = 117)]

theorem delta16y_y118 (g : Alph) :
    delta16y y118 g = (y119, symOf SG.z0, Dir.right) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y118.val = 107),
    dite_eq_right (by decide : ¬ y118.val < 116),
    ite_eq_right (by decide : ¬ y118.val = 117), ite_eq_left (by decide : y118.val = 118)]

theorem delta16y_y119 (g : Alph) :
    delta16y y119 g = (y120, symOf SG.z0, Dir.right) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y119.val = 107),
    dite_eq_right (by decide : ¬ y119.val < 116),
    ite_eq_right (by decide : ¬ y119.val = 117),
    ite_eq_right (by decide : ¬ y119.val = 118), ite_eq_left (by decide : y119.val = 119)]

/-- 回相：`120 / 121 / 122` 左移（字母原样），`123` 左移并落 `18`。 -/
theorem delta16y_y120 (g : Alph) : delta16y y120 g = (y121, g, Dir.left) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y120.val = 107),
    dite_eq_right (by decide : ¬ y120.val < 116),
    ite_eq_right (by decide : ¬ y120.val = 117),
    ite_eq_right (by decide : ¬ y120.val = 118),
    ite_eq_right (by decide : ¬ y120.val = 119), ite_eq_left (by decide : y120.val = 120)]

theorem delta16y_y121 (g : Alph) : delta16y y121 g = (y122, g, Dir.left) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y121.val = 107),
    dite_eq_right (by decide : ¬ y121.val < 116),
    ite_eq_right (by decide : ¬ y121.val = 117),
    ite_eq_right (by decide : ¬ y121.val = 118),
    ite_eq_right (by decide : ¬ y121.val = 119),
    ite_eq_right (by decide : ¬ y121.val = 120), ite_eq_left (by decide : y121.val = 121)]

theorem delta16y_y122 (g : Alph) : delta16y y122 g = (y123, g, Dir.left) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y122.val = 107),
    dite_eq_right (by decide : ¬ y122.val < 116),
    ite_eq_right (by decide : ¬ y122.val = 117),
    ite_eq_right (by decide : ¬ y122.val = 118),
    ite_eq_right (by decide : ¬ y122.val = 119),
    ite_eq_right (by decide : ¬ y122.val = 120),
    ite_eq_right (by decide : ¬ y122.val = 121), ite_eq_left (by decide : y122.val = 122)]

theorem delta16y_y123 (g : Alph) : delta16y y123 g = (y18, g, Dir.left) := by
  unfold delta16y
  rw [ite_eq_right (by decide : ¬ y123.val = 107),
    dite_eq_right (by decide : ¬ y123.val < 116),
    ite_eq_right (by decide : ¬ y123.val = 117),
    ite_eq_right (by decide : ¬ y123.val = 118),
    ite_eq_right (by decide : ¬ y123.val = 119),
    ite_eq_right (by decide : ¬ y123.val = 120),
    ite_eq_right (by decide : ¬ y123.val = 121),
    ite_eq_right (by decide : ¬ y123.val = 122), ite_eq_left (by decide : y123.val = 123)]

/-- **旧边不变（验收 1 `delta16y_elsewhere`）**：旧状态里非 `107` 的格
`delta16y = delta16x`（抬号，三元组逐字）。 -/
theorem delta16y_elsewhere (s : Fin 116) (h : s.val ≠ 107) (g : Alph) :
    delta16y (upQy s) g = liftTriple (delta16x s g) := by
  have hne : ¬ (upQy s).val = 107 := by rw [upQy_val]; exact h
  have hlt : (upQy s).val < 116 := by rw [upQy_val]; exact s.isLt
  unfold delta16y
  rw [ite_eq_right hne, dite_eq_left hlt]
  have hs : (⟨(upQy s).val, hlt⟩ : Fin 116) = s := Fin.ext rfl
  rw [hs]

/-- **差异格数（实测）**：`delta16y` vs 抬号 `delta16x`，旧 116 格 × 5 字母 = **5**。 -/
def diffCountY : ℕ :=
  (((Finset.univ : Finset (Fin 116)) ×ˢ (Finset.univ : Finset Alph)).filter
    (fun p => delta16y (upQy p.1) p.2 ≠ liftTriple (delta16x p.1 p.2))).card

theorem diffCountY_eq : diffCountY = 5 := by decide

theorem diffCountY_ne : diffCountY ≠ 0 := by rw [diffCountY_eq]; norm_num

/-! ## §3 8 步重排（逐字段） -/

/-- 重排段入口（= L13s 的 `lapExit` 抬号）：`107, [3,3,2], blankA, []`。 -/
def lapExitY : Cfg Qy Alph := ⟨y107, [3, 3, 2], blankA, []⟩

/-- 重排落点：`18, [3,3,2], z0, [z0,z0,z0,blankA]`。 -/
def scanEntryY : Cfg Qy Alph :=
  ⟨y18, [3, 3, 2], symOf SG.z0, [symOf SG.z0, symOf SG.z0, symOf SG.z0, blankA]⟩

/-- **验收 2 主**：`lapExit` 跑 8 步 = 重排落点（`decide` 逐格算）。 -/
theorem run8_lapExit : realTM16y.run 8 lapExitY = scanEntryY := by decide

/-- **验收 2（逐字段，∃ 步数版）**：状态 `18`、左带原样、头 `z0`、右带 = 3 位 `z0` + 段尾。 -/
theorem rewrite_to_scan_entry :
    ∃ n, (realTM16y.run n lapExitY).state.val = 18 ∧
      (realTM16y.run n lapExitY).left = [3, 3, 2] ∧
      (realTM16y.run n lapExitY).head = symOf SG.z0 ∧
      (realTM16y.run n lapExitY).right = [symOf SG.z0, symOf SG.z0, symOf SG.z0, blankA] := by
  refine ⟨8, ?_⟩
  rw [run8_lapExit]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **带面 = `cField 4 0`（头 + 右带拼起来正好是 field ++ 段尾）**。 -/
theorem entry_tape_is_cField :
    (realTM16y.run 8 lapExitY).head :: (realTM16y.run 8 lapExitY).right
      = (cField 4 0).map symOf ++ [blankA] := by
  rw [run8_lapExit]
  decide

/-- 带面喂给扫描相（`st110` 起）就落 `depthBr` 的 `z0` 变体：接口对得上。 -/
theorem entry_tape_feeds_scan :
    scanRun st110 ((realTM16y.run 8 lapExitY).head :: (realTM16y.run 8 lapExitY).right)
      = depthBrOf SG.z0 := by
  rw [entry_tape_is_cField]
  decide

/-- 宽度由源码定：本机 `n = 4` 的 `c` 字段就是 `W 4 = 4` 位。 -/
theorem width_is_W4 : W 4 = 4 := SavitchDepthScan.W4_eq

/-! ## §4 整机（验收 3）：`init →(23) 107 →(8) 18` -/

/-- 入口 + 圈体 23 步（与 L13s 的 `run_23x` 同一路径，`107` 只在末步出现）。 -/
theorem run_23y : realTM16y.run 23 (realTM16y.init [false]) = lapExitY := by decide

/-- **闭式 31 步**：`init → 23 → 重排 8 → 18`。 -/
theorem run_31y : realTM16y.run 31 (realTM16y.init [false]) = scanEntryY := by
  rw [show (31 : ℕ) = 23 + 8 from rfl, TM.run_add, run_23y, run8_lapExit]

/-- **验收 3**：`∃ N`（闭式 `31`），整机落 `18`、头 `z0`、右带 = field 余位 + 段尾。 -/
theorem init_to_scan_entry :
    ∃ N, (realTM16y.run N (realTM16y.init [false])).state.val = 18 ∧
      (realTM16y.run N (realTM16y.init [false])).head = symOf SG.z0 ∧
      (realTM16y.run N (realTM16y.init [false])).right
        = [symOf SG.z0, symOf SG.z0, symOf SG.z0, blankA] := by
  refine ⟨31, ?_⟩
  rw [run_31y]
  exact ⟨rfl, rfl, rfl⟩

/-! ## §5 数字（`#eval` + 定理） -/

#eval (107 : ℕ)
#eval (16 : ℕ)
#eval (18 : ℕ)
#eval W 4
#eval (realTM16y.run 8 lapExitY).state.val
#eval (realTM16y.run 8 lapExitY).left
#eval (realTM16y.run 8 lapExitY).head
#eval (realTM16y.run 8 lapExitY).right
#eval diffCountY
#eval (realTM16y.run 23 (realTM16y.init [false])).state.val
#eval (realTM16y.run 31 (realTM16y.init [false])).state.val

/-- 重排 8 步，落 `18`；`18 ≠ 16`（不是旧出口 `descend bl`）。 -/
theorem rewrite_steps_eight :
    (realTM16y.run 8 lapExitY).state.val = 18 ∧ (18 : ℕ) ≠ 16 :=
  ⟨rfl, by norm_num⟩

/-- `107 ≠ 16`：重排段不是旧的一步边。 -/
theorem word_107_ne_16 : (107 : ℕ) ≠ 16 := by norm_num

/-- `4 ≠ 2`：`blankA` 不是 `z0`（这是重排要补的那一格，现已落到 `z0`）。 -/
theorem word_4_ne_2 : (4 : ℕ) ≠ 2 := by norm_num

/-! ## §6 公理自检 -/

#print axioms delta16y_y107
#print axioms delta16y_y117
#print axioms delta16y_y118
#print axioms delta16y_y119
#print axioms delta16y_y120
#print axioms delta16y_y121
#print axioms delta16y_y122
#print axioms delta16y_y123
#print axioms delta16y_elsewhere
#print axioms diffCountY_eq
#print axioms run8_lapExit
#print axioms rewrite_to_scan_entry
#print axioms entry_tape_is_cField
#print axioms entry_tape_feeds_scan
#print axioms width_is_W4
#print axioms run_23y
#print axioms run_31y
#print axioms init_to_scan_entry
#print axioms rewrite_steps_eight
#print axioms word_107_ne_16
#print axioms word_4_ne_2

end SavitchRewriteSeg
end PvsNP
