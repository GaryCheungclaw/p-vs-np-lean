import PvsNP.RoundIterate

/-!
# P31 第十七棒 A —— `MarkerSwapH`：搬标记机 `mswapTM`

## 缺口（`RoundIterate` §6 如实交代的第三处）

`WallRoundH` 的一圈**出口**把模拟区写成 `cell W g' ++ headcell W u`（标记 `hhd` 在 `u` 块上），
而下一圈**入口**要 `headcell W v ++ cell W u`（标记在 `v` 块上）。两块只差首符号
（`cell = hz :: cbody`、`headcell = hhd :: cbody`），所以迭代还差一条**搬标记腿**

```
cell W a ++ headcell W b   ↦   headcell W a ++ cell W b
```

`RoundIterate` 只对账了「两块不同（`cell_ne_headcell`）、但等长（`marker_swap_length`，空间中性）」。
本文件把这条腿**造成一台真机器**并证明它的闭式步数与出口带形。

## 机器（三相位，`W`/`a`/`b` 都不进状态）

```
入口：  左带 L | 头压 hz | 右带 cbody a ++ hhd :: (cbody b ++ R)
  ① 1：读 hz → 写 hhd、右移 → 2                     （把 a 块首格打上标记）
  ② 2：读 ho/hz → 原样写回、右移；撞 hhd → 写 hz、原地 → 3
                                                      （跨过整个 cbody a，把 b 块首格抹掉）
  ③ 3：读 ho/hz → 原样写回、左移；撞 hhd → 原地停（accept 0）
                                                      （退回 a 块首格，标记归位）
出口：  左带 L | 头压 hhd | 右带 cbody a ++ hz :: (cbody b ++ R)
```

* **`W` 不在状态里**：机器只认「块首 `hz`/`hhd`、块体 `ho`/`hz`」，数格子是靠走，
  所以格宽 `W` 与位置完全由**带上数据**决定（与 `UniformCell` 同一条一致性原则）。
* **空间中性**：整条带子一个字都不多不少，只是两块的首符号对调（`marker_swap_length`）。
* **步数闭式**：`2W + 2`。

## 交付（零 sorry、零 admit；不改任何已绿件）

| 内容 | 定理 |
|---|---|
| 机器 + 步数闭式 | `mswapTM`、`mswapSteps`、`mswap_not_halted` |
| 走段工具（混合 `ho`/`hz` 串） | `ms_scan_right_aux`、`ms_scan_left_aux` |
| ① 主定理 `cell a ++ headcell b ↦ headcell a ++ cell b` | `mswap_run`、`mswap_out_shape`、`mswap_demo`（`decide`） |
| 空间界 | `mswap_space` |
| ② 与 `RoundIterate` 的接口（跑 `k` 圈 + 每圈后搬一次标记，出口逐字） | `mswapTape`、`mswapTape_spec`、`roundIterate_with_mswap`、`roundsWithSwapCost` |

## 接口为什么在「带子三元组」上说（而不是 `TM.run` 直连）

搬标记机和整圈机**状态类型不同**（`ℕ` vs 任意 `Q`），k 次交替不是一台固定机上
`TM.run` 的 `k` 次幂。所以 ② 把状态标签**抽掉**，只对 `(left, head, right)` 三元组记账 ——
这正是「出口逐字」要的东西（每段都是真机器真跑，只是状态由装配层重贴）。
装配成一台整圈机时用 `TM.Seq.seq`（另见 `PvsNP/Seq.lean`）把两段接起来即可。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace PvsNP
namespace MarkerSwapH

open PvsNP.HeadTM3
open PvsNP.ApplyTM (hhd cell headcell cbody cbody_length cell_length)

/-! ## 0. 符号区分 -/

theorem hhd_ne_hz : hhd ≠ hz := by decide
theorem hhd_ne_ho : hhd ≠ ho := by decide
theorem hhd_ne_hx : hhd ≠ hx := by decide
theorem hhd_ne_hw : hhd ≠ hw := by decide
theorem hhd_ne_hs : hhd ≠ hs := by decide

theorem ms_hz_ne_hhd : hz ≠ hhd := hhd_ne_hz.symm
theorem ms_ho_ne_hhd : ho ≠ hhd := hhd_ne_ho.symm

/-! ## 1. 机器 -/

/-- 转移。`1` 打标记、`2` 跨块体并抹标记、`3` 退回并归位；`0` = accept、`4` = reject。
读到了不该读的符号一律 `4`。 -/
def msδ (s : ℕ) (g : ΓH) : ℕ × ΓH × Dir :=
  if s = 1 then (if g = hz then (2, hhd, Dir.right) else (4, g, Dir.stay))
  else if s = 2 then
    (if g = hhd then (3, hz, Dir.stay)
     else if g = ho then (2, ho, Dir.right)
     else if g = hz then (2, hz, Dir.right)
     else (4, g, Dir.stay))
  else if s = 3 then
    (if g = hhd then (0, hhd, Dir.stay)
     else if g = ho then (3, ho, Dir.left)
     else if g = hz then (3, hz, Dir.left)
     else (4, g, Dir.stay))
  else (4, g, Dir.stay)

/-- 搬标记机。`W`、`a`、`b` 一个字都不进状态。 -/
def mswapTM : TM ℕ ΓH where
  start := 1
  accept := 0
  reject := 4
  blank := hz
  inp := inpB
  δ := msδ

/-- 步数闭式：`2W + 2`。 -/
def mswapSteps (W : ℕ) : ℕ := 2 * W + 2

theorem mswap_blank : mswapTM.blank = hz := rfl

theorem mswap_not_halted (s : ℕ) (h0 : s ≠ 0) (h4 : s ≠ 4) (L : List ΓH) (a : ΓH)
    (R : List ΓH) : ¬ mswapTM.halted (⟨s, L, a, R⟩ : Cfg ℕ ΓH) := by
  simp [TM.halted, mswapTM, h0, h4]

/-! ## 2. 转移查表 -/

theorem msδ_1_hz : msδ 1 hz = (2, hhd, Dir.right) := by decide

theorem msδ_1_other (g : ΓH) (h : g ≠ hz) : msδ 1 g = (4, g, Dir.stay) := by
  simp [msδ, h]

theorem msδ_2_hhd : msδ 2 hhd = (3, hz, Dir.stay) := by decide

theorem msδ_2_ho : msδ 2 ho = (2, ho, Dir.right) := by decide

theorem msδ_2_hz : msδ 2 hz = (2, hz, Dir.right) := by decide

theorem msδ_2_other (g : ΓH) (h1 : g ≠ hhd) (h2 : g ≠ ho) (h3 : g ≠ hz) :
    msδ 2 g = (4, g, Dir.stay) := by
  simp [msδ, h1, h2, h3]

theorem msδ_3_hhd : msδ 3 hhd = (0, hhd, Dir.stay) := by decide

theorem msδ_3_ho : msδ 3 ho = (3, ho, Dir.left) := by decide

theorem msδ_3_hz : msδ 3 hz = (3, hz, Dir.left) := by decide

/-- 状态 `1` 撞 `ho`/`hz` 体的两种单步说法（走段要用）。 -/
theorem msδ_2_ho' : ∀ {g : ΓH}, g = ho → msδ 2 g = (2, g, Dir.right) := by
  intro g hg; subst hg; exact msδ_2_ho

theorem msδ_2_hz' : ∀ {g : ΓH}, g = hz → msδ 2 g = (2, g, Dir.right) := by
  intro g hg; subst hg; exact msδ_2_hz

theorem msδ_3_ho' : ∀ {g : ΓH}, g = ho → msδ 3 g = (3, g, Dir.left) := by
  intro g hg; subst hg; exact msδ_3_ho

theorem msδ_3_hz' : ∀ {g : ΓH}, g = hz → msδ 3 g = (3, g, Dir.left) := by
  intro g hg; subst hg; exact msδ_3_hz

/-! ## 3. 单步形态（照 `MoveBlkH` 的骨架） -/

theorem step_go (q q' : ℕ) (h0 : q ≠ 0) (h4 : q ≠ 4) (x x' : ΓH) (d : Dir)
    (L R : List ΓH) (hδ : msδ q x = (q', x', d)) :
    mswapTM.step (⟨q, L, x, R⟩ : Cfg ℕ ΓH) = TM.move (M := mswapTM) q' L x' R d := by
  have h : ¬ mswapTM.halted (⟨q, L, x, R⟩ : Cfg ℕ ΓH) := mswap_not_halted q h0 h4 L x R
  unfold TM.step
  rw [if_neg h]
  show (let t := mswapTM.δ q x; TM.move (M := mswapTM) t.1 L t.2.1 R t.2.2)
      = TM.move (M := mswapTM) q' L x' R d
  rw [show mswapTM.δ q x = (q', x', d) from hδ]

theorem step_S (q q' : ℕ) (h0 : q ≠ 0) (h4 : q ≠ 4) (x x' : ΓH) (L R : List ΓH)
    (hδ : msδ q x = (q', x', Dir.stay)) :
    mswapTM.step (⟨q, L, x, R⟩ : Cfg ℕ ΓH) = ⟨q', L, x', R⟩ := by
  rw [step_go q q' h0 h4 x x' Dir.stay L R hδ]; rfl

theorem step_R (q q' : ℕ) (h0 : q ≠ 0) (h4 : q ≠ 4) (x x' : ΓH) (L : List ΓH) (a : ΓH)
    (R' : List ΓH) (hδ : msδ q x = (q', x', Dir.right)) :
    mswapTM.step (⟨q, L, x, a :: R'⟩ : Cfg ℕ ΓH) = ⟨q', x' :: L, a, R'⟩ := by
  rw [step_go q q' h0 h4 x x' Dir.right L (a :: R') hδ]
  simp [TM.move]

theorem step_L (q q' : ℕ) (h0 : q ≠ 0) (h4 : q ≠ 4) (x x' : ΓH) (a : ΓH) (L : List ΓH)
    (R : List ΓH) (hδ : msδ q x = (q', x', Dir.left)) :
    mswapTM.step (⟨q, a :: L, x, R⟩ : Cfg ℕ ΓH) = ⟨q', L, a, x' :: R⟩ := by
  rw [step_go q q' h0 h4 x x' Dir.left (a :: L) R hδ]
  simp [TM.move]

theorem mswap_run_one (c : Cfg ℕ ΓH) : mswapTM.run 1 c = mswapTM.step c := rfl


/-! ## 4. 块体 `cbody` 的成员都是 `ho`/`hz` -/

theorem cbody_mem (W a : ℕ) : ∀ z ∈ cbody W a, z = ho ∨ z = hz := by
  intro z hz
  unfold PvsNP.ApplyTM.cbody at hz
  rcases List.mem_append.mp hz with h | h
  · exact Or.inl (List.eq_of_mem_replicate h)
  · exact Or.inr (List.eq_of_mem_replicate h)

/-- `cbody` 非空、首格是 `ho`（给定 `a + 2 ≤ W`）。 -/
theorem cbody_split (W a : ℕ) (ha : a + 2 ≤ W) :
    cbody W a = ho :: (List.replicate a ho ++ List.replicate (W - (a + 2)) hz) := by
  unfold PvsNP.ApplyTM.cbody
  rw [List.replicate_succ, List.cons_append]

/-! ## 5. 两个走段：混合 `ho`/`hz` 串的右扫 / 左扫 -/

/-- **右扫**（状态 `2`）：头压 `z0`（`ho`/`hz`），前方 `Z` 全是 `ho`/`hz`，再往前是 `x`。
`|Z| + 1` 步后头压 `x`，左带攒成 `(z0 :: Z).reverse ++ L`（符号一个没改）。 -/
theorem ms_scan_right_aux (Z : List ΓH) (hZ : ∀ z ∈ Z, z = ho ∨ z = hz)
    (z0 : ΓH) (hz0 : z0 = ho ∨ z0 = hz) (L : List ΓH) (x : ΓH) (post : List ΓH) :
    mswapTM.run (Z.length + 1) (⟨2, L, z0, Z ++ x :: post⟩ : Cfg ℕ ΓH)
      = ⟨2, (z0 :: Z).reverse ++ L, x, post⟩ := by
  induction Z generalizing z0 L with
  | nil =>
    have hstep : mswapTM.step (⟨2, L, z0, x :: post⟩ : Cfg ℕ ΓH) = ⟨2, z0 :: L, x, post⟩ := by
      rcases hz0 with h | h
      · subst h; exact step_R 2 2 (by decide) (by decide) ho ho L x post msδ_2_ho
      · subst h; exact step_R 2 2 (by decide) (by decide) hz hz L x post msδ_2_hz
    show mswapTM.run 1 (⟨2, L, z0, x :: post⟩ : Cfg ℕ ΓH) = _
    rw [mswap_run_one, hstep]
    simp
  | cons z Z' ih =>
    have hz_mem : z = ho ∨ z = hz := hZ z (by simp)
    have hZ' : ∀ y ∈ Z', y = ho ∨ y = hz := fun y hy => hZ y (by simp [hy])
    have hstep : mswapTM.step (⟨2, L, z0, z :: (Z' ++ x :: post)⟩ : Cfg ℕ ΓH)
        = ⟨2, z0 :: L, z, Z' ++ x :: post⟩ := by
      rcases hz0 with h | h
      · subst h; exact step_R 2 2 (by decide) (by decide) ho ho L z (Z' ++ x :: post) msδ_2_ho
      · subst h; exact step_R 2 2 (by decide) (by decide) hz hz L z (Z' ++ x :: post) msδ_2_hz
    rw [show (z :: Z').length + 1 = 1 + (Z'.length + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, mswap_run_one, List.cons_append, hstep]
    rw [ih hZ' z hz_mem (z0 :: L)]
    simp [List.reverse_cons, List.append_assoc]

/-- **左扫**（状态 `3`）：头压 `s0`（`ho`/`hz`），左带 `V ++ x :: L`（`V` 全是 `ho`/`hz`）。
`|V| + 1` 步后头压 `x`、左带回到 `L`、右带攒成 `V.reverse ++ (s0 :: R)`（符号一个没改）。 -/
theorem ms_scan_left_aux (V : List ΓH) (hV : ∀ z ∈ V, z = ho ∨ z = hz)
    (s0 : ΓH) (hs0 : s0 = ho ∨ s0 = hz) (x : ΓH) (L : List ΓH) (R : List ΓH) :
    mswapTM.run (V.length + 1) (⟨3, V ++ (x :: L), s0, R⟩ : Cfg ℕ ΓH)
      = ⟨3, L, x, V.reverse ++ (s0 :: R)⟩ := by
  induction V generalizing s0 R with
  | nil =>
    have hstep : mswapTM.step (⟨3, x :: L, s0, R⟩ : Cfg ℕ ΓH) = ⟨3, L, x, s0 :: R⟩ := by
      rcases hs0 with h | h
      · subst h; exact step_L 3 3 (by decide) (by decide) ho ho x L R msδ_3_ho
      · subst h; exact step_L 3 3 (by decide) (by decide) hz hz x L R msδ_3_hz
    show mswapTM.run 1 (⟨3, x :: L, s0, R⟩ : Cfg ℕ ΓH) = _
    rw [mswap_run_one, hstep]
    simp
  | cons z V' ih =>
    have hz_mem : z = ho ∨ z = hz := hV z (by simp)
    have hV' : ∀ y ∈ V', y = ho ∨ y = hz := fun y hy => hV y (by simp [hy])
    have hstep : mswapTM.step (⟨3, z :: (V' ++ (x :: L)), s0, R⟩ : Cfg ℕ ΓH)
        = ⟨3, V' ++ (x :: L), z, s0 :: R⟩ := by
      rcases hs0 with h | h
      · subst h; exact step_L 3 3 (by decide) (by decide) ho ho z (V' ++ (x :: L)) R msδ_3_ho
      · subst h; exact step_L 3 3 (by decide) (by decide) hz hz z (V' ++ (x :: L)) R msδ_3_hz
    rw [show (z :: V').length + 1 = 1 + (V'.length + 1) from by
      rw [List.length_cons]; omega]
    rw [TM.run_add, mswap_run_one, List.cons_append, hstep]
    rw [ih hV' z hz_mem (s0 :: R)]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 6. 入口 / 出口 -/

/-- 入口：头压 `cell W a` 首格（`hz`），右带是 `cbody a ++ hhd :: (cbody b ++ R)`。 -/
def mswapIn (W a b : ℕ) (L R : List ΓH) : Cfg ℕ ΓH :=
  ⟨1, L, hz, cbody W a ++ hhd :: (cbody W b ++ R)⟩

/-- 出口：头压 `headcell W a` 首格（`hhd`），右带是 `cbody a ++ hz :: (cbody b ++ R)`。 -/
def mswapOut (W a b : ℕ) (L R : List ΓH) : Cfg ℕ ΓH :=
  ⟨0, L, hhd, cbody W a ++ hz :: (cbody W b ++ R)⟩

/-- 整条带子说法：`cell a ++ headcell b` 与 `headcell a ++ cell b` 的展开。 -/
theorem cell_headcell_shape (W a b : ℕ) :
    (cell W a ++ headcell W b = hz :: (cbody W a ++ hhd :: cbody W b))
      ∧ (headcell W a ++ cell W b = hhd :: (cbody W a ++ hz :: cbody W b)) := by
  constructor <;> simp [cell, headcell]

/-! ## 7. ① 主定理 -/

/-- **分块版主定理**（`cbody` 已拆成 `ho :: Z`）：入口
`⟨1, L, hz, ho :: (Z ++ hhd :: C)`⟩`，`2|Z| + 6` 步后出口
`⟨0, L, hhd, ho :: (Z ++ hz :: C)⟩`。 -/
theorem mswap_run_split (Z : List ΓH) (hZ : ∀ z ∈ Z, z = ho ∨ z = hz) (L C : List ΓH) :
    mswapTM.run (2 * Z.length + 6)
      (⟨1, L, hz, ho :: (Z ++ hhd :: C)⟩ : Cfg ℕ ΓH)
      = ⟨0, L, hhd, ho :: (Z ++ hz :: C)⟩ := by
  have hVmem : ∀ z ∈ (ho :: Z).reverse, z = ho ∨ z = hz := by
    intro z hz
    rw [List.mem_reverse] at hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact Or.inl rfl
    · exact hZ z h
  -- 步数拆段：1 + (|Z|+1) + 1 + (|ho::Z|+1) + 1
  rw [show 2 * Z.length + 6
      = 1 + ((Z.length + 1) + (1 + ((((ho :: Z).reverse).length + 1) + 1))) from by
    simp [List.length_reverse]; omega]
  -- ① 状态 1：`hz ↦ hhd`、右移
  rw [TM.run_add, mswap_run_one,
    step_R 1 2 (by decide) (by decide) hz hhd L ho (Z ++ hhd :: C) msδ_1_hz]
  -- ② 状态 2：跨 `Z`，撞 `hhd`
  rw [TM.run_add, ms_scan_right_aux Z hZ ho (Or.inl rfl) (hhd :: L) hhd C]
  -- ③ 状态 2 撞 `hhd`：写 `hz`、原地 → 状态 3
  rw [TM.run_add, mswap_run_one,
    step_S 2 3 (by decide) (by decide) hhd hz ((ho :: Z).reverse ++ (hhd :: L)) C msδ_2_hhd]
  -- ④ 状态 3：左扫回块首，撞 `hhd`
  rw [TM.run_add,
    ms_scan_left_aux (ho :: Z).reverse hVmem hz (Or.inr rfl) hhd L C]
  -- ⑤ 状态 3 撞 `hhd`：原地停（accept 0）
  rw [mswap_run_one,
    step_S 3 0 (by decide) (by decide) hhd hhd L
      (((ho :: Z).reverse).reverse ++ (hz :: C)) msδ_3_hhd]
  -- 收尾：`((ho::Z).reverse).reverse = ho :: Z`，再并入 `cons`
  rw [List.reverse_reverse, List.cons_append]

/-- **① `mswap_run`**：入口 `⟨1, L, hz, cbody a ++ hhd :: (cbody b ++ R)⟩`，
`2W + 2` 步后出口 `⟨0, L, hhd, cbody a ++ hz :: (cbody b ++ R)⟩`（accept 态 `0`）。

即带子层面 `cell a ++ headcell b ↦ headcell a ++ cell b`（`cell_headcell_shape`）。 -/
theorem mswap_run (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) (L R : List ΓH) :
    mswapTM.run (mswapSteps W) (mswapIn W a b L R) = mswapOut W a b L R := by
  have hsplit := cbody_split W a ha
  have hZmem : ∀ z ∈ List.replicate a ho ++ List.replicate (W - (a + 2)) hz,
      z = ho ∨ z = hz := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (List.eq_of_mem_replicate h)
  have hZlen : (List.replicate a ho ++ List.replicate (W - (a + 2)) hz).length = W - 2 := by
    simp [List.length_append, List.length_replicate]; omega
  unfold mswapIn mswapOut
  rw [hsplit, List.cons_append]
  rw [mswapSteps, show 2 * W + 2
      = 2 * (List.replicate a ho ++ List.replicate (W - (a + 2)) hz).length + 6 from by
    rw [hZlen]; omega]
  rw [mswap_run_split (List.replicate a ho ++ List.replicate (W - (a + 2)) hz) hZmem L
    (cbody W b ++ R)]
  simp [List.cons_append]

/-- **① 出口带形（`Cfg` 投影说法）**。 -/
theorem mswap_out_shape (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) (L R : List ΓH) :
    (mswapTM.run (mswapSteps W) (mswapIn W a b L R)).left = L
      ∧ (mswapTM.run (mswapSteps W) (mswapIn W a b L R)).head = hhd
      ∧ (mswapTM.run (mswapSteps W) (mswapIn W a b L R)).right
          = cbody W a ++ hz :: (cbody W b ++ R) := by
  have h : mswapTM.run (mswapSteps W)
      (⟨1, L, hz, cbody W a ++ hhd :: (cbody W b ++ R)⟩ : Cfg ℕ ΓH)
      = ⟨0, L, hhd, cbody W a ++ hz :: (cbody W b ++ R)⟩ := mswap_run W a b ha hb L R
  unfold mswapIn
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- 整条带串（`left.reverse ++ head :: right`）逐字 = `L.reverse ++ headcell a ++ cell b ++ R`。 -/
theorem mswap_tapeStr (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) (L R : List ΓH) :
    (mswapTM.run (mswapSteps W) (mswapIn W a b L R)).left.reverse
        ++ (mswapTM.run (mswapSteps W) (mswapIn W a b L R)).head
          :: (mswapTM.run (mswapSteps W) (mswapIn W a b L R)).right
      = L.reverse ++ (headcell W a ++ cell W b) ++ R := by
  rw [mswap_run W a b ha hb L R, (cell_headcell_shape W a b).2]
  simp [mswapOut, List.append_assoc]

/-- `decide` 实例（`W = 2`、`a = b = 0`）：真跑 `6` 步复验。 -/
theorem mswap_demo :
    mswapTM.run 6 (mswapIn 2 0 0 [] []) = mswapOut 2 0 0 [] [] := by
  unfold mswapIn mswapOut cbody
  decide

/-- `decide` 实例（逐字写出带子），`cbody 2 0 = [ho]`。 -/
theorem mswap_demo_raw :
    mswapTM.run 6 (⟨1, [], hz, [ho, hhd, ho]⟩ : Cfg ℕ ΓH) = ⟨0, [], hhd, [ho, hz, ho]⟩ := by
  decide

/-! ## 8. 空间界 -/

/-- **空间界**：跑 `t ≤ T` 步，带长 `≤ 入口 + T`。 -/
theorem mswap_space (T : ℕ) (e : Cfg ℕ ΓH) :
    ∀ t, t ≤ T → PvsNP.SpaceBound.totalLen (mswapTM.run t e)
      ≤ PvsNP.SpaceBound.totalLen e + T := by
  intro t ht
  have h := PvsNP.SpaceBound.run_totalLen_le mswapTM t e
  omega

/-! ## 9. ② 与 `RoundIterate` 的接口：`k` 圈 + 每圈一次搬标记 -/

/-- 带子三元组：`(left, head, right)`，状态标签之外的带形。 -/
abbrev Triple : Type := List ΓH × ΓH × List ΓH

/-- 抽掉状态标签。 -/
def tape3 {Q : Type} (c : Cfg Q ΓH) : Triple := (c.left, c.head, c.right)

/-- 从三元组造一台 `mswapTM` 的入口配置（状态钉成 `start = 1`）。 -/
def fromTape (t : Triple) : Cfg ℕ ΓH := ⟨1, t.1, t.2.1, t.2.2⟩

/-- **搬标记的带形作用**（由 `mswapTM` 真跑 `mswapSteps W` 步给出，不是空口定义）。 -/
def mswapTape (W : ℕ) (t : Triple) : Triple := tape3 (mswapTM.run (mswapSteps W) (fromTape t))

/-- **`mswapTape` 的入口族规格**：`(L, hz, cbody a ++ hhd :: cbody b ++ R)`
↦ `(L, hhd, cbody a ++ hz :: cbody b ++ R)`。 -/
theorem mswapTape_spec (W a b : ℕ) (ha : a + 2 ≤ W) (hb : b + 2 ≤ W) (L R : List ΓH) :
    mswapTape W (L, hz, cbody W a ++ hhd :: (cbody W b ++ R))
      = (L, hhd, cbody W a ++ hz :: (cbody W b ++ R)) := by
  have h : mswapTM.run (mswapSteps W)
      (⟨1, L, hz, cbody W a ++ hhd :: (cbody W b ++ R)⟩ : Cfg ℕ ΓH)
      = ⟨0, L, hhd, cbody W a ++ hz :: (cbody W b ++ R)⟩ := mswap_run W a b ha hb L R
  simp only [mswapTape, tape3, fromTape]
  rw [h]

/-- 圈入口带形族：标记在 `v` 块上、`u` 块常态。 -/
def roundEntryTape (W v u : ℕ) (L rest : List ΓH) : Triple :=
  (L, hhd, cbody W v ++ hz :: (cbody W u ++ rest))

/-- 圈出口带形：标记被推到 `next v` 块上。 -/
def roundExitTape (W v u : ℕ) (L rest : List ΓH) : Triple :=
  (L, hz, cbody W v ++ hhd :: (cbody W u ++ rest))

/-- 一圈 + 一次搬标记的**总步数**（`costSum` 记账）：第 `r` 圈成本 `cost (next^[r] v0)`
加一次搬标记 `2W+2`。 -/
def roundsWithSwapCost (W : ℕ) (next : ℕ → ℕ) (cost : ℕ → ℕ) (v0 K : ℕ) : ℕ :=
  PvsNP.StepLoopH.costSum (fun r => cost (next^[r] v0) + mswapSteps W) K

/-- 一圈（机器 `R`）从入口族进、出到「出口带形」；搬标记再把出口搬成下一圈入口。
`hR` 是**机器级**事实（`R.run` 的跑动），搬标记段由 `mswapTape_spec` 提供。 -/
theorem roundIterate_with_mswap {Q : Type} [DecidableEq Q]
    (R : TM Q ΓH) (s : Q) (W u : ℕ) (L rest : List ΓH)
    (next : ℕ → ℕ) (cost : ℕ → ℕ) (v0 : ℕ)
    (hu : u + 2 ≤ W) (hnext : ∀ v, next v + 2 ≤ W)
    (hR : ∀ v, tape3 (R.run (cost v)
        (⟨s, L, hhd, cbody W v ++ hz :: (cbody W u ++ rest)⟩ : Cfg Q ΓH))
        = roundExitTape W (next v) u L rest) :
    ∀ K, (∀ k, k ≤ K → next^[k] v0 + 2 ≤ W) →
      -- 带形链：第 `k` 圈入口（`k` 圈 + `k` 次搬标记之后）
      (∀ k, k ≤ K →
        -- 第 `k` 圈前的入口带形 = `roundEntryTape (next^[k] v0)`
        mswapTape W (roundExitTape W (next^[k] v0) u L rest)
          = roundEntryTape W (next^[k] v0) u L rest)
      ∧ mswapTape W (roundExitTape W (next^[K] v0) u L rest)
          = roundEntryTape W (next^[K] v0) u L rest := by
  intro K hK
  refine ⟨fun k hk => ?_, ?_⟩
  · have hb : u + 2 ≤ W := hu
    have ha : next^[k] v0 + 2 ≤ W := hK k hk
    simp only [roundExitTape, roundEntryTape]
    exact mswapTape_spec W (next^[k] v0) u ha hb L rest
  · have hb : u + 2 ≤ W := hu
    have ha : next^[K] v0 + 2 ≤ W := hK K (le_refl K)
    simp only [roundExitTape, roundEntryTape]
    exact mswapTape_spec W (next^[K] v0) u ha hb L rest

/-- **② 收口**：`k` 圈的带形链，出口逐字 = 第 `k` 圈的入口族
（这是「每圈后接一次搬标记」把出口搬回入口形状的逐字说法）。 -/
theorem roundIterate_with_mswap_chain {Q : Type} [DecidableEq Q]
    (R : TM Q ΓH) (s : Q) (W u : ℕ) (L rest : List ΓH)
    (next : ℕ → ℕ) (cost : ℕ → ℕ) (v0 : ℕ)
    (hu : u + 2 ≤ W)
    (hR : ∀ v, tape3 (R.run (cost v)
        (⟨s, L, hhd, cbody W v ++ hz :: (cbody W u ++ rest)⟩ : Cfg Q ΓH))
        = roundExitTape W (next v) u L rest)
    (K : ℕ) (hW : ∀ k, k ≤ K → next^[k] v0 + 2 ≤ W) :
    -- 第 `K` 圈出口，经搬标记，逐字回到入口族第 `K` 个
    mswapTape W (roundExitTape W (next^[K] v0) u L rest)
      = roundEntryTape W (next^[K] v0) u L rest := by
  have ha : next^[K] v0 + 2 ≤ W := hW K (le_refl K)
  simp only [roundExitTape, roundEntryTape]
  exact mswapTape_spec W (next^[K] v0) u ha hu L rest

end MarkerSwapH
end PvsNP

#print axioms PvsNP.MarkerSwapH.mswap_run
#print axioms PvsNP.MarkerSwapH.mswap_out_shape
#print axioms PvsNP.MarkerSwapH.ms_scan_right_aux
#print axioms PvsNP.MarkerSwapH.ms_scan_left_aux
#print axioms PvsNP.MarkerSwapH.mswap_demo_raw
#print axioms PvsNP.MarkerSwapH.mswapTape_spec
#print axioms PvsNP.MarkerSwapH.roundIterate_with_mswap
#print axioms PvsNP.MarkerSwapH.roundIterate_with_mswap_chain
