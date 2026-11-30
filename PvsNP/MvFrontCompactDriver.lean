/-
# L253 · `compactDriver`：让 `compactTM` 跨轮的外层驱动机

本文件**不改任何已存在 `.lean`**（只新增本文件 + NOTES_L253.md）。

## 为什么需要它（NOTES_L247 §3 缺口 2）

`compactTM` 的 `reject = accept = ⟨done,none³⟩`：`done` 是**终态**，一经进入就被
`TM.run_of_halted` 钉死 ⇒ **单个 `TM.run` 跨不了两轮**。这不是缺证明，是缺**机器**。

## 设计选择（两条路，选的是第 2 条的「同类型」变体）

1. `seq` 串接：不行 —— `seq` 遇到 halt 就停，跨不过 `done`。
2. **统一状态类型的新机，把 `done` 改成非终态**：本文件取这条。具体做法：
   - 状态类型**仍是 `CSt`**（复用相位与延迟线，`Cfg CSt Γ` 的相等性因此仍良类型）；
   - `accept = reject = ⟨done, none,none,some true⟩`（一个**不可达**的哨兵态）；
   - `δ` 在相位 `done` 上**不停机**：读头格空白 → 转哨兵（停机）；否则 → 回 `pre`
     （`drv_next_halt` / `drv_next_go`）。
   - 于是「一轮 = `pre ▸ up0 ▸ up ▸ back ▸ scan ▸ done ▸ next`」全在**同一台机**里，
     `TM.run_add` 可以直接串，跨轮不需要任何 `Halted` 包装。
   - `pre..scan` 五相的 `δ` 与 `compactTM` **逐字相同**，所以单步语义与
     `MvFrontCompact` 的同名引理形状一致（仍需重证：停机判据变了，`done` 不再是终态）。

## 几何（相对 L247 的关键推广）

L247 的 `round_row_run` 只对**无尾随空白**的行成立（`up_run` 要求右带全非空白）。
跨轮时一轮的出口**一定带 4 个尾随空白**（`d :: S ++ none⁴`），第二轮的 `up`
必然在空白处停 —— 所以本文件的单轮引理**带一个任意尾随段 `P`**：

```
入口  ⟨pre, [], a, b :: c :: d :: (T.reverse ++ none :: P)⟩      （行 = a b c d T.reverse）
出口  ⟨next, [], d, T.reverse ++ none⁴ ++ P⟩                     （整行左移 3 格）
```

`T = []` 时退化成 4 格行（出口 `d :: none⁴ ++ P`）；`T = y :: T'` 时与
`round_row_run` 的 cons 分支同构，`T.reverse ++ none⁴` 正好是下一轮的入口形状。

交付（本文件、机检、零 sorry）：
1. 机器 `compactDriver`（状态类型 `CSt`、`done` 非终态、哨兵终态）；
2. 逐相位单步语义 + 非哨兵不停机 `drv_not_halted`；
3. `up` 相**带尾随空白**的 `run` 闭式 `up_run`；
4. `scan_go`（与 L241 同形，`r` 任意）；
5. **`drv_round`**（单轮：`2|T|+11` 步到 `next`，出口带形已钉死）；
6. **`drv_round_full`**（`next` 一步回 `pre` —— 一轮闭合，可迭代）；
7. 步数账 `drv_round_cost`。

诚实口径（见 NOTES_L253.md §3）：**`m` 轮归纳 `driver_run` 未写**（时间到），
给出的是「一轮闭合」的完整机器与语义；归纳的形状已在 NOTES §4 写死。
-/

import PvsNP.MvFrontCompactRun

namespace PvsNP
namespace MvFrontCompact

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
set_option linter.unusedVariables false

/-! ## 1. 驱动机 `compactDriver` -/

/-- 哨兵终态（不可达的停机标记；延迟线非空 ⇒ 与任何可达态都不同）。 -/
def sentinel : CSt := ⟨CPh.done, none, none, some true⟩

/-- **外层驱动机**：与 `compactTM` 同状态类型，`done` 相位不再停机，
而是「判剩余行」：读头格空白 → 哨兵停机；否则 → 回 `pre` 继续下一轮。 -/
def compactDriver : TM CSt (Option Bool) where
  start := ⟨CPh.pre, none, none, none⟩
  accept := sentinel
  reject := sentinel
  blank := none
  inp := fun b => some b
  δ := fun st g =>
    match st.ph with
    | CPh.pre => (⟨CPh.up0, none, none, none⟩, none, Dir.stay)
    | CPh.up0 => (⟨CPh.up, st.d0, st.d1, st.d2⟩, g, Dir.right)
    | CPh.up =>
        if g = none then (⟨CPh.back, st.d0, st.d1, st.d2⟩, g, Dir.stay)
        else (⟨CPh.up, st.d0, st.d1, st.d2⟩, g, Dir.right)
    | CPh.back => (⟨CPh.scan, st.d0, st.d1, st.d2⟩, g, Dir.left)
    | CPh.scan =>
        if g = none then (⟨CPh.done, none, none, none⟩, st.d2, Dir.stay)
        else (⟨CPh.scan, g, st.d0, st.d1⟩, st.d2, Dir.left)
    | CPh.done =>
        if g = none then (sentinel, g, Dir.stay)
        else (⟨CPh.pre, none, none, none⟩, g, Dir.stay)

/-! ## 2. 逐相位单步语义 -/

/-- 除哨兵外不停机。 -/
theorem drv_not_halted (ph : CPh) (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (g : Option Bool) (R : List (Option Bool))
    (h : (⟨ph, d0, d1, d2⟩ : CSt) ≠ sentinel) :
    ¬ compactDriver.halted ⟨⟨ph, d0, d1, d2⟩, L, g, R⟩ := by
  rintro (h1 | h1)
  · exact h (h1 : _ = sentinel)
  · exact h (h1 : _ = sentinel)

/-- `pre` 一步：写界标，转 `up0`。 -/
theorem drv_pre (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g : Option Bool)
    (R : List (Option Bool)) :
    compactDriver.step ⟨⟨CPh.pre, d0, d1, d2⟩, L, g, R⟩
      = ⟨⟨CPh.up0, none, none, none⟩, L, none, R⟩ := by
  have hnh := drv_not_halted CPh.pre d0 d1 d2 L g R (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.pre, d0, d1, d2⟩ g
      = (⟨CPh.up0, none, none, none⟩, none, Dir.stay) := by simp [compactDriver]
  rw [hδ]; rfl

/-- `up0` 一步：右移一格，转 `up`。 -/
theorem drv_up0 (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) :
    compactDriver.step ⟨⟨CPh.up0, d0, d1, d2⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPh.up, d0, d1, d2⟩, g :: L, g₁, R⟩ := by
  have hnh := drv_not_halted CPh.up0 d0 d1 d2 L g (g₁ :: R) (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.up0, d0, d1, d2⟩ g
      = (⟨CPh.up, d0, d1, d2⟩, g, Dir.right) := by simp [compactDriver]
  rw [hδ]; rfl

/-- `up` 一步（当前格非空白）：右移。 -/
theorem drv_up_right (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (g g₁ : Option Bool)
    (R : List (Option Bool)) (hg : g ≠ none) :
    compactDriver.step ⟨⟨CPh.up, d0, d1, d2⟩, L, g, g₁ :: R⟩
      = ⟨⟨CPh.up, d0, d1, d2⟩, g :: L, g₁, R⟩ := by
  have hnh := drv_not_halted CPh.up d0 d1 d2 L g (g₁ :: R) (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.up, d0, d1, d2⟩ g
      = (⟨CPh.up, d0, d1, d2⟩, g, Dir.right) := by simp [compactDriver, hg]
  rw [hδ]; rfl

/-- `up` 一步（当前格空白）：原地转 `back`。 -/
theorem drv_up_stop (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    compactDriver.step ⟨⟨CPh.up, d0, d1, d2⟩, L, none, R⟩
      = ⟨⟨CPh.back, d0, d1, d2⟩, L, none, R⟩ := by
  have hnh := drv_not_halted CPh.up d0 d1 d2 L none R (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.up, d0, d1, d2⟩ none
      = (⟨CPh.back, d0, d1, d2⟩, none, Dir.stay) := by simp [compactDriver]
  rw [hδ]; rfl

/-- `back` 一步：左移一格，转 `scan`。 -/
theorem drv_back (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (g : Option Bool) (R : List (Option Bool)) :
    compactDriver.step ⟨⟨CPh.back, d0, d1, d2⟩, b :: L, g, R⟩
      = ⟨⟨CPh.scan, d0, d1, d2⟩, L, b, g :: R⟩ := by
  have hnh := drv_not_halted CPh.back d0 d1 d2 (b :: L) g R (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.back, d0, d1, d2⟩ g
      = (⟨CPh.scan, d0, d1, d2⟩, g, Dir.left) := by simp [compactDriver]
  rw [hδ]; rfl

/-- `scan` 一步（非界标）：写 `d2`，左移，延迟线推入 `g`。 -/
theorem drv_scan_right (d0 d1 d2 : Option Bool) (L : List (Option Bool)) (b : Option Bool)
    (R : List (Option Bool)) (g : Option Bool) (hg : g ≠ none) :
    compactDriver.step ⟨⟨CPh.scan, d0, d1, d2⟩, b :: L, g, R⟩
      = ⟨⟨CPh.scan, g, d0, d1⟩, L, b, d2 :: R⟩ := by
  have hnh := drv_not_halted CPh.scan d0 d1 d2 (b :: L) g R (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.scan, d0, d1, d2⟩ g
      = (⟨CPh.scan, g, d0, d1⟩, d2, Dir.left) := by simp [compactDriver, hg]
  rw [hδ]; rfl

/-- `scan` 收尾（界标）：写 `d2`，清延迟线，转 `done`（**不停机**）。 -/
theorem drv_scan_stop (d0 d1 d2 : Option Bool) (L : List (Option Bool))
    (R : List (Option Bool)) :
    compactDriver.step ⟨⟨CPh.scan, d0, d1, d2⟩, L, none, R⟩
      = ⟨⟨CPh.done, none, none, none⟩, L, d2, R⟩ := by
  have hnh := drv_not_halted CPh.scan d0 d1 d2 L none R (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ ⟨CPh.scan, d0, d1, d2⟩ none
      = (⟨CPh.done, none, none, none⟩, d2, Dir.stay) := by simp [compactDriver]
  rw [hδ]; rfl

/-! ## 3. `done` 相 = 外层判据（本卡的核心新东西） -/

/-- **`next` 步（剩余行非空）**：回 `pre`，读头不动、不写带。 -/
theorem drv_next_go (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (hg : g ≠ none) :
    compactDriver.step ⟨⟨CPh.done, none, none, none⟩, L, g, R⟩
      = ⟨⟨CPh.pre, none, none, none⟩, L, g, R⟩ := by
  have hnh := drv_not_halted CPh.done none none none L g R (by simp [sentinel])
  rw [TM.step, if_neg hnh]
  have hδ : compactDriver.δ (⟨CPh.done, none, none, none⟩ : CSt) g
      = (⟨CPh.pre, none, none, none⟩, g, Dir.stay) := by
    simp [compactDriver, hg]
  rw [hδ]; rfl

/-- **`next` 步（剩余行空 = 读头格空白）**：进哨兵终态。 -/
theorem drv_next_halt (L : List (Option Bool)) (R : List (Option Bool)) :
    compactDriver.step ⟨⟨CPh.done, none, none, none⟩, L, none, R⟩
      = ⟨sentinel, L, none, R⟩ := by
  have hδ : compactDriver.δ (⟨CPh.done, none, none, none⟩ : CSt) none
      = (sentinel, none, Dir.stay) := by simp [compactDriver, sentinel]
  -- 非停机（`done`+空延迟线 ≠ 哨兵）
  have hnh : ¬ compactDriver.halted ⟨⟨CPh.done, none, none, none⟩, L, none, R⟩ :=
    drv_not_halted CPh.done none none none L none R (by simp [sentinel])
  rw [TM.step, if_neg hnh, hδ]; rfl

/-! ## 4. `up` 相带尾随空白（跨轮必需的一般化） -/

/-- `up` 相在**非空白段** `R` 上前进、停在第一个空白处；空白之后是任意 `P`。
（L241 `up_run` 的 `P = []` 特例；跨轮时一轮出口必带空白，故必须一般化。） -/
theorem drv_up (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool))
    (P : List (Option Bool)) (hg : g ≠ none) (hR : ∀ x ∈ R, x ≠ none) :
    compactDriver.run (R.length + 1) ⟨⟨CPh.up, none, none, none⟩, L, g, R ++ none :: P⟩
      = ⟨⟨CPh.up, none, none, none⟩, R.reverse ++ (g :: L), none, P⟩ := by
  induction R generalizing L g with
  | nil =>
      rw [show ([] : List (Option Bool)).length + 1 = 1 from rfl]
      rw [show ([] ++ none :: P : List (Option Bool)) = none :: P from rfl]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [drv_up_right none none none L g none P hg]
      rfl
  | cons g₁ R' ih =>
      rw [show (g₁ :: R').length + 1 = (R'.length + 1) + 1 from by simp, TM.run]
      simp only [List.cons_append]
      rw [drv_up_right none none none L g g₁ (R' ++ none :: P) hg]
      rw [ih (L := g :: L) (g := g₁) (hR g₁ (by simp))
            (fun x hx => hR x (List.mem_cons_of_mem g₁ hx))]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 5. `scan_go`（驱动机版；`r` 任意） -/

/-- `scan` 相 `run` 闭式：`|A|+2` 步走完向左扫，出口 `done`（延迟线清空）。 -/
theorem drv_scan (A : List (Option Bool)) (g : Option Bool) (d0 d1 d2 : Option Bool)
    (r : List (Option Bool)) (hg : g ≠ none) (hA : ∀ x ∈ A, x ≠ none) :
    compactDriver.run (A.length + 2) ⟨⟨CPh.scan, d0, d1, d2⟩, A ++ [none], g, r⟩
      = ⟨⟨CPh.done, none, none, none⟩, [], scanHead A g d0 d1 d2,
          scanRight A g d0 d1 d2 r⟩ := by
  induction A generalizing g d0 d1 d2 r with
  | nil =>
      rw [show ([].length + 2) = 1 + 1 from rfl, TM.run]
      rw [show ([] : List (Option Bool)) ++ [none] = none :: [] from rfl]
      rw [drv_scan_right d0 d1 d2 [] none r g hg]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [drv_scan_stop g d0 d1 [] (d2 :: r)]
      rfl
  | cons a A' ih =>
      rw [show (a :: A').length + 2 = (A'.length + 2) + 1 from by simp, TM.run]
      rw [show (a :: A') ++ [none] = a :: (A' ++ [none]) from rfl]
      rw [drv_scan_right d0 d1 d2 (A' ++ [none]) a r g hg]
      rw [ih (g := a) (d0 := g) (d1 := d0) (d2 := d1) (r := d2 :: r)
            (hA a (by simp)) (fun x hx => hA x (List.mem_cons_of_mem a hx))]
      rfl

/-! ## 6. 单轮：`pre ▸ up0 ▸ up ▸ back ▸ scan ▸ done` -/

/-- `pre` + `up0` 两步：写界标并进 `up` 相。 -/
theorem drv_pre_up0 (x y : Option Bool) (R : List (Option Bool)) :
    compactDriver.run 2 ⟨⟨CPh.pre, none, none, none⟩, [], x, y :: R⟩
      = ⟨⟨CPh.up, none, none, none⟩, [none], y, R⟩ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run]
  rw [drv_pre none none none [] x (y :: R)]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [drv_up0 none none none [] none y R]
  rfl

/-- **单轮 `run` 闭式（驱动机版，带尾随段 `P`）**：
入口行 `a::b::c::d::T.reverse`（全非空白）后跟一个空白再跟任意 `P`；
`2|T|+11` 步后：相位 `next`（**不停机**）、左带空、读头回行首、
行首格 = `d`（第 4 格）、右带 = `T.reverse ++ none⁴ ++ P`（整行左移 3 格、尾补 4 空）。 -/
theorem drv_round (a b c d : Option Bool) (T P : List (Option Bool))
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none)
    (hT : ∀ z ∈ T, z ≠ none) :
    compactDriver.run (2 * T.length + 11)
        ⟨⟨CPh.pre, none, none, none⟩, [], a, b :: c :: d :: (T.reverse ++ none :: P)⟩
      = ⟨⟨CPh.done, none, none, none⟩, [], d, T.reverse ++ none :: none :: none :: none :: P⟩ := by
  have r1 : ∀ c : Cfg CSt (Option Bool), compactDriver.run 1 c = compactDriver.step c :=
    fun c => rfl
  cases T with
  | nil =>
      -- 行 = a::b::c::d，共 10 步 = 2 + 2 + 1 + 1 + 4
      simp only [List.reverse_nil, List.nil_append]
      rw [show 2 * ([] : List (Option Bool)).length + 11 = 2 + (3 + (1 + (1 + 4))) from rfl]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [r1, r1]
      rw [drv_pre_up0 a b (c :: d :: (none :: P))]
      rw [show (c :: d :: (none :: P) : List (Option Bool)) = (c :: d :: []) ++ none :: P
            from rfl]
      rw [show (3 : ℕ) = (c :: d :: ([] : List (Option Bool))).length + 1 from rfl]
      rw [drv_up [none] b (c :: d :: []) P hb (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hc
            · exact hd)]
      rw [show (c :: d :: ([] : List (Option Bool))).reverse ++ (b :: [none])
            = d :: (c :: (b :: [none])) from rfl]
      rw [drv_up_stop none none none (d :: c :: b :: [none]) P]
      rw [drv_back none none none (c :: b :: [none]) d none P]
      rw [show (c :: b :: [none] : List (Option Bool)) = (c :: b :: []) ++ [none] from rfl]
      rw [show (4 : ℕ) = (c :: b :: ([] : List (Option Bool))).length + 2 from rfl]
      rw [drv_scan (c :: b :: []) d none none none (none :: P) hd (by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hc
            · exact hb)]
      simp [scanHead, scanRight]
  | cons y Y' =>
      have hYhead : y ≠ none := hT y (by simp)
      rw [show 2 * (y :: Y').length + 11 = 2 + ((Y'.length + 4) + (1 + (1 + (Y'.length + 5))))
            from by simp; omega]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [r1, r1]
      rw [drv_pre_up0 a b (c :: d :: ((y :: Y').reverse ++ none :: P))]
      rw [show (c :: d :: ((y :: Y').reverse ++ none :: P) : List (Option Bool))
            = (c :: d :: (y :: Y').reverse) ++ none :: P from rfl]
      have hnb2 : ∀ z ∈ (c :: d :: (y :: Y').reverse), z ≠ none := by
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz'
        · exact hc
        · exact hd
        · exact hT z (by simpa [List.mem_reverse, or_comm] using hz')
      rw [show Y'.length + 4 = (c :: d :: (y :: Y').reverse).length + 1 from by simp]
      rw [drv_up [none] b (c :: d :: (y :: Y').reverse) P hb hnb2]
      rw [show (c :: d :: (y :: Y').reverse).reverse ++ (b :: [none])
            = y :: (Y' ++ [d, c, b, none]) from by
            rw [show (c :: d :: (y :: Y').reverse).reverse
                  = (y :: Y') ++ [d, c] from by
                  simp [List.reverse_cons, List.reverse_append, List.append_assoc]]
            simp [List.append_assoc]]
      rw [drv_up_stop none none none (y :: (Y' ++ [d, c, b, none])) P]
      rw [drv_back none none none (Y' ++ [d, c, b, none]) y none P]
      have hA : ∀ x ∈ (Y' ++ [d, c, b]), x ≠ none := by
        intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx' | rfl | rfl | rfl
        · exact hT x (by simp [hx'])
        · exact hd
        · exact hc
        · exact hb
      rw [show (Y' ++ [d, c, b, none] : List (Option Bool)) = (Y' ++ [d, c, b]) ++ [none]
            from by simp [List.append_assoc]]
      rw [show Y'.length + 5 = (Y' ++ [d, c, b]).length + 2 from by simp]
      rw [drv_scan (Y' ++ [d, c, b]) y none none none (none :: P) hYhead hA]
      rw [scanHead_tail3 Y' d c b y none none none]
      rw [scanRight_tail3 Y' d c b y none none none (none :: P)]
      simp [List.reverse_cons, List.append_assoc]

/-! ## 7. 一轮闭合：`done ▸ next` 回到 `pre`（可迭代） -/

/-- **一轮闭合**（本卡的关键交付）：`drv_round` 后再走 1 步 `next`，
相位回 `pre`、读头在新行首、右带 = `T.reverse ++ none⁴ ++ P`。
⇒ `2|T|+12` 步构成一个**可迭代**的周期。 -/
theorem drv_round_full (a b c d : Option Bool) (T P : List (Option Bool))
    (ha : a ≠ none) (hb : b ≠ none) (hc : c ≠ none) (hd : d ≠ none)
    (hT : ∀ z ∈ T, z ≠ none) :
    compactDriver.run (2 * T.length + 12)
        ⟨⟨CPh.pre, none, none, none⟩, [], a, b :: c :: d :: (T.reverse ++ none :: P)⟩
      = ⟨⟨CPh.pre, none, none, none⟩, [], d,
          T.reverse ++ none :: none :: none :: none :: P⟩ := by
  rw [show 2 * T.length + 12 = (2 * T.length + 11) + 1 from rfl, TM.run_add]
  rw [drv_round a b c d T P ha hb hc hd hT]
  rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
  rw [drv_next_go [] d _ hd]
  rfl

/-! ## 8. 步数账 -/

/-- 一轮 `2|T|+12 ≤ 2(|T|+6)²`。 -/
theorem drv_round_cost (n : ℕ) : 2 * n + 12 ≤ 2 * (n + 6) ^ 2 := by
  nlinarith [Nat.zero_le n]

end MvFrontCompact
end PvsNP

#print axioms PvsNP.MvFrontCompact.drv_not_halted
#print axioms PvsNP.MvFrontCompact.drv_up
#print axioms PvsNP.MvFrontCompact.drv_scan
#print axioms PvsNP.MvFrontCompact.drv_round
#print axioms PvsNP.MvFrontCompact.drv_round_full
#print axioms PvsNP.MvFrontCompact.drv_round_cost
