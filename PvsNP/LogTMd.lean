import PvsNP.PowCycle

/-!
# 对数机器（brick 4）：`1^n ↦ 1^(⌊log₂ n⌋ + 1)`

幂打印机要跑 `m = d * (log₂ n + 1)` 轮。`m` 得从 `n` 算出来，而这一步只要
**反复把 `1` 块折半、每折一次计数器加一**：折到空就是 `⌊log₂ n⌋ + 1` 次。
折半只用到「两两配对，删掉奇数位」，**不需要比较两个块的大小**，所以比「数出 log」便宜。

带子布局（从最左到最右）：

    K  #  W      即  `1^m ++ cH :: W`

- `K`：计数器 `1^m`。**向左生长**（在最左空白写一个 `1`），就不用搬动整块
- `#`：分隔符 `cH`
- `W`：工作块，每个格子是 `1`（活的）或 `X`（已被折掉）
- 读头从最右空白**向左**扫，所以 `left` 是自然顺序，跟 brick 3 一个套路

一轮的做法：

1. 状态 `1`（还没见到活格）／`2`（下一个活格留着）／`3`（下一个活格删掉）
   交替，把活格按「从右数：1 删、2 留、3 删…」标成 `X`，一直走到分隔符 `#`
2. 撞 `#` 时：状态 `1` 说明**这一轮没见到活格** → 收工（状态 `6`）；状态 `2`/`3`
   说明还有活格被折 → 计数器加一（状态 `4` → `5` 回到最右端 → 状态 `0`）
3. 状态 `6`：向右把 `W` 全写成空白，撞到最右空白就接受（状态 `7`）

活格数 `k ↦ ⌊k/2⌋`；折到 0 时共加了一 `⌊log₂ n⌋ + 1` 次。

状态：`0` 进扫描、`1` 未见到活格、`2` 留着、`3` 删掉、`4` 去计数器、
`5` 回最右端、`6` 清场、`7` 接受、`8` 拒绝。

判据：零报错、无 sorryAx。
-/

set_option linter.dupNamespace false

namespace PvsNP

/-- 状态集。 -/
-- 状态集：核心 9 个 + `d-1` 个「再写一个记号」的状态。
abbrev LogQd (d : ℕ) : Type := Fin (9 + d)

/-- 对数机器（`d` 记号版）：每折一次往计数器写 `d` 个 `1`。

状态 `d-1` 个额外的「再写一个记号」：`9, …, 7+d`；最后一个写完转回状态 `5`。 -/
def logTMd (d : ℕ) : TM (LogQd d) Γ₅ where
  start := ⟨0, by omega⟩
  accept := ⟨7, by omega⟩
  reject := ⟨8, by omega⟩
  blank := 0
  inp := fun b => if b then c1 else cX
  δ := fun q g =>
    if q.val = 0 then
      -- 进扫描：一律左移，转「还没见到活格」
      (⟨1, by omega⟩, g, Dir.left)
    else if q.val = 1 then
      -- 还没见到活格：第一个活格删掉（转「留着」）；撞 # 说明折空了 → 清场
      (if g = c1 then (⟨2, by omega⟩, cX, Dir.left)
       else if g = cH then (⟨6, by omega⟩, cH, Dir.right)
       else (⟨1, by omega⟩, g, Dir.left))
    else if q.val = 2 then
      -- 下一个活格留着（转「删掉」）；撞 # 说明这轮折过了 → 计数器加一
      (if g = c1 then (⟨3, by omega⟩, c1, Dir.left)
       else if g = cH then (⟨4, by omega⟩, cH, Dir.left)
       else (⟨2, by omega⟩, g, Dir.left))
    else if q.val = 3 then
      -- 下一个活格删掉（转「留着」）；撞 # 同上
      (if g = c1 then (⟨2, by omega⟩, cX, Dir.left)
       else if g = cH then (⟨4, by omega⟩, cH, Dir.left)
       else (⟨3, by omega⟩, g, Dir.left))
    else if q.val = 4 then
      -- 往左走到计数器最左端：`d = 1` 时写一个就回头；否则写一个后继续往左进「再写」链
      (if g = 0 then
         (if hd1 : d ≤ 1 then (⟨5, by omega⟩, c1, Dir.right)
          else (⟨9, by omega⟩, c1, Dir.left))
       else (⟨4, by omega⟩, g, Dir.left))
    else if q.val = 5 then
      -- 往右走回最右空白，回到状态 0
      (if g = 0 then (⟨0, by omega⟩, g, Dir.stay) else (⟨5, by omega⟩, g, Dir.right))
    else if q.val = 6 then
      -- 清场：把工作块写成空白，撞到最右空白就接受
      (if g = 0 then (⟨7, by omega⟩, g, Dir.stay) else (⟨6, by omega⟩, 0, Dir.right))
    else if h9 : 9 ≤ q.val ∧ q.val ≤ 7 + d then
      -- 「再写一个记号」链：最后一个是 `7+d`，写完回头进状态 5
      (if g = 0 then
         (if hq : q.val = 7 + d then (⟨5, by omega⟩, c1, Dir.right)
          else (⟨q.val + 1, by omega⟩, c1, Dir.left))
       else (q, g, Dir.left))
    else (q, g, Dir.stay)

namespace LogStepd

/-- 状态 `k`（`9 ≤ k ≤ 7+d`）不是停状态。 -/
theorem halted_extra {k : ℕ} (h9 : 9 ≤ k) (hkb : k ≤ 7 + d) {l : List Γ₅} {g : Γ₅}
    {r : List Γ₅} : ¬ (logTMd d).halted (Cfg.mk (Q := LogQd d) ⟨k, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd]; omega)


theorem halted_0 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨0, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

theorem halted_1 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨1, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

theorem halted_2 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨2, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

theorem halted_3 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨3, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

theorem halted_4 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨4, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

theorem halted_5 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨5, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

theorem halted_6 {l : List Γ₅} {g : Γ₅} {r : List Γ₅} :
    ¬ (logTMd d).halted (Cfg.mk ⟨6, by omega⟩ l g r) := by
  intro h
  unfold TM.halted at h
  rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by simp [logTMd])

/-- 状态 0：进扫描，左移。 -/
theorem step0 (l : List Γ₅) (g : Γ₅) (r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨0, by omega⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨1, by omega⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨1, by omega⟩ l' b (g :: r)) := by
  have hnh := halted_0 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 1、`1`：删掉（标 `X`）、左移，转「留着」。 -/
theorem step1_one (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨1, by omega⟩ l c1 r) =
      (match l with
        | [] => Cfg.mk ⟨2, by omega⟩ [] 0 (cX :: r)
        | b :: l' => Cfg.mk ⟨2, by omega⟩ l' b (cX :: r)) := by
  have hnh := halted_1 (d := d) (l := l) (g := c1) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 1、`H`：这一轮没见到活格 → 转清场、右移。 -/
theorem step1_H (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨1, by omega⟩ l cH r) =
      Cfg.mk ⟨6, by omega⟩ (cH :: l) (r.headD 0) r.tail := by
  have hnh := halted_1 (d := d) (l := l) (g := cH) (r := r)
  have hc1 : cH ≠ c1 := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hc1, TM.move]
  cases r <;> rfl

/-- 状态 1、其它（`X`／空白）：左移。 -/
theorem step1_other {g : Γ₅} (hg1 : g ≠ c1) (hgH : g ≠ cH) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨1, by omega⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨1, by omega⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨1, by omega⟩ l' b (g :: r)) := by
  have hnh := halted_1 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hg1, hgH, TM.move]
  cases l <;> rfl

/-- 状态 2、`1`：留着、左移，转「删掉」。 -/
theorem step2_one (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨2, by omega⟩ l c1 r) =
      (match l with
        | [] => Cfg.mk ⟨3, by omega⟩ [] 0 (c1 :: r)
        | b :: l' => Cfg.mk ⟨3, by omega⟩ l' b (c1 :: r)) := by
  have hnh := halted_2 (d := d) (l := l) (g := c1) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 2、`H`：这轮折过了 → 去计数器加一、左移。 -/
theorem step2_H (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨2, by omega⟩ l cH r) =
      (match l with
        | [] => Cfg.mk ⟨4, by omega⟩ [] 0 (cH :: r)
        | b :: l' => Cfg.mk ⟨4, by omega⟩ l' b (cH :: r)) := by
  have hnh := halted_2 (d := d) (l := l) (g := cH) (r := r)
  have hc1 : cH ≠ c1 := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hc1, TM.move]
  cases l <;> rfl

/-- 状态 2、其它（`X`／空白）：左移。 -/
theorem step2_other {g : Γ₅} (hg1 : g ≠ c1) (hgH : g ≠ cH) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨2, by omega⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨2, by omega⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨2, by omega⟩ l' b (g :: r)) := by
  have hnh := halted_2 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hg1, hgH, TM.move]
  cases l <;> rfl

/-- 状态 3、`1`：删掉、左移，转「留着」。 -/
theorem step3_one (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨3, by omega⟩ l c1 r) =
      (match l with
        | [] => Cfg.mk ⟨2, by omega⟩ [] 0 (cX :: r)
        | b :: l' => Cfg.mk ⟨2, by omega⟩ l' b (cX :: r)) := by
  have hnh := halted_3 (d := d) (l := l) (g := c1) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, TM.move]
  cases l <;> rfl

/-- 状态 3、`H`：同状态 2。 -/
theorem step3_H (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨3, by omega⟩ l cH r) =
      (match l with
        | [] => Cfg.mk ⟨4, by omega⟩ [] 0 (cH :: r)
        | b :: l' => Cfg.mk ⟨4, by omega⟩ l' b (cH :: r)) := by
  have hnh := halted_3 (d := d) (l := l) (g := cH) (r := r)
  have hc1 : cH ≠ c1 := by decide
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hc1, TM.move]
  cases l <;> rfl

/-- 状态 3、其它（`X`／空白）：左移。 -/
theorem step3_other {g : Γ₅} (hg1 : g ≠ c1) (hgH : g ≠ cH) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨3, by omega⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨3, by omega⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨3, by omega⟩ l' b (g :: r)) := by
  have hnh := halted_3 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hg1, hgH, TM.move]
  cases l <;> rfl

/-- 状态 4、空白、`d ≤ 1`：写一个 `1`、右移，转状态 5。 -/
theorem step4_blank_one {l r : List Γ₅} (hd : d ≤ 1) :
    (logTMd d).step (Cfg.mk ⟨4, by omega⟩ l 0 r) =
      Cfg.mk ⟨5, by omega⟩ (c1 :: l) (r.headD 0) r.tail := by
  have hnh := halted_4 (d := d) (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp only [logTMd, dif_pos hd, TM.move]
  cases r <;> rfl

/-- 状态 4、空白、`d ≥ 2`：写一个 `1`、左移，进「再写」链（状态 9）。 -/
theorem step4_blank_more {l r : List Γ₅} (hd : ¬ d ≤ 1) :
    (logTMd d).step (Cfg.mk ⟨4, by omega⟩ l 0 r) =
      (match l with
        | [] => Cfg.mk ⟨9, by omega⟩ [] 0 (c1 :: r)
        | b :: l' => Cfg.mk ⟨9, by omega⟩ l' b (c1 :: r)) := by
  have hnh := halted_4 (d := d) (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp only [logTMd, dif_neg hd, TM.move]
  cases l <;> rfl

/-- 「再写」链中间一格：状态 `9+j`，写一个 `1`、左移，进 `9+j+1`。 -/
theorem stepX_mid {j : ℕ} (hkb : 9 + j ≤ 7 + d) (hj : 9 + j ≠ 7 + d) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨9 + j, by omega⟩ l 0 r) =
      (match l with
        | [] => Cfg.mk ⟨9 + j + 1, by omega⟩ [] 0 (c1 :: r)
        | b :: l' => Cfg.mk ⟨9 + j + 1, by omega⟩ l' b (c1 :: r)) := by
  have hnh := halted_extra (d := d) (k := 9 + j) (by omega) hkb (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  have h0 : ¬ (9 + j = 0) := by omega
  have h1 : ¬ (9 + j = 1) := by omega
  have h2 : ¬ (9 + j = 2) := by omega
  have h3 : ¬ (9 + j = 3) := by omega
  have h4 : ¬ (9 + j = 4) := by omega
  have h5 : ¬ (9 + j = 5) := by omega
  have h6 : ¬ (9 + j = 6) := by omega
  have h8 : ¬ (9 + j = 8) := by omega
  have h7 : ¬ (9 + j = 7) := by omega
  simp only [logTMd, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    dif_pos (show 9 ≤ 9 + j ∧ 9 + j ≤ 7 + d by omega), dif_neg hj, TM.move]
  cases l <;> rfl

/-- 「再写」链最后一格（状态 `7+d`）：写一个 `1`、右移，转状态 5。 -/
theorem stepX_last {k : ℕ} (hk : k = 7 + d) (hd : 2 ≤ d) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨k, by omega⟩ l 0 r) =
      Cfg.mk ⟨5, by omega⟩ (c1 :: l) (r.headD 0) r.tail := by
  have hnh := halted_extra (d := d) (k := k) (by omega) (by omega) (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  have e0 : ¬ (7 + d = 0) := by omega
  have e1 : ¬ (7 + d = 1) := by omega
  have e2 : ¬ (7 + d = 2) := by omega
  have e3 : ¬ (7 + d = 3) := by omega
  have e4 : ¬ (7 + d = 4) := by omega
  have e5 : ¬ (7 + d = 5) := by omega
  have e6 : ¬ (7 + d = 6) := by omega
  have e7 : ¬ (7 + d = 7) := by omega
  have e8 : ¬ (7 + d = 8) := by omega
  subst hk
  simp only [logTMd, e0, e1, e2, e3, e4, e5, e6, e7, e8,
    dif_pos (show 9 ≤ 7 + d ∧ 7 + d ≤ 7 + d by omega), dif_pos rfl, TM.move]
  cases r <;> rfl

/-- 「再写」链非空白：左移，状态不变。 -/
theorem stepX_other {j : ℕ} {g : Γ₅} (hkb : 9 + j ≤ 7 + d) (hg0 : g ≠ 0) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨9 + j, by omega⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨9 + j, by omega⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨9 + j, by omega⟩ l' b (g :: r)) := by
  have hnh := halted_extra (d := d) (k := 9 + j) (by omega) hkb (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  have h0 : ¬ (9 + j = 0) := by omega
  have h1 : ¬ (9 + j = 1) := by omega
  have h2 : ¬ (9 + j = 2) := by omega
  have h3 : ¬ (9 + j = 3) := by omega
  have h4 : ¬ (9 + j = 4) := by omega
  have h5 : ¬ (9 + j = 5) := by omega
  have h6 : ¬ (9 + j = 6) := by omega
  have h8 : ¬ (9 + j = 8) := by omega
  have h7 : ¬ (9 + j = 7) := by omega
  simp only [logTMd, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    dif_pos (show 9 ≤ 9 + j ∧ 9 + j ≤ 7 + d by omega), hg0, TM.move]
  cases l <;> rfl

/-- 状态 4、其它：左移。 -/
theorem step4_other {g : Γ₅} (hg0 : g ≠ 0) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨4, by omega⟩ l g r) =
      (match l with
        | [] => Cfg.mk ⟨4, by omega⟩ [] 0 (g :: r)
        | b :: l' => Cfg.mk ⟨4, by omega⟩ l' b (g :: r)) := by
  have hnh := halted_4 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hg0, TM.move]
  cases l <;> rfl

/-- 状态 5、空白：回状态 0（准备下一轮）。 -/
theorem step5_blank (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨5, by omega⟩ l 0 r) = Cfg.mk ⟨0, by omega⟩ l 0 r := by
  have hnh := halted_5 (d := d) (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, TM.move]

/-- 状态 5、其它：右移。 -/
theorem step5_other {g : Γ₅} (hg0 : g ≠ 0) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨5, by omega⟩ l g r) =
      Cfg.mk ⟨5, by omega⟩ (g :: l) (r.headD 0) r.tail := by
  have hnh := halted_5 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hg0, TM.move]
  cases r <;> rfl

/-- 状态 6、空白：接受。 -/
theorem step6_blank (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨6, by omega⟩ l 0 r) = Cfg.mk ⟨7, by omega⟩ l 0 r := by
  have hnh := halted_6 (d := d) (l := l) (g := 0) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, TM.move]

/-- 状态 6、非空白：写成空白、右移。 -/
theorem step6_other {g : Γ₅} (hg0 : g ≠ 0) (l r : List Γ₅) :
    (logTMd d).step (Cfg.mk ⟨6, by omega⟩ l g r) =
      Cfg.mk ⟨6, by omega⟩ (0 :: l) (r.headD 0) r.tail := by
  have hnh := halted_6 (d := d) (l := l) (g := g) (r := r)
  rw [TM.step, ite_eq_right hnh]
  simp [logTMd, ↓reduceIte, hg0, TM.move]
  cases r <;> rfl

end LogStepd
end PvsNP
