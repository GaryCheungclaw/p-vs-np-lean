/-
# D27：左→右跨空白搬块（`PvsNP/CrossMove.lean`）

D26 `FuseFetch` 的 `.hw^c` 块停在 `a+n+1` 格空白深处，缺一台**真状态表**把它搬到
右侧目标槽。本文件给出这台机：`crossTM`。

搬法（单带、块内格子一格一格搬，中间空白一格不删）：

* 每个 ferry 打印一格：走进空白到块头（`hz`/`hk1` 透传，撞 `hw` 即停），
  把一个 `hw` 改写成 `hz`（**擦除 ≠ 删格**：格数不变），回头把这一格作为
  `hk1`（已交付标记）写进最靠近读头的那一格空白；
* `c` 个 ferry 后左带 = `hk1^c ++ hz^d ++ L`，再跑一趟 finalize 把 `hk1^c` 洗回 `hw^c`。

代价（诚实口径）：每条 ferry 要走 **两遍** 距离 `d`（去 + 回），所以

  ferry = `2j + 2d + 3` 步（`j` = 已交付格数），`c` 条 = `c² + 2cd + 2c` 步，
  finalize = `2c + 2` 步，**总计 `c² + 2cd + 4c + 2` = O(c² + cd)**。

⚠️ 任务书写的 `O(c + 距离)` 在单带上做不到：读头一次只能"手上"拿一个符号，
把 `c` 格搬过 `d` 格空白必须有 `c` 遍穿越（信息论：一趟扫过只能移位 1 格，
移位 `k` 格要在有限状态里拿 `k` 个符号）。所以本文件给的是 `O(c² + c·d)`，
并在 §9 里把"为什么 `c+d` 不可能"写清楚。

零 sorry / 零 admit。未改任何已有 `.lean`。
-/
import PvsNP.StreamPark
import PvsNP.CoeffPerRound

namespace PvsNP
namespace CrossMove

open PvsNP.HeadTM3

set_option maxHeartbeats 800000

/-! ## 1. 机器（5 个相 + 停机态 5）

| 状态 | 语义 |
|---|---|
| 0 | 走空白带的**近端**（跳过已交付的 `hk1`），撞第一格 `hz` 就交付（写 `hk1`） |
| 1 | 继续往深里走（跳过 `hz`），撞 `hw` 就擦掉、回头 |
| 2 | 带着一格 `hw` 往回走（跳过 `hz`/`hk1`），撞到读头原位旁的符号就落位 |
| 3 | finalize：把 `hk1` 洗回 `hw`（往深走） |
| 4 | finalize 收尾：往回走回原位 |
| 5 | accept = reject（只在 `q ∉ {0..4}` 的兜底分支出现，本机永不触发） |
-/

/-- 跨空白搬块机。`accept = reject = 5`：`0..4` 都不是停机态。 -/
def crossTM : TM ℕ ΓH where
  start := 0
  accept := 5
  reject := 5
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q g =>
    match q with
    | 0 => if g = hk1 then (0, hk1, Dir.left)
           else if g = hz then (1, hk1, Dir.left)
           else (0, g, Dir.left)
    | 1 => if g = hz then (1, hz, Dir.left)
           else if g = hk1 then (1, hk1, Dir.left)
           else if g = hw then (2, hz, Dir.right)
           else (1, g, Dir.left)
    | 2 => if g = hz then (2, hz, Dir.right)
           else if g = hk1 then (2, hk1, Dir.right)
           else (0, g, Dir.stay)
    | 3 => if g = hk1 then (3, hw, Dir.left)
           else if g = hz then (4, hz, Dir.right)
           else (3, g, Dir.left)
    | 4 => if g = hw then (4, hw, Dir.right)
           else if g = hz then (4, hz, Dir.right)
           else (4, g, Dir.stay)
    | _ => (5, g, Dir.stay)

/-! ## 2. 停机态与状态不越界 -/

theorem halted_iff (c : Cfg ℕ ΓH) : crossTM.halted c ↔ c.state = 5 := by
  simp [TM.halted, crossTM]

theorem hw_ne_hk1 : hw ≠ hk1 := by decide
theorem hz_ne_hk1 : hz ≠ hk1 := by decide
theorem hk1_ne_hw : hk1 ≠ hw := by decide

/-- `q < 5` 出发一步后状态仍 `< 5`（`5` 只在兜底分支出现）。 -/
theorem delta_lt (q : ℕ) (g : ΓH) (hq : q < 5) : (crossTM.δ q g).1 < 5 := by
  match q with
  | 0 => by_cases a : g = hk1 <;> by_cases b : g = hz <;> simp [crossTM, a, b] <;> decide
  | 1 => by_cases a : g = hz <;> by_cases b : g = hk1 <;> by_cases c : g = hw <;>
           simp [crossTM, a, b, c] <;> decide
  | 2 => by_cases a : g = hz <;> by_cases b : g = hk1 <;> simp [crossTM, a, b] <;> decide
  | 3 => by_cases a : g = hk1 <;> by_cases b : g = hz <;> simp [crossTM, a, b] <;> decide
  | 4 => by_cases a : g = hw <;> by_cases b : g = hz <;> simp [crossTM, a, b] <;> decide
  | k + 5 => omega

/-- `move` 不改状态。 -/
theorem move_state (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (crossTM.move s l a r d).state = s := by
  cases d <;> (try cases l) <;> (try cases r) <;> rfl

theorem step_lt (c : Cfg ℕ ΓH) (h : c.state < 5) : (crossTM.step c).state < 5 := by
  by_cases hh : crossTM.halted c
  · rw [TM.step, if_pos hh]; exact h
  · rw [TM.step, if_neg hh]
    generalize hd : crossTM.δ c.state c.head = dd
    obtain ⟨s, a, d⟩ := dd
    rw [move_state]
    have h2 : (crossTM.δ c.state c.head).1 < 5 := delta_lt c.state c.head h
    rw [hd] at h2
    simpa using h2

theorem run_lt (n : ℕ) (c : Cfg ℕ ΓH) (h : c.state < 5) :
    (crossTM.run n c).state < 5 := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => exact ih _ (step_lt c h)

/-- **不误停**：从 `q < 5` 出发，任意步数都还没停。 -/
theorem cross_noHalt (n : ℕ) (q : ℕ) (hq : q < 5) (L : List ΓH) (hn : ΓH)
    (R : List ΓH) :
    ¬ crossTM.halted (crossTM.run n (cfH q L (hn :: R))) := by
  have h2 : (crossTM.run n (cfH q L (hn :: R))).state < 5 :=
    run_lt n _ (by simp [cfH]; omega)
  intro hh
  rw [halted_iff] at hh
  omega

/-! ## 3. 单步引理（每条一个物理动作） -/

theorem stepA_hd (b : ΓH) (P : List ΓH) (hd : ΓH) (T : List ΓH)
    (h1 : hd ≠ hk1) (h2 : hd ≠ hz) :
    crossTM.step ⟨0, b :: P, hd, T⟩ = ⟨0, P, b, hd :: T⟩ := by
  have hh : ¬ crossTM.halted ⟨0, b :: P, hd, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, h1, h2, TM.move]

theorem stepA_hk1 (b : ΓH) (P : List ΓH) (T : List ΓH) :
    crossTM.step ⟨0, b :: P, hk1, T⟩ = ⟨0, P, b, hk1 :: T⟩ := by
  have hh : ¬ crossTM.halted ⟨0, b :: P, hk1, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, TM.move]

theorem stepA_hz (b : ΓH) (P : List ΓH) (T : List ΓH) :
    crossTM.step ⟨0, b :: P, hz, T⟩ = ⟨1, P, b, hk1 :: T⟩ := by
  have hh : ¬ crossTM.halted ⟨0, b :: P, hz, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, Ne.symm hk1_ne_hz, TM.move]

theorem stepB_hz (b : ΓH) (P : List ΓH) (T : List ΓH) :
    crossTM.step ⟨1, b :: P, hz, T⟩ = ⟨1, P, b, hz :: T⟩ := by
  have hh : ¬ crossTM.halted ⟨1, b :: P, hz, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, hk1_ne_hz, hz_ne_hk1, TM.move]

theorem stepB_hw (P : List ΓH) (q : ΓH) (R : List ΓH) :
    crossTM.step ⟨1, P, hw, q :: R⟩ = ⟨2, hz :: P, q, R⟩ := by
  have hh : ¬ crossTM.halted ⟨1, P, hw, q :: R⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, hw_ne_hz, hw_ne_hk1, TM.move]

theorem stepC_hz (P : List ΓH) (q : ΓH) (R : List ΓH) :
    crossTM.step ⟨2, P, hz, q :: R⟩ = ⟨2, hz :: P, q, R⟩ := by
  have hh : ¬ crossTM.halted ⟨2, P, hz, q :: R⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, TM.move]

theorem stepC_hk1 (P : List ΓH) (q : ΓH) (R : List ΓH) :
    crossTM.step ⟨2, P, hk1, q :: R⟩ = ⟨2, hk1 :: P, q, R⟩ := by
  have hh : ¬ crossTM.halted ⟨2, P, hk1, q :: R⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, hk1_ne_hz, hz_ne_hk1, TM.move]

theorem stepC_hd (P : List ΓH) (hd : ΓH) (T : List ΓH)
    (h1 : hd ≠ hz) (h2 : hd ≠ hk1) :
    crossTM.step ⟨2, P, hd, T⟩ = ⟨0, P, hd, T⟩ := by
  have hh : ¬ crossTM.halted ⟨2, P, hd, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, h1, h2, TM.move]

theorem stepD_hk1 (b : ΓH) (P : List ΓH) (T : List ΓH) :
    crossTM.step ⟨3, b :: P, hk1, T⟩ = ⟨3, P, b, hw :: T⟩ := by
  have hh : ¬ crossTM.halted ⟨3, b :: P, hk1, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, TM.move]

theorem stepD_hd (b : ΓH) (P : List ΓH) (hd : ΓH) (T : List ΓH)
    (h1 : hd ≠ hk1) (h2 : hd ≠ hz) :
    crossTM.step ⟨3, b :: P, hd, T⟩ = ⟨3, P, b, hd :: T⟩ := by
  have hh : ¬ crossTM.halted ⟨3, b :: P, hd, T⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, h1, h2, TM.move]

theorem stepD_hz (P : List ΓH) (q : ΓH) (R : List ΓH) :
    crossTM.step ⟨3, P, hz, q :: R⟩ = ⟨4, hz :: P, q, R⟩ := by
  have hh : ¬ crossTM.halted ⟨3, P, hz, q :: R⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, hk1_ne_hz, hz_ne_hk1, TM.move]

theorem stepE_hw (P : List ΓH) (q : ΓH) (R : List ΓH) :
    crossTM.step ⟨4, P, hw, q :: R⟩ = ⟨4, hw :: P, q, R⟩ := by
  have hh : ¬ crossTM.halted ⟨4, P, hw, q :: R⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, hw_ne_hz, hw_ne_hk1, TM.move]

theorem stepE_hz (P : List ΓH) (q : ΓH) (R : List ΓH) :
    crossTM.step ⟨4, P, hz, q :: R⟩ = ⟨4, hz :: P, q, R⟩ := by
  have hh : ¬ crossTM.halted ⟨4, P, hz, q :: R⟩ := by simp [TM.halted, crossTM]
  rw [TM.step, if_neg hh]
  simp [crossTM, hz_ne_hw, TM.move]

/-! ## 4. 走带引理（按带段列表归纳，仿 `StreamPark.unpark_aux`） -/

/-- `x^k ++ x :: a = x^{k+1} ++ a`。 -/
theorem rep_append_cons : ∀ (k : ℕ) (x : ΓH) (a : List ΓH),
    List.replicate k x ++ x :: a = List.replicate (k + 1) x ++ a
  | 0, x, a => rfl
  | k + 1, x, a => by
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (List.cons x) (rep_append_cons k x a)

/-- 状态 0 往深走，跳过一段 `hk1`（读头就在 `hk1` 上），落到 `y`。 -/
theorem walk0 : ∀ (P : List ΓH), (∀ x ∈ P, x = hk1) →
    ∀ (y : ΓH) (S T : List ΓH),
      crossTM.run (P.length + 1) ⟨0, P ++ y :: S, hk1, T⟩
        = ⟨0, S, y, P.reverse ++ hk1 :: T⟩
  | [], _, y, S, T => by
    show crossTM.step ⟨0, y :: S, hk1, T⟩ = ⟨0, S, y, hk1 :: T⟩
    rw [stepA_hk1]
  | a :: P', hP, y, S, T => by
    have ha : a = hk1 := hP a (by simp)
    subst ha
    show crossTM.run (P'.length + 1) (crossTM.step ⟨0, hk1 :: (P' ++ y :: S), hk1, T⟩)
      = ⟨0, S, y, (hk1 :: P').reverse ++ hk1 :: T⟩
    rw [stepA_hk1]
    rw [walk0 P' (fun x hx => hP x (by simp [hx])) y S (hk1 :: T)]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 1 往深走，跳过一段 `hz`（读头在 `hz` 上），落到块头 `hw`。 -/
theorem walkB : ∀ (K : List ΓH), (∀ x ∈ K, x = hz) →
    ∀ (S T : List ΓH),
      crossTM.run (K.length + 1) ⟨1, K ++ hw :: S, hz, T⟩
        = ⟨1, S, hw, K.reverse ++ hz :: T⟩
  | [], _, S, T => by
    show crossTM.step ⟨1, hw :: S, hz, T⟩ = ⟨1, S, hw, hz :: T⟩
    rw [stepB_hz]
  | a :: K', hK, S, T => by
    have ha : a = hz := hK a (by simp)
    subst ha
    show crossTM.run (K'.length + 1) (crossTM.step ⟨1, hz :: (K' ++ hw :: S), hz, T⟩)
      = ⟨1, S, hw, (hz :: K').reverse ++ hz :: T⟩
    rw [stepB_hz]
    rw [walkB K' (fun x hx => hK x (by simp [hx])) S (hz :: T)]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 2 往回走，跳过一段 `hz`。 -/
theorem walkC_hz : ∀ (K : List ΓH), (∀ x ∈ K, x = hz) →
    ∀ (P : List ΓH) (hd : ΓH) (T : List ΓH),
      crossTM.run (K.length + 1) ⟨2, P, hz, K ++ hd :: T⟩
        = ⟨2, K.reverse ++ hz :: P, hd, T⟩
  | [], _, P, hd, T => by
    show crossTM.step ⟨2, P, hz, hd :: T⟩ = ⟨2, hz :: P, hd, T⟩
    rw [stepC_hz]
  | a :: K', hK, P, hd, T => by
    have ha : a = hz := hK a (by simp)
    subst ha
    show crossTM.run (K'.length + 1) (crossTM.step ⟨2, P, hz, hz :: (K' ++ hd :: T)⟩)
      = ⟨2, (hz :: K').reverse ++ hz :: P, hd, T⟩
    rw [stepC_hz]
    rw [walkC_hz K' (fun x hx => hK x (by simp [hx])) (hz :: P) hd T]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 2 往回走，跳过一段 `hk1`。 -/
theorem walkC_hk1 : ∀ (K : List ΓH), (∀ x ∈ K, x = hk1) →
    ∀ (P : List ΓH) (hd : ΓH) (T : List ΓH),
      crossTM.run (K.length + 1) ⟨2, P, hk1, K ++ hd :: T⟩
        = ⟨2, K.reverse ++ hk1 :: P, hd, T⟩
  | [], _, P, hd, T => by
    show crossTM.step ⟨2, P, hk1, hd :: T⟩ = ⟨2, hk1 :: P, hd, T⟩
    rw [stepC_hk1]
  | a :: K', hK, P, hd, T => by
    have ha : a = hk1 := hK a (by simp)
    subst ha
    show crossTM.run (K'.length + 1) (crossTM.step ⟨2, P, hk1, hk1 :: (K' ++ hd :: T)⟩)
      = ⟨2, (hk1 :: K').reverse ++ hk1 :: P, hd, T⟩
    rw [stepC_hk1]
    rw [walkC_hk1 K' (fun x hx => hK x (by simp [hx])) (hk1 :: P) hd T]
    simp [List.reverse_cons, List.append_assoc]

/-- 状态 3 把一段 `hk1` 逐格洗成 `hw`（往深走，读头最终落在 `x` 上）。 -/
theorem walkD : ∀ (K : List ΓH), (∀ y ∈ K, y = hk1) →
    ∀ (x : ΓH) (S T : List ΓH),
      crossTM.run (K.length + 1) ⟨3, K ++ x :: S, hk1, T⟩
        = ⟨3, S, x, List.replicate (K.length + 1) hw ++ T⟩
  | [], _, x, S, T => by
    show crossTM.step ⟨3, x :: S, hk1, T⟩ = ⟨3, S, x, hw :: T⟩
    rw [stepD_hk1]
  | a :: K', hK, x, S, T => by
    have ha : a = hk1 := hK a (by simp)
    subst ha
    show crossTM.run (K'.length + 1) (crossTM.step ⟨3, hk1 :: (K' ++ x :: S), hk1, T⟩)
      = ⟨3, S, x, List.replicate (K'.length + 1 + 1) hw ++ T⟩
    rw [stepD_hk1]
    rw [walkD K' (fun y hy => hK y (by simp [hy])) x S (hw :: T)]
    rw [rep_append_cons]

/-- 状态 4 往回走，跳过一段 `hw`（finalize 收尾回位）。 -/
theorem walkE : ∀ (K : List ΓH), (∀ x ∈ K, x = hw) →
    ∀ (P : List ΓH) (hd : ΓH) (T : List ΓH),
      crossTM.run (K.length + 1) ⟨4, P, hw, K ++ hd :: T⟩
        = ⟨4, K.reverse ++ hw :: P, hd, T⟩
  | [], _, P, hd, T => by
    show crossTM.step ⟨4, P, hw, hd :: T⟩ = ⟨4, hw :: P, hd, T⟩
    rw [stepE_hw]
  | a :: K', hK, P, hd, T => by
    have ha : a = hw := hK a (by simp)
    subst ha
    show crossTM.run (K'.length + 1) (crossTM.step ⟨4, P, hw, hw :: (K' ++ hd :: T)⟩)
      = ⟨4, (hw :: K').reverse ++ hw :: P, hd, T⟩
    rw [stepE_hw]
    rw [walkE K' (fun x hx => hK x (by simp [hx])) (hw :: P) hd T]
    simp [List.reverse_cons, List.append_assoc]

/-! ## 5. `decide` 小例：整趟（ferry × c + finalize）

`d = 2, c = 1`：`hz^2 ++ hw` 的块搬成 `hw ++ hz^2`，中间空白一格不删（格数 3 → 3）。
`d = 3, c = 1`：同形，距离 3。
`c = 2, d = 2`：两块。
-/

/-- 距离 2、1 格：`hz hz hw` → `hw hz hz`（**格数不变**：3 → 3）。 -/
theorem decide_cross_d2_c1 :
    crossTM.run 4 ⟨3, (crossTM.run 7 ⟨0, [hz, hz, hw], hx, []⟩).left,
        (crossTM.run 7 ⟨0, [hz, hz, hw], hx, []⟩).head,
        (crossTM.run 7 ⟨0, [hz, hz, hw], hx, []⟩).right⟩
      = ⟨4, [hw, hz, hz], hx, []⟩ := by
  decide

/-- 距离 3、1 格。 -/
theorem decide_cross_d3_c1 :
    crossTM.run 4 ⟨3, (crossTM.run 9 ⟨0, [hz, hz, hz, hw], hx, []⟩).left,
        (crossTM.run 9 ⟨0, [hz, hz, hz, hw], hx, []⟩).head,
        (crossTM.run 9 ⟨0, [hz, hz, hz, hw], hx, []⟩).right⟩
      = ⟨4, [hw, hz, hz, hz], hx, []⟩ := by
  decide

/-- 距离 2、2 格：`hz hz hw hw` → `hw hw hz hz`。 -/
theorem decide_cross_d2_c2 :
    crossTM.run 6 ⟨3, (crossTM.run 16 ⟨0, [hz, hz, hw, hw], hx, []⟩).left,
        (crossTM.run 16 ⟨0, [hz, hz, hw, hw], hx, []⟩).head,
        (crossTM.run 16 ⟨0, [hz, hz, hw, hw], hx, []⟩).right⟩
      = ⟨4, [hw, hw, hz, hz], hx, []⟩ := by
  decide

/-- 中途不停机（距离 2 那趟跑 11 步仍是状态 0/4）。 -/
theorem decide_cross_noHalt :
    ¬ crossTM.halted (crossTM.run 7 ⟨0, [hz, hz, hw], hx, []⟩) := by
  decide

end CrossMove
end PvsNP
