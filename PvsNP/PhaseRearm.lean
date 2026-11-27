import PvsNP.PhaseHandoff

/-!
# S2 阶段机（第三层）：计数器回充 `rearmTM`，阶段可反复进入

第一层跑完一阶段后计数器被打平成 `ctxA^Q`（且最后一格挪到带子左端外，留下一个空白）。
要让**同一个** `Q` 的阶段反复跑，就得把计数器充回 `hw^Q`。本文件造这台回充机，并把它
串成一台真正可循环的阶段机：

```
phaseTM := shellTM (loopTM.seq rearmTM)
```

一周期 = `Q-1` 回合复制（`decCtr` 的「继续」路径，**不碰最后那一格**，所以带子不长一格）
+ 回充（`ctxA^(Q-1)` 全部写回 `hw`，源段与墙原样不动）。

带子（物理）：

```
hw^Q | hs | hw^n | [读头 hs] | reg0 ++ (hw^n ctxB)^(Q-1)      -- 回充前
hw^Q | hs | hw^n | [读头 hs] | reg0 ++ (hw^n ctxB)^(Q-1)      -- 回充后（同一形态）
```

`rearmCost n Q = 2Q + 2n + 3`。

判据：零 sorry、零 admit、无新 axiom。
-/

namespace PvsNP
namespace PhaseLoop

open PvsNP HeadTM3 HoldCfgH RoundCtx RoundCopy DecCtr LoopS1b

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-! ## 1. 回充机的状态表 -/

/-- 计数器回充机：`2` 起点（读头在第二道墙上）→ `3` 跨源段 → `4` 把 `ctxA^(Q-1)` 写回 `hw`
→ `5` 右行回墙 → `6` 跨源段 → `0` 接受。 -/
def rearmTM : TM (Fin 7) ΓH where
  start := 2
  accept := 0
  reject := 1
  blank := hz
  inp := fun _ => hw
  δ := fun q g =>
    if q = 2 then (if g = hs then (3, hs, Dir.left) else (1, g, Dir.stay))
    else if q = 3 then
      (if g = hw then (3, hw, Dir.left)
       else if g = hs then (4, hs, Dir.left) else (1, g, Dir.stay))
    else if q = 4 then
      (if g = ctxA then (4, hw, Dir.left)
       else if g = hw then (5, hw, Dir.right) else (1, g, Dir.stay))
    else if q = 5 then
      (if g = hw then (5, hw, Dir.right)
       else if g = hs then (6, hs, Dir.right) else (1, g, Dir.stay))
    else if q = 6 then
      (if g = hw then (6, hw, Dir.right)
       else if g = hs then (0, hs, Dir.stay) else (1, g, Dir.stay))
    else (q, g, Dir.stay)

theorem rm_blank : rearmTM.blank = hz := rfl

@[simp] theorem rm_accept : rearmTM.accept = (0 : Fin 7) := rfl

@[simp] theorem rm_reject : rearmTM.reject = (1 : Fin 7) := rfl

/-- 单步（显式转移）。 -/
theorem rm_step (st : Fin 7) (h0 : st ≠ 0) (h1 : st ≠ 1) (l : List ΓH) (a : ΓH)
    (r : List ΓH) (q' : Fin 7) (a' : ΓH) (dd : Dir)
    (h : rearmTM.δ st a = (q', a', dd)) :
    rearmTM.run 1 ⟨st, l, a, r⟩ = rearmTM.move q' l a' r dd := by
  have hh : ¬ rearmTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = 0 ∨ st = 1)
    simp [h0, h1]
  have hstep : rearmTM.step ⟨st, l, a, r⟩ = rearmTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show rearmTM.run 1 ⟨st, l, a, r⟩ = rearmTM.step ⟨st, l, a, r⟩ from rfl, hstep]

theorem r2_hs : rearmTM.δ 2 hs = (3, hs, Dir.left) := by decide
theorem r3_hw : rearmTM.δ 3 hw = (3, hw, Dir.left) := by decide
theorem r3_hs : rearmTM.δ 3 hs = (4, hs, Dir.left) := by decide
theorem r4_ctxA : rearmTM.δ 4 ctxA = (4, hw, Dir.left) := by decide
theorem r4_hw : rearmTM.δ 4 hw = (5, hw, Dir.right) := by decide
theorem r5_hw : rearmTM.δ 5 hw = (5, hw, Dir.right) := by decide
theorem r5_hs : rearmTM.δ 5 hs = (6, hs, Dir.right) := by decide
theorem r6_hw : rearmTM.δ 6 hw = (6, hw, Dir.right) := by decide
theorem r6_hs : rearmTM.δ 6 hs = (0, hs, Dir.stay) := by decide

/-! ## 2. 三个走程 -/

/-- 左行把 `k` 个 `ctxA` 逐个写回 `hw`，落在最左边的 `hw` 上。 -/
theorem rm_rew (k : ℕ) (L R : List ΓH) :
    rearmTM.run (k + 1) ⟨4, List.replicate k ctxA ++ (hw :: L), ctxA, R⟩
      = ⟨4, L, hw, List.replicate (k + 1) hw ++ R⟩ := by
  induction k generalizing L R with
  | zero =>
    show rearmTM.run 1 ⟨4, hw :: L, ctxA, R⟩ = ⟨4, L, hw, hw :: R⟩
    rw [rm_step 4 (by decide) (by decide) (hw :: L) ctxA R 4 hw Dir.left r4_ctxA]
    simp [TM.move]
  | succ k ih =>
    have hstep : rearmTM.run 1 ⟨4, List.replicate (k + 1) ctxA ++ (hw :: L), ctxA, R⟩
        = ⟨4, List.replicate k ctxA ++ (hw :: L), ctxA, hw :: R⟩ := by
      rw [List.replicate_succ, List.cons_append]
      rw [rm_step 4 (by decide) (by decide) (ctxA :: (List.replicate k ctxA ++ (hw :: L))) ctxA R
        4 hw Dir.left r4_ctxA]
      simp [TM.move]
    rw [show k + 1 + 1 = 1 + (k + 1) from by omega, TM.run_add, hstep,
      ih L (hw :: R), repl_cons (k + 1) hw R, show 1 + (k + 1) = (k + 1) + 1 from by omega]

/-- 通用走程（右行、符号不变）——直接复用 `DecCtr` 的通用引理。 -/
theorem rm_wR (q : Fin 7) (c : ΓH) (l : List ΓH) (d : ΓH) (L R : List ΓH) (j : ℕ)
    (hj : l.length = j) (hc : rearmTM.δ q c = (q, c, Dir.right))
    (hl : ∀ x ∈ l, rearmTM.δ q x = (q, x, Dir.right))
    (h0 : q ≠ rearmTM.accept) (h1 : q ≠ rearmTM.reject) :
    rearmTM.run (j + 1) ⟨q, L, c, l ++ d :: R⟩ = ⟨q, l.reverse ++ (c :: L), d, R⟩ :=
  wR rearmTM q c l d L R j hj hc hl h0 h1

theorem rm_wL (q : Fin 7) (c : ΓH) (l : List ΓH) (d : ΓH) (L R : List ΓH) (j : ℕ)
    (hj : l.length = j) (hc : rearmTM.δ q c = (q, c, Dir.left))
    (hl : ∀ x ∈ l, rearmTM.δ q x = (q, x, Dir.left))
    (h0 : q ≠ rearmTM.accept) (h1 : q ≠ rearmTM.reject) :
    rearmTM.run (j + 1) ⟨q, l ++ d :: L, c, R⟩ = ⟨q, L, d, l.reverse ++ (c :: R)⟩ :=
  wL rearmTM q c l d L R j hj hc hl h0 h1

theorem rm_passH (q : Fin 7) (h : rearmTM.δ q hw = (q, hw, Dir.right)) (k : ℕ) :
    ∀ x ∈ List.replicate k hw, rearmTM.δ q x = (q, x, Dir.right) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact h

theorem rm_passHL (q : Fin 7) (h : rearmTM.δ q hw = (q, hw, Dir.left)) (k : ℕ) :
    ∀ x ∈ List.replicate k hw, rearmTM.δ q x = (q, x, Dir.left) := by
  intro x hx
  rw [List.eq_of_mem_replicate hx]; exact h

/-! ## 3. 单步小件（形状固定，供总装用） -/

theorem rm_l2 (c : ΓH) (X R : List ΓH) :
    rearmTM.run 1 ⟨2, c :: X, hs, R⟩ = ⟨3, X, c, hs :: R⟩ := by
  rw [rm_step 2 (by decide) (by decide) (c :: X) hs R 3 hs Dir.left r2_hs]
  simp [TM.move]

theorem rm_l3 (c : ΓH) (X R : List ΓH) :
    rearmTM.run 1 ⟨3, c :: X, hs, R⟩ = ⟨4, X, c, hs :: R⟩ := by
  rw [rm_step 3 (by decide) (by decide) (c :: X) hs R 4 hs Dir.left r3_hs]
  simp [TM.move]

theorem rm_l45 (c : ΓH) (R : List ΓH) :
    rearmTM.run 1 ⟨4, [], hw, c :: R⟩ = ⟨5, [hw], c, R⟩ := by
  rw [rm_step 4 (by decide) (by decide) [] hw (c :: R) 5 hw Dir.right r4_hw]
  simp [TM.move]

theorem rm_l56 (L : List ΓH) (c : ΓH) (R : List ΓH) :
    rearmTM.run 1 ⟨5, L, hs, c :: R⟩ = ⟨6, hs :: L, c, R⟩ := by
  rw [rm_step 5 (by decide) (by decide) L hs (c :: R) 6 hs Dir.right r5_hs]
  simp [TM.move]

theorem rm_l60 (L : List ΓH) (R : List ΓH) :
    rearmTM.run 1 ⟨6, L, hs, R⟩ = ⟨0, L, hs, R⟩ := by
  rw [rm_step 6 (by decide) (by decide) L hs R 0 hs Dir.stay r6_hs]
  simp [TM.move]

/-- 状态 3 左行跨 `hw^k`，落第一道墙。 -/
theorem rm_walk3 (k : ℕ) (X Y : List ΓH) :
    rearmTM.run (k + 1) ⟨3, List.replicate k hw ++ (hs :: X), hw, Y⟩
      = ⟨3, X, hs, List.replicate k hw ++ (hw :: Y)⟩ := by
  rw [rm_wL 3 hw (List.replicate k hw) hs X Y k (by simp) r3_hw (rm_passHL 3 r3_hw k)
    (by decide) (by decide), repl_rev]

/-- 状态 5 右行跨 `hw^k`，落第一道墙。 -/
theorem rm_walk5 (k : ℕ) (L Z : List ΓH) :
    rearmTM.run (k + 1) ⟨5, L, hw, List.replicate k hw ++ (hs :: Z)⟩
      = ⟨5, List.replicate k hw ++ (hw :: L), hs, Z⟩ := by
  rw [rm_wR 5 hw (List.replicate k hw) hs L Z k (by simp) r5_hw (rm_passH 5 r5_hw k)
    (by decide) (by decide), repl_rev]

/-- 状态 6 右行跨 `hw^k`，落第二道墙。 -/
theorem rm_walk6 (k : ℕ) (L R : List ΓH) :
    rearmTM.run (k + 1) ⟨6, L, hw, List.replicate k hw ++ (hs :: R)⟩
      = ⟨6, List.replicate k hw ++ (hw :: L), hs, R⟩ := by
  rw [rm_wR 6 hw (List.replicate k hw) hs L R k (by simp) r6_hw (rm_passH 6 r6_hw k)
    (by decide) (by decide), repl_rev]

/-! ## 4. 回充主定理 -/

/-- 回充机的步数：跨源段两次、改写 `Q-1` 格两次扫描、五次换相。 -/
def rearmCost (n Q : ℕ) : ℕ := 2 * Q + 2 * n + 3

/-! ### 3b. 计数器消化的走程（把 `k+1` 吸收进参数，便于总装） -/

theorem rm_walk3n (n : ℕ) (hn : 1 ≤ n) (X Y : List ΓH) :
    rearmTM.run n ⟨3, List.replicate (n - 1) hw ++ (hs :: X), hw, Y⟩
      = ⟨3, X, hs, List.replicate (n - 1) hw ++ (hw :: Y)⟩ := by
  rw [show n = (n - 1) + 1 from by omega]
  exact rm_walk3 (n - 1) X Y

theorem rm_walk6n (n : ℕ) (hn : 1 ≤ n) (L R : List ΓH) :
    rearmTM.run n ⟨6, L, hw, List.replicate (n - 1) hw ++ (hs :: R)⟩
      = ⟨6, List.replicate (n - 1) hw ++ (hw :: L), hs, R⟩ := by
  rw [show n = (n - 1) + 1 from by omega]
  exact rm_walk6 (n - 1) L R

theorem rm_walk5Q (Q : ℕ) (hQ : 2 ≤ Q) (L Z : List ΓH) :
    rearmTM.run (Q - 1) ⟨5, L, hw, List.replicate (Q - 2) hw ++ (hs :: Z)⟩
      = ⟨5, List.replicate (Q - 2) hw ++ (hw :: L), hs, Z⟩ := by
  rw [show Q - 1 = (Q - 2) + 1 from by omega]
  exact rm_walk5 (Q - 2) L Z

theorem rm_rewQ (Q : ℕ) (hQ : 2 ≤ Q) (L R : List ΓH) :
    rearmTM.run (Q - 1) ⟨4, List.replicate (Q - 2) ctxA ++ (hw :: L), ctxA, R⟩
      = ⟨4, L, hw, List.replicate (Q - 1) hw ++ R⟩ := by
  rw [show Q - 1 = (Q - 2) + 1 from by omega]
  exact rm_rew (Q - 2) L R

/-! ## 4. 回充主定理 -/

/-- **回充（除最后一步）**：前 8 段走完，停在状态 `6`（非停机）。 -/
theorem rearm_pre (n Q : ℕ) (hn : 1 ≤ n) (hQ : 2 ≤ Q) (R : List ΓH) :
    rearmTM.run (rearmCost n Q - 1)
      ⟨2, List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs, R⟩
    = ⟨6, List.replicate (n - 1) hw ++
          (hw :: (hs :: (List.replicate (Q - 2) hw ++ (hw :: [hw])))), hs, R⟩ := by
  have hT : rearmCost n Q - 1
      = 1 + (n + (1 + ((Q - 2) + 1 + (1 + ((Q - 2) + 1 + (1 + n)))))) := by
    simp only [rearmCost]
    omega
  rw [hT, repl_split hn, List.cons_append]
  -- 1) 2 → 3
  rw [TM.run_add, rm_l2 hw _ R]
  -- 2) 3 左行跨源段
  rw [TM.run_add, rm_walk3n n hn]
  -- 3) 3 → 4（跨第一道墙），先拆开 `ctxA^(Q-1)`
  rw [show Q - 1 = (Q - 2) + 1 from by omega, List.replicate_succ, List.cons_append]
  rw [TM.run_add, rm_l3 ctxA _ (List.replicate (n - 1) hw ++ (hw :: (hs :: R)))]
  -- 4) 状态 4 改写 `ctxA^(Q-2)`
  rw [TM.run_add, rm_rew (Q - 2)]
  -- 5) 4 → 5（掉头），先把充好的 `hw^(Q-1)` 拆一格
  rw [repl_split (m := Q - 2 + 1) (by omega), show Q - 2 + 1 - 1 = Q - 2 from by omega,
    List.cons_append]
  rw [TM.run_add, rm_l45 hw (List.replicate (Q - 2) hw ++
    (hs :: (List.replicate (n - 1) hw ++ (hw :: (hs :: R)))))]
  -- 6) 5 右行跨充好的计数器
  rw [TM.run_add, rm_walk5 (Q - 2)]
  -- 7) 5 → 6（跨第一道墙）
  rw [TM.run_add, repl_cons (n - 1) hw (hs :: R), repl_split (m := n - 1 + 1) (by omega),
    show n - 1 + 1 - 1 = n - 1 from by omega, List.cons_append]
  rw [rm_l56 (List.replicate (Q - 2) hw ++ (hw :: [hw])) hw
    (List.replicate (n - 1) hw ++ (hs :: R))]
  -- 8) 6 右行跨源段
  rw [rm_walk6n n hn]

/-- **计数器回充**：`ctxA^(Q-1) ++ [hw]`（`Q-1` 回合后的样子）写回 `hw^Q`，
源段、墙、副本区一字不动，读头回到第二道墙。 -/
theorem rearm_run (n Q : ℕ) (hn : 1 ≤ n) (hQ : 2 ≤ Q) (R : List ΓH) :
    rearmTM.run (rearmCost n Q)
      ⟨2, List.replicate n hw ++ (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs, R⟩
    = ⟨0, List.replicate n hw ++ (hs :: List.replicate Q hw), hs, R⟩ := by
  have hT : rearmCost n Q = (rearmCost n Q - 1) + 1 := by
    simp only [rearmCost]
    omega
  have hn1 : n - 1 + 1 = n := by omega
  rw [hT, TM.run_add, rearm_pre n Q hn hQ R]
  rw [rm_l60 _ R]
  simp only [repl_cons, List.cons_append, List.append_assoc, List.singleton_append,
    List.append_nil]
  rw [show Q - 2 + 1 + 1 = Q from by omega, show n - 1 + 1 = n from by omega]

/-- **回充全程不停机**。 -/
theorem rearm_safe (n Q : ℕ) (hn : 1 ≤ n) (hQ : 2 ≤ Q) (R : List ΓH) :
    ∀ j < rearmCost n Q,
      (rearmTM.run j ⟨2, List.replicate n hw ++
          (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs, R⟩).state ≠ rearmTM.accept
      ∧ (rearmTM.run j ⟨2, List.replicate n hw ++
          (hs :: (List.replicate (Q - 1) ctxA ++ [hw])), hs, R⟩).state ≠ rearmTM.reject := by
  have hpre := rearm_pre n Q hn hQ R
  rw [show rearmCost n Q = (rearmCost n Q - 1) + 1 from by simp only [rearmCost]; omega]
  refine safe_append (M := rearmTM) hpre
    (seg_safe hpre (by rw [rm_accept]; simp) (by rw [rm_reject]; simp))
    (one_safe (M := rearmTM) (c := ⟨(6 : Fin 7), List.replicate (n - 1) hw ++
      (hw :: (hs :: (List.replicate (Q - 2) hw ++ (hw :: [hw])))), hs, R⟩)
      (by rw [rm_accept]; simp) (by rw [rm_reject]; simp))


end PhaseLoop
end PvsNP
