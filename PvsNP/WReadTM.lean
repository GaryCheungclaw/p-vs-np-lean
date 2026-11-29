import PvsNP.HeadTM

/-!
# 洞#4 · A1：`wReadTM` —— 把 `W = s.m` 从代码区读成带上的一元计数器

判定见 `GAP_DECISION_1_20261129.md` §1、§3 第 1 行：`W` 必须**运行期**从带上数出来。
`W` 的物理位置是 `codeTail s` 的第二个一元段（`CodeOracleRoute.lean:48-49`，
`codeTail s = unary s.k ++ unary s.m ++ …`），第一段是 `s.k`。

本文件只做 A1 这一台：**从第一段之后数第二段的长度，把它写成 `hw^W` 计数器**，
代码区一格不改（下游每步都要重读 `W`）。数 `W` 时计数暂存在状态里（`WR.cnt c`，
`c ≤ W`），写完即落带 —— 下游看到的是 `hw^W`，不再依赖 `wRead` 的任何状态。

## 几何（物理带子，左→右）

```
L  : … | ho^k | hz | ho^W | hz | hz^(W+m) | rest
          ^起手（skipK）  ^段1末 ^段2 = W ^段2末 ^预留空块（≥ W）
```

* 入口：状态 `skipK`，读头在 `ho^k` 第一格（`k = 0` 时直接在段 1 的 `hz` 上）；
* `skipK` 只右行、只回写原符号，跳过 `unary s.k`；
* `cnt c` 右行数第二段的 `ho`（`c` 加一），只回写 `ho`；
* 撞到第二段末尾的 `hz` 转入 `wr c`，**向右**把 `hw` 逐格写进预留块；
* 写满 `W` 格即进接受态 `wr 0`（`reject = done`，全程不进）。

出口（逐字）：

```
left  = hw^W ++ hz :: ho^W ++ hz :: ho^k ++ L   -- 计数器在最前，代码区原样在它后面
head  = hz^(W+m) 之后的第一格（m = 0 时就是 rest 的头）
right = hz^m ++ rest
```

## 交付

1. `wRead_run`：入口 → 出口，**精确步数 `2W + k + 2`**（对 `W` 线性）。
2. `wRead_zone`：出口的 `left` 形状（计数器 + 代码区，逐字）。
3. `wRead_tape`：出口整条带子内容（`left ++ head :: right`）。
4. `wRead_notHalted`：`t < 2W+k+2` 时不停机（喂 `seq` 用）。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4000

namespace PvsNP
namespace WReadTM

open PvsNP.HeadTM

/-! ## 1. 状态与机器 -/

/-- 状态：`skipK` 跳过段 1；`cnt c` 数段 2（已数 `c` 格）；`wr c` 往预留块写 `c` 个 `hw`；
`wr 0` 接受态，`done` 拒绝态（本机从不进）。 -/
inductive WR
  | skipK
  | cnt (c : ℕ)
  | wr (c : ℕ)
  | done
  deriving DecidableEq

/-- **`wRead`**：把代码区第二个一元段 `ho^W` 数出来，写成工作区的 `hw^W`。 -/
def wReadTM : TM WR ΓH where
  start := WR.skipK
  accept := WR.wr 0
  reject := WR.done
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q g =>
    match q with
    | WR.skipK => if g = ho then (WR.skipK, ho, Dir.right) else (WR.cnt 0, g, Dir.right)
    | WR.cnt c => if g = ho then (WR.cnt (c + 1), ho, Dir.right) else (WR.wr c, g, Dir.right)
    | WR.wr 0 => (WR.wr 0, g, Dir.stay)
    | WR.wr (c + 1) => (WR.wr c, hw, Dir.right)
    | WR.done => (WR.done, g, Dir.stay)

/-! ## 2. 配置构造器：`t` = 读头之后（含读头）的带子 -/

/-- 空表当读空白 `hz`（与 `ParseQueryTM.cf` 同）。 -/
def cf (q : WR) (L t : List ΓH) : Cfg WR ΓH :=
  match t with
  | [] => ⟨q, L, hz, []⟩
  | a :: r => ⟨q, L, a, r⟩

theorem cf_cons (q : WR) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    cf q L (a :: r) = ⟨q, L, a, r⟩ := rfl

theorem cf_state (q : WR) (L t : List ΓH) : (cf q L t).state = q := by cases t <;> rfl

theorem cf_left (q : WR) (L t : List ΓH) : (cf q L t).left = L := by cases t <;> rfl

/-- 一条多一格的带子形（`t` 非空时才是这个形）。 -/
theorem cf_tape (q : WR) (L t : List ΓH) (ht : t ≠ []) :
    (cf q L t).left ++ (cf q L t).head :: (cf q L t).right = L ++ t := by
  cases t with
  | nil => exact absurd rfl ht
  | cons a r => rfl

/-! ## 3. 单步 -/

theorem step_run (st : WR) (hst : st ≠ WR.wr 0) (hst' : st ≠ WR.done)
    (l : List ΓH) (a : ΓH) (r : List ΓH) (q' : WR) (a' : ΓH) (dd : Dir)
    (h : wReadTM.δ st a = (q', a', dd)) :
    wReadTM.run 1 ⟨st, l, a, r⟩ = wReadTM.move q' l a' r dd := by
  have hh : ¬ wReadTM.halted ⟨st, l, a, r⟩ := by
    show ¬(st = WR.wr 0 ∨ st = WR.done)
    simp [hst, hst']
  have hstep : wReadTM.step ⟨st, l, a, r⟩ = wReadTM.move q' l a' r dd := by
    unfold TM.step
    rw [if_neg hh, h]
  rw [show wReadTM.run 1 ⟨st, l, a, r⟩ = wReadTM.step ⟨st, l, a, r⟩ from rfl, hstep]

/-- `run (n+1) = run n ∘ run 1`（定义即得，省掉 `1+n` 的算术）。 -/
theorem run_succ (n : ℕ) (c : Cfg WR ΓH) :
    wReadTM.run (n + 1) c = wReadTM.run n (wReadTM.run 1 c) := rfl

theorem hz_ne_ho : hz ≠ ho := by decide

/-- `skipK` 撞 `ho`：原样回写，右行。 -/
theorem st_skip_ho (L : List ΓH) (t : List ΓH) :
    wReadTM.run 1 (cf WR.skipK L (ho :: t)) = cf WR.skipK (ho :: L) t := by
  have hδ : wReadTM.δ WR.skipK ho = (WR.skipK, ho, Dir.right) := by simp [wReadTM]
  cases t with
  | nil =>
    rw [cf_cons, step_run WR.skipK (by simp) (by simp) L ho [] WR.skipK ho Dir.right hδ]
    simp [TM.move, cf, wReadTM]
  | cons a r =>
    rw [cf_cons,
      step_run WR.skipK (by simp) (by simp) L ho (a :: r) WR.skipK ho Dir.right hδ]
    simp [TM.move, cf, wReadTM]

/-- `skipK` 撞段 1 末尾的 `hz`：跨过去，开始数（`cnt 0`）。 -/
theorem st_skip_hz (L : List ΓH) (t : List ΓH) :
    wReadTM.run 1 (cf WR.skipK L (hz :: t)) = cf (WR.cnt 0) (hz :: L) t := by
  have hδ : wReadTM.δ WR.skipK hz = (WR.cnt 0, hz, Dir.right) := by
    simp [wReadTM, hz_ne_ho]
  cases t with
  | nil =>
    rw [cf_cons, step_run WR.skipK (by simp) (by simp) L hz [] (WR.cnt 0) hz Dir.right hδ]
    simp [TM.move, cf, wReadTM]
  | cons a r =>
    rw [cf_cons,
      step_run WR.skipK (by simp) (by simp) L hz (a :: r) (WR.cnt 0) hz Dir.right hδ]
    simp [TM.move, cf, wReadTM]

/-- `cnt c` 撞 `ho`：数进一格，原样回写、右行。 -/
theorem st_cnt_ho (c : ℕ) (L : List ΓH) (t : List ΓH) :
    wReadTM.run 1 (cf (WR.cnt c) L (ho :: t)) = cf (WR.cnt (c + 1)) (ho :: L) t := by
  have hδ : wReadTM.δ (WR.cnt c) ho = (WR.cnt (c + 1), ho, Dir.right) := by simp [wReadTM]
  cases t with
  | nil =>
    rw [cf_cons,
      step_run (WR.cnt c) (by simp) (by simp) L ho [] (WR.cnt (c + 1)) ho Dir.right hδ]
    simp [TM.move, cf, wReadTM]
  | cons a r =>
    rw [cf_cons,
      step_run (WR.cnt c) (by simp) (by simp) L ho (a :: r) (WR.cnt (c + 1)) ho Dir.right hδ]
    simp [TM.move, cf, wReadTM]

/-- `cnt c` 撞段 2 末尾的 `hz`：数清（`c`），转写相、右行。 -/
theorem st_cnt_hz (c : ℕ) (L : List ΓH) (t : List ΓH) :
    wReadTM.run 1 (cf (WR.cnt c) L (hz :: t)) = cf (WR.wr c) (hz :: L) t := by
  have hδ : wReadTM.δ (WR.cnt c) hz = (WR.wr c, hz, Dir.right) := by
    simp [wReadTM, hz_ne_ho]
  cases t with
  | nil =>
    rw [cf_cons, step_run (WR.cnt c) (by simp) (by simp) L hz [] (WR.wr c) hz Dir.right hδ]
    simp [TM.move, cf, wReadTM]
  | cons a r =>
    rw [cf_cons,
      step_run (WR.cnt c) (by simp) (by simp) L hz (a :: r) (WR.wr c) hz Dir.right hδ]
    simp [TM.move, cf, wReadTM]

/-- 写相：空白格上写 `hw`，右行（`δ (wr (c+1))` 不看读头符号）。 -/
theorem st_wr (c : ℕ) (L : List ΓH) (t : List ΓH) :
    wReadTM.run 1 (cf (WR.wr (c + 1)) L (hz :: t)) = cf (WR.wr c) (hw :: L) t := by
  have hδ : wReadTM.δ (WR.wr (c + 1)) hz = (WR.wr c, hw, Dir.right) := by simp [wReadTM]
  cases t with
  | nil =>
    rw [cf_cons,
      step_run (WR.wr (c + 1)) (by simp) (by simp) L hz [] (WR.wr c) hw Dir.right hδ]
    simp [TM.move, cf, wReadTM]
  | cons a r =>
    rw [cf_cons,
      step_run (WR.wr (c + 1)) (by simp) (by simp) L hz (a :: r) (WR.wr c) hw Dir.right hδ]
    simp [TM.move, cf, wReadTM]

/-! ## 4. 三段走带 -/

theorem rep_append_hw (n : ℕ) (L : List ΓH) :
    List.replicate n hw ++ hw :: L = List.replicate (n + 1) hw ++ L := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

theorem rep_append_ho (n : ℕ) (L : List ΓH) :
    List.replicate n ho ++ ho :: L = List.replicate (n + 1) ho ++ L := by
  rw [List.replicate_succ', List.append_assoc, List.singleton_append]

/-- 跳过段 1：`run k` 从 `ho^k` 头走到段尾，左带长 `ho^k`。 -/
theorem skip_run :
    ∀ (k : ℕ) (L t : List ΓH),
      wReadTM.run k (cf WR.skipK L (List.replicate k ho ++ t))
        = cf WR.skipK (List.replicate k ho ++ L) t
  | 0, L, t => rfl
  | k + 1, L, t => by
    rw [run_succ k,
      show List.replicate (k + 1) ho ++ t = ho :: (List.replicate k ho ++ t) from by
        rw [List.replicate_succ, List.cons_append],
      st_skip_ho L (List.replicate k ho ++ t), skip_run k (ho :: L) t, rep_append_ho k L]

/-- 数段 2：`run W` 从 `ho^W` 头走到段尾，计数进状态 `c+W`。 -/
theorem cnt_run :
    ∀ (W : ℕ) (c : ℕ) (L t : List ΓH),
      wReadTM.run W (cf (WR.cnt c) L (List.replicate W ho ++ t))
        = cf (WR.cnt (c + W)) (List.replicate W ho ++ L) t
  | 0, c, L, t => rfl
  | W + 1, c, L, t => by
    rw [run_succ W,
      show List.replicate (W + 1) ho ++ t = ho :: (List.replicate W ho ++ t) from by
        rw [List.replicate_succ, List.cons_append],
      st_cnt_ho c L (List.replicate W ho ++ t), cnt_run W (c + 1) (ho :: L) t,
      rep_append_ho W L, show (c + 1) + W = c + (W + 1) from by omega]

/-- 写相：`run W` 在 `hz^W` 上逐格写 `hw`，落进接受态 `wr 0`。 -/
theorem wr_run :
    ∀ (W m : ℕ) (L rest : List ΓH),
      wReadTM.run W (cf (WR.wr W) L (List.replicate (W + m) hz ++ rest))
        = cf (WR.wr 0) (List.replicate W hw ++ L) (List.replicate m hz ++ rest)
  | 0, m, L, rest => by
    rw [show 0 + m = m from by omega, show List.replicate 0 hw ++ L = L from by simp]
    rfl
  | W + 1, m, L, rest => by
    rw [run_succ W, show W + 1 + m = (W + m) + 1 from by omega, List.replicate_succ,
      List.cons_append, st_wr W L (List.replicate (W + m) hz ++ rest),
      wr_run W m (hw :: L) rest, rep_append_hw W L]

/-! ## 5. 主规格 -/

/-- 入口配置（`cf` 形：读头在段 1 首格；`k = 0` 时在段 1 的 `hz` 上）。 -/
def entry (k W m : ℕ) (L rest : List ΓH) : Cfg WR ΓH :=
  cf WR.skipK L
    (List.replicate k ho ++ (hz :: (List.replicate W ho ++
      (hz :: (List.replicate (W + m) hz ++ rest)))))

/-- 出口左带：`hw^W`（计数器）在前，代码区 `ho^W hz ho^k` 原样在它后面。 -/
def exitLeft (k W : ℕ) (L : List ΓH) : List ΓH :=
  List.replicate W hw ++ (hz :: (List.replicate W ho ++ (hz :: (List.replicate k ho ++ L))))

/-- **`wRead_run`**：入口 → 出口，步数 `2W + k + 2`（对 `W` 线性）。 -/
theorem wRead_run (k W m : ℕ) (L rest : List ΓH) :
    wReadTM.run (2 * W + k + 2) (entry k W m L rest)
      = cf (WR.wr 0) (exitLeft k W L) (List.replicate m hz ++ rest) := by
  unfold entry exitLeft
  rw [show 2 * W + k + 2 = k + (1 + (W + (1 + W))) from by omega,
    wReadTM.run_add k (1 + (W + (1 + W))),
    skip_run k L (hz :: (List.replicate W ho ++ (hz :: (List.replicate (W + m) hz ++ rest)))),
    wReadTM.run_add 1 (W + (1 + W)),
    st_skip_hz (List.replicate k ho ++ L)
      (List.replicate W ho ++ (hz :: (List.replicate (W + m) hz ++ rest))),
    wReadTM.run_add W (1 + W),
    cnt_run W 0 (hz :: (List.replicate k ho ++ L))
      (hz :: (List.replicate (W + m) hz ++ rest)),
    show 0 + W = W from by omega,
    wReadTM.run_add 1 W,
    st_cnt_hz W (List.replicate W ho ++ (hz :: (List.replicate k ho ++ L)))
      (List.replicate (W + m) hz ++ rest),
    wr_run W m (hz :: (List.replicate W ho ++ (hz :: (List.replicate k ho ++ L)))) rest]

/-- **`wRead_zone`**：出口的 `left` 逐字写清 —— 计数器 `hw^W` 在最前，代码区一格未动。 -/
theorem wRead_zone (k W m : ℕ) (L rest : List ΓH) :
    (wReadTM.run (2 * W + k + 2) (entry k W m L rest)).state = WR.wr 0
    ∧ (wReadTM.run (2 * W + k + 2) (entry k W m L rest)).left = exitLeft k W L := by
  rw [wRead_run]
  exact ⟨cf_state _ _ _, cf_left _ _ _⟩

/-- **`wRead_tape`**：出口整条带子（`left ++ head :: right`），代码区完整、计数器在左端。 -/
theorem wRead_tape (k W m : ℕ) (L : List ΓH) (a : ΓH) (r : List ΓH) :
    (wReadTM.run (2 * W + k + 2) (entry k W m L (a :: r))).left
        ++ (wReadTM.run (2 * W + k + 2) (entry k W m L (a :: r))).head
        :: (wReadTM.run (2 * W + k + 2) (entry k W m L (a :: r))).right
      = exitLeft k W L ++ (List.replicate m hz ++ a :: r) := by
  rw [wRead_run]
  cases m with
  | zero => exact cf_tape _ _ _ (by simp)
  | succ m' =>
    rw [List.replicate_succ, List.cons_append]
    exact cf_tape _ _ _ (by simp)

/-! ## 6. 全程不停机（喂 `seq`） -/

/-- 部分走带：`t ≤ k` 时还在 `skipK`。 -/
theorem skip_le (k t : ℕ) (ht : t ≤ k) (L t1 : List ΓH) :
    wReadTM.run t (cf WR.skipK L (List.replicate k ho ++ t1))
      = cf WR.skipK (List.replicate t ho ++ L) (List.replicate (k - t) ho ++ t1) := by
  have h : k = t + (k - t) := (Nat.add_sub_of_le ht).symm
  conv_lhs => rw [h, List.replicate_add, List.append_assoc]
  exact skip_run t L (List.replicate (k - t) ho ++ t1)

/-- 部分走带：`t ≤ W` 时还在 `cnt`。 -/
theorem cnt_le (W t c : ℕ) (ht : t ≤ W) (L t1 : List ΓH) :
    wReadTM.run t (cf (WR.cnt c) L (List.replicate W ho ++ t1))
      = cf (WR.cnt (c + t)) (List.replicate t ho ++ L)
          (List.replicate (W - t) ho ++ t1) := by
  have h : W = t + (W - t) := (Nat.add_sub_of_le ht).symm
  conv_lhs => rw [h, List.replicate_add, List.append_assoc]
  exact cnt_run t c L (List.replicate (W - t) ho ++ t1)

/-- 部分走带（写相）：状态 `wr (c+t)` 走 `t` 步写 `hw^t`，落到 `wr c`。 -/
theorem wr_step_le :
    ∀ (t c m : ℕ) (L rest : List ΓH),
      wReadTM.run t (cf (WR.wr (c + t)) L (List.replicate (t + m) hz ++ rest))
        = cf (WR.wr c) (List.replicate t hw ++ L) (List.replicate m hz ++ rest)
  | 0, c, m, L, rest => by
    rw [show c + 0 = c from by omega, show 0 + m = m from by omega,
      show List.replicate 0 hw ++ L = L from by simp]
    rfl
  | t + 1, c, m, L, rest => by
    rw [run_succ t, show c + (t + 1) = (c + t) + 1 from by omega,
      show t + 1 + m = (t + m) + 1 from by omega, List.replicate_succ, List.cons_append,
      st_wr (c + t) L (List.replicate (t + m) hz ++ rest),
      wr_step_le t c m (hw :: L) rest, rep_append_hw t L]

/-- 部分走带：`t ≤ W` 时还在 `wr`（`t = W` 刚落进 `wr 0`）。 -/
theorem wr_le (W t m : ℕ) (ht : t ≤ W) (L rest : List ΓH) :
    wReadTM.run t (cf (WR.wr W) L (List.replicate (W + m) hz ++ rest))
      = cf (WR.wr (W - t)) (List.replicate t hw ++ L)
          (List.replicate (W - t + m) hz ++ rest) := by
  have key := wr_step_le t (W - t) (W - t + m) L rest
  simpa [show (W - t) + t = W from by omega,
    show t + (W - t + m) = W + m from by omega] using key

/-- **全程不停机**：`t < 2W+k+2` 时状态既不是 `wr 0` 也不是 `done`（喂 `seq`）。 -/
theorem wRead_notHalted (k W m : ℕ) (L rest : List ΓH) :
    ∀ t, t < 2 * W + k + 2 → ¬ wReadTM.halted (wReadTM.run t (entry k W m L rest)) := by
  intro t ht
  unfold entry
  by_cases h1 : t ≤ k
  · rw [skip_le k t h1 L
        (hz :: (List.replicate W ho ++ (hz :: (List.replicate (W + m) hz ++ rest))))]
    simp [TM.halted, cf_state, wReadTM]
  · push_neg at h1
    obtain ⟨j, rfl⟩ : ∃ j, t = k + 1 + j := ⟨t - k - 1, by omega⟩
    rw [show k + 1 + j = k + (1 + j) from by omega, wReadTM.run_add k (1 + j),
      skip_run k L
        (hz :: (List.replicate W ho ++ (hz :: (List.replicate (W + m) hz ++ rest)))),
      wReadTM.run_add 1 j,
      st_skip_hz (List.replicate k ho ++ L)
        (List.replicate W ho ++ (hz :: (List.replicate (W + m) hz ++ rest)))]
    by_cases hj : j ≤ W
    · rw [cnt_le W j 0 hj (hz :: (List.replicate k ho ++ L))
          (hz :: (List.replicate (W + m) hz ++ rest))]
      simp [TM.halted, cf_state, wReadTM]
    · push_neg at hj
      obtain ⟨j2, rfl⟩ : ∃ j2, j = W + 1 + j2 := ⟨j - W - 1, by omega⟩
      have hj2 : j2 < W := by omega
      rw [show W + 1 + j2 = (W + 1) + j2 from by omega, wReadTM.run_add (W + 1) j2,
        wReadTM.run_add W 1,
        cnt_run W 0 (hz :: (List.replicate k ho ++ L))
          (hz :: (List.replicate (W + m) hz ++ rest)),
        show 0 + W = W from by omega,
        st_cnt_hz W (List.replicate W ho ++ (hz :: (List.replicate k ho ++ L)))
          (List.replicate (W + m) hz ++ rest),
        wr_le W j2 m (by omega)
          (hz :: (List.replicate W ho ++ (hz :: (List.replicate k ho ++ L)))) rest]
      have hne : W - j2 ≠ 0 := by omega
      simp [TM.halted, cf_state, wReadTM, hne]

end WReadTM
end PvsNP

#print axioms PvsNP.WReadTM.wRead_run
#print axioms PvsNP.WReadTM.wRead_zone
#print axioms PvsNP.WReadTM.wRead_tape
#print axioms PvsNP.WReadTM.wRead_notHalted
