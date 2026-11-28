import PvsNP.RestartTM
import PvsNP.SegTransport

/-!
# P30 第十三棒 B：把真机器塞进 `LoopSystem`（`LoopInstantiateH`）

`RestartTM.LoopSystem` 已把「k 圈」升成机器级（`loopTM_iterate`），但比 `RoundSystem`
多三条真前提（`clock_mid` / `clock_noacc` / `clock_norej`），之前没人兑现过。本文件
用 `SegTransport` 的两台搬段机把这三条**逐条证出来**：

* 圈机 `R := toLeftTM`（`ho^q` 右→左，落在 `hz` 上，`q+2` 步，接受态 `(1,0)`）；
* 钟 `T := clockTM q`：`toRightTM` 的**同一台搬段机、重贴相位**——左行计数挂在 tag `1`，
  最后一步从 `(1,0)` 原地落到 `(0,0)`（= `R.start`，回边二的触发态），`q+2` 步；
  `accept = (2,0)`、`reject = (2,1)` 是**状态空间外的死角**（正常带上永不进入）。

入口/出口带形（每圈不变，`entry k` 与 `k` 无关）：

```
entry k = ⟨(0,0), L, ho, ho^q ++ hz :: t⟩
  --R: q+2 步--> exit k = ⟨(1,0), ho^(q+1) ++ L, hz, t⟩
  --T: q+2 步--> entry (k+1)   （同一带子、状态 (0,0) = R.start）
```

## 三条前提怎么兑现（不是假设，是从相位枚举算出来的）

1. `clock_mid`：钟跑的中途状态全是 `(1, q+1-j)`（`clock_state`，纯 δ 归纳，不看带子），
   tag `1` ≠ `0` ⇒ 永不路过 `R.start = (0,0)`；终点 `j = q+2` 才落到 `(0,0)`（被
   `j < hsteps` 排除）。
2. `clock_noacc` / `clock_norej`：`(0,0) ≠ (2,0)`、`(0,0) ≠ (2,1)`，`decide`。

## ⚠️ 如实报告：「直接拿 `toRightTM` 当钟」不成立，要改两格

`toRightTM` 原样接进来**过不了** `clock_mid`，两个碰撞点：

* `toRightTM.start = (0,0) = R.start` —— `j = 0` 就撞上（`loopTM` 的 δ 会立刻走回边二，
  钟根本起不来）；
* 左行计数相位也是 `(0,c)`，走到 `c = 0` 时就等于 `R.start` —— 中途撞上。

修法就是两格 δ：**左行计数相位从 tag `0` 挪到 tag `1`**，落点从「`(0,0)` 顺手接受」
改成「`(1,0)` 原地落到 `(0,0)`」；接受/拒绝挪到 `(2,0)/(2,1)`。本文件 `clockTM` 就是
改完的那台，`clock_run` 证明它一步不差地把带子搬运回去。

零 sorry、零 admit；不改任何已绿件。
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace LoopInstantiateH

open PvsNP.HeadTM3 (ΓH hz ho hx hw hs)
open PvsNP.SegTransport
open PvsNP.ApplyTM (stepOf mvLeft mvRight mvStay)
open PvsNP.StepLoopH (handoff)

/-! ## 1. 钟：`toRightTM` 的重贴相位版 -/

/-- 钟（左搬段机）：计数相位挂 tag `1`（`(1,c+1) ↦ (1,c)`），
`(1,0)` 原地一步落到 `(0,0)`。接受/拒绝放在 `(2,0)/(2,1)`（正常带上不进）。 -/
def clockTM (q : ℕ) : TM Q3 ΓH where
  start := (1, q + 1)
  accept := (2, 0)
  reject := (2, 1)
  blank := hz
  inp := PvsNP.HeadTM3.inpB
  δ := fun s g =>
    match s.1 with
    | 0 => (s, g, Dir.stay)
    | 1 =>
      match s.2 with
      | 0 => (((0, 0) : Q3), g, Dir.stay)
      | k + 1 => (((1, k) : Q3), g, Dir.left)
    | _ => (s, g, Dir.stay)

theorem clock_start (q : ℕ) : (clockTM q).start = ((1, q + 1) : Q3) := rfl
theorem clock_accept (q : ℕ) : (clockTM q).accept = ((2, 0) : Q3) := rfl
theorem clock_reject (q : ℕ) : (clockTM q).reject = ((2, 1) : Q3) := rfl
theorem clock_blank (q : ℕ) : (clockTM q).blank = hz := rfl

/-- 计数步：`(1,k+1)` 读任意符号 ⇒ 左行、原样写回。 -/
theorem clock_δ_left (q k : ℕ) (g : ΓH) :
    (clockTM q).δ (1, k + 1) g = (((1, k) : Q3), g, Dir.left) := by
  simp [clockTM]

/-- 落点一步：`(1,0)` 读任意符号 ⇒ 原地落到 `(0,0)`。 -/
theorem clock_δ_land (q : ℕ) (g : ΓH) :
    (clockTM q).δ (1, 0) g = (((0, 0) : Q3), g, Dir.stay) := by
  simp [clockTM]

/-- `(1,c)` 不是停机态。 -/
theorem clock_not_halted (q c : ℕ) (l : List ΓH) (g : ΓH) (r : List ΓH) :
    ¬ (clockTM q).halted ⟨((1, c) : Q3), l, g, r⟩ := by
  rintro (h | h)
  · have h1 : (1 : Fin 3) = 2 := congrArg Prod.fst h
    exact absurd h1 (by decide)
  · have h1 : (1 : Fin 3) = 2 := congrArg Prod.fst h
    exact absurd h1 (by decide)

/-- `(0,c)` 不是停机态。 -/
theorem clock_not_halted_zero (q c : ℕ) (l : List ΓH) (g : ΓH) (r : List ΓH) :
    ¬ (clockTM q).halted ⟨((0, c) : Q3), l, g, r⟩ := by
  rintro (h | h)
  · have h1 : (0 : Fin 3) = 2 := congrArg Prod.fst h
    exact absurd h1 (by decide)
  · have h1 : (0 : Fin 3) = 2 := congrArg Prod.fst h
    exact absurd h1 (by decide)

/-- 单步相位表：`(1,k+1)` 一步之后在 `(1,k)`（与带子无关）。 -/
theorem clock_step_state (q k : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) :
    ((clockTM q).step ⟨((1, k + 1) : Q3), l, a, r⟩).state = ((1, k) : Q3) := by
  have hnh := clock_not_halted q (k + 1) l a r
  simp only [TM.step, hnh, ite_false, clock_δ_left q k a, TM.move]
  cases l <;> rfl

/-- **钟的相位（前 `q+1` 步）**：第 `j` 步状态恒为 `(1, q+1-j)`。 -/
theorem clock_state (q : ℕ) (L t : List ΓH) : ∀ j, j ≤ q + 1 →
    ((clockTM q).run j ⟨((1, q + 1) : Q3), List.replicate q ho ++ ho :: L, hz, t⟩).state
      = ((1, q + 1 - j) : Q3) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have hk : q + 1 - j = (q - j) + 1 := by omega
    have hcfg : ((clockTM q).run j ⟨((1, q + 1) : Q3),
        List.replicate q ho ++ ho :: L, hz, t⟩).state = ((1, (q - j) + 1) : Q3) := by
      rw [h1, hk]
    rw [TM.run_add (M := clockTM q) j 1]
    have hstep : ((clockTM q).run 1 ((clockTM q).run j ⟨((1, q + 1) : Q3),
        List.replicate q ho ++ ho :: L, hz, t⟩)).state = ((1, q - j) : Q3) := by
      show ((clockTM q).step ((clockTM q).run j ⟨((1, q + 1) : Q3),
        List.replicate q ho ++ ho :: L, hz, t⟩)).state = ((1, q - j) : Q3)
      rcases d : (clockTM q).run j ⟨((1, q + 1) : Q3),
        List.replicate q ho ++ ho :: L, hz, t⟩ with ⟨st, l, a, r⟩
      have hst : st = ((1, (q - j) + 1) : Q3) := by
        have hc := hcfg
        rw [d] at hc
        exact hc
      subst hst
      exact clock_step_state q (q - j) l a r
    rw [hstep]
    have h3 : q - j = q + 1 - (j + 1) := by omega
    rw [h3]

theorem clock_acc_ne (q : ℕ) : ((1, 0) : Q3) ≠ (clockTM q).accept := by
  show ((1, 0) : Q3) ≠ ((2, 0) : Q3)
  intro h
  exact absurd (congrArg Prod.fst h) (by decide)

theorem clock_rej_ne (q : ℕ) : ((1, 0) : Q3) ≠ (clockTM q).reject := by
  show ((1, 0) : Q3) ≠ ((2, 1) : Q3)
  intro h
  exact absurd (congrArg Prod.fst h) (by decide)

/-- **钟的主规格**：`q+1` 步左行把 `ho^(q+1)` 原序退回右带（`(1,0)`，读头落在 `ho`）。 -/
theorem clock_run_one (q : ℕ) (L t : List ΓH) :
    (clockTM q).run (q + 1)
        ⟨((1, q + 1) : Q3), List.replicate q ho ++ ho :: L, hz, t⟩
      = ⟨((1, 0) : Q3), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  have h := PvsNP.ApplyTM.writeL (clockTM q) (fun c => ((1, c) : Q3))
    (fun c _ => by
      intro hc
      have h1 : (1 : Fin 3) = 2 := congrArg Prod.fst hc
      exact absurd h1 (by decide))
    (fun c _ => by
      intro hc
      have h1 : (1 : Fin 3) = 2 := congrArg Prod.fst hc
      exact absurd h1 (by decide))
    (fun c g hc => by
      rw [show c = (c - 1) + 1 from by omega]
      exact clock_δ_left q (c - 1) g)
    (q + 1) (Nat.le_add_left 1 q) (List.replicate q ho)
    (by simp) ho L t hz
  simpa [List.reverse_replicate] using h

/-- **钟的一整趟**（`q+2` 步）：`ho^(q+1)` 退回右带、再一步落到 `(0,0)`，
出口带子逐字 = 圈机入口 `⟨L, ho, ho^q ++ hz :: t⟩`。 -/
theorem clock_run (q : ℕ) (L t : List ΓH) :
    (clockTM q).run (q + 2)
        ⟨((1, q + 1) : Q3), List.replicate q ho ++ ho :: L, hz, t⟩
      = ⟨((0, 0) : Q3), L, ho, List.replicate q ho ++ hz :: t⟩ := by
  rw [show q + 2 = (q + 1) + 1 from rfl,
    TM.run_add (M := clockTM q) (q + 1) 1, clock_run_one q L t]
  exact stepOf (clockTM q) (1, 0) (0, 0) ho ho Dir.stay
    (clock_acc_ne q) (clock_rej_ne q) (clock_δ_land q ho) L _

/-! ## 2. 圈机（`toLeftTM`）的前缀相位：中途恒 `(0,0)`、不停机 -/

/-- `toLeftTM` 的前缀：`j` 步右行后左带多 `j` 个 `ho`、读头仍在 `ho` 上、`j ≤ q`。 -/
theorem toLeft_pref (q : ℕ) (L t : List ΓH) : ∀ j, j ≤ q →
    toLeftTM.run j ⟨((0, 0) : Q3), L, ho, List.replicate q ho ++ hz :: t⟩
      = ⟨((0, 0) : Q3), List.replicate j ho ++ L, ho,
          List.replicate (q - j) ho ++ hz :: t⟩ := by
  intro j
  induction j with
  | zero =>
    intro _
    rfl
  | succ j ih =>
    intro hj
    rw [TM.run_add (M := toLeftTM) j 1, ih (by omega)]
    have hqj : q - j = (q - (j + 1)) + 1 := by omega
    rw [hqj, List.replicate_succ]
    rw [stepOf toLeftTM (0, 0) (0, 0) ho ho Dir.right
      (q3_ne_acc 0) (q3_ne_rej 0) (toLeft_δ_walk 0 ho ho_ne_hz_st) _ _]
    simp [TM.move, List.replicate_succ]

/-- **圈机前半段不停机**：`j ≤ q+1` 时状态还是 `(0,0)`（读头尚未吃到 `hz` 前的最后一步）。 -/
theorem toLeft_state_le (q : ℕ) (L t : List ΓH) : ∀ j, j ≤ q + 1 →
    (toLeftTM.run j ⟨((0, 0) : Q3), L, ho, List.replicate q ho ++ hz :: t⟩).state
      = ((0, 0) : Q3) := by
  intro j hj
  rcases Nat.lt_or_ge j (q + 1) with hlt | hge
  · rw [toLeft_pref q L t j (by omega)]
  · have hjq : j = q + 1 := by omega
    rw [hjq, TM.run_add (M := toLeftTM) q 1, toLeft_pref q L t q le_rfl]
    -- 一步：`(0,0)` 读 `ho`（≠ `hz`）⇒ 还是 `(0,0)`，右行
    rw [stepOf toLeftTM (0, 0) (0, 0) ho ho Dir.right
      (q3_ne_acc 0) (q3_ne_rej 0) (toLeft_δ_walk 0 ho ho_ne_hz_st) _ _]
    simp [TM.move]

/-- **圈机的全程相位**：`q+2` 步里状态一直是 `(0,0)`，所以一步都不停机。 -/
theorem toLeft_noHalt_run (q : ℕ) (L t : List ΓH) (j : ℕ) (hj : j < q + 2) :
    ¬ toLeftTM.halted
      (toLeftTM.run j ⟨((0, 0) : Q3), L, ho, List.replicate q ho ++ hz :: t⟩) := by
  have hh := toLeft_state_le q L t j (by omega)
  intro h
  rcases h with h | h
  · exact q3_ne_acc 0 (hh.symm.trans h)
  · exact q3_ne_rej 0 (hh.symm.trans h)

/-! ## 3. 入口 / 出口带形（每圈逐字不变） -/

/-- 第 `k` 圈入口（与 `k` 无关）。 -/
def loopEntry (q : ℕ) (L t : List ΓH) : Cfg Q3 ΓH :=
  ⟨((0, 0) : Q3), L, ho, List.replicate q ho ++ hz :: t⟩

/-- 第 `k` 圈出口（与 `k` 无关）。 -/
def loopExit (q : ℕ) (L t : List ΓH) : Cfg Q3 ΓH :=
  ⟨((1, 0) : Q3), List.replicate (q + 1) ho ++ L, hz, t⟩

theorem loopEntry_start (q : ℕ) (L t : List ΓH) : (loopEntry q L t).state = toLeftTM.start :=
  rfl

theorem loopExit_accept (q : ℕ) (L t : List ΓH) : (loopExit q L t).state = toLeftTM.accept :=
  rfl

/-- 一圈：`toLeftTM` 跑 `q+2` 步，入口 → 出口（带形逐字）。 -/
theorem round_run (q : ℕ) (L t : List ΓH) :
    toLeftTM.run (q + 2) (loopEntry q L t) = loopExit q L t :=
  toLeft_run q L t

/-- 交接入口的带子 = 出口带子（只换状态为钟的起点）。 -/
theorem hand_cfg (q : ℕ) (L t : List ΓH) :
    handoff (clockTM q) (loopExit q L t)
      = ⟨((1, q + 1) : Q3), List.replicate q ho ++ ho :: L, hz, t⟩ := by
  have hl : List.replicate (q + 1) ho ++ L = List.replicate q ho ++ ho :: L := by
    rw [List.replicate_succ']
    simp [List.append_assoc]
  simp [handoff, loopExit, hl, clockTM]

/-- 交接：钟跑 `q+2` 步，回到下一圈入口（带形逐字、状态 `R.start`）。 -/
theorem hand_run (q : ℕ) (L t : List ΓH) :
    (clockTM q).run (q + 2) (handoff (clockTM q) (loopExit q L t)) = loopEntry q L t := by
  rw [hand_cfg q L t]
  exact clock_run q L t

/-- 交接途中不停机。 -/
theorem hand_noHalt (q : ℕ) (L t : List ΓH) (j : ℕ) (hj : j < q + 2) :
    ¬ (clockTM q).halted
      ((clockTM q).run j (handoff (clockTM q) (loopExit q L t))) := by
  rw [hand_cfg q L t]
  have hh := clock_state q L t j (by omega)
  intro h
  rcases h with h | h
  · have h1 : (1 : Fin 3) = 2 := congrArg Prod.fst (hh.symm.trans h)
    exact absurd h1 (by decide)
  · have h1 : (1 : Fin 3) = 2 := congrArg Prod.fst (hh.symm.trans h)
    exact absurd h1 (by decide)

/-- **前提 ①（`clock_mid`）**：钟跑的中途状态 tag 恒为 `1`，永不路过 `R.start = (0,0)`。 -/
theorem clock_mid (q : ℕ) (L t : List ΓH) (k j : ℕ) (hj : j < q + 2) :
    ((clockTM q).run j (handoff (clockTM q) (loopExit q L t))).state ≠ toLeftTM.start := by
  rw [hand_cfg q L t, clock_state q L t j (by omega)]
  show ((1, q + 1 - j) : Q3) ≠ ((0, 0) : Q3)
  intro h
  have h1 : (1 : Fin 3) = 0 := congrArg Prod.fst h
  exact absurd h1 (by decide)

/-- **前提 ②**：`R.start ≠ T.accept`。 -/
theorem clock_noacc (q : ℕ) : toLeftTM.start ≠ (clockTM q).accept := by
  show ((0, 0) : Q3) ≠ (2, 0)
  intro h
  have h1 : (0 : Fin 3) = 2 := congrArg Prod.fst h
  exact absurd h1 (by decide)

/-- **前提 ③**：`R.start ≠ T.reject`。 -/
theorem clock_norej (q : ℕ) : toLeftTM.start ≠ (clockTM q).reject := by
  show ((0, 0) : Q3) ≠ (2, 1)
  intro h
  have h1 : (0 : Fin 3) = 2 := congrArg Prod.fst h
  exact absurd h1 (by decide)

/-! ## 4. 具体闭环系统（三条前提全部兑现） -/

/-- **具体 `LoopSystem`**：`R = toLeftTM`（右→左搬段）、`T = clockTM q`（左→右搬段，
相位重贴），一圈 `q+2` 步 + 交接 `q+2` 步。 -/
def concreteLoopSystem (q : ℕ) (L t : List ΓH) : RestartTM.LoopSystem Q3 where
  R := toLeftTM
  T := clockTM q
  steps := q + 2
  hsteps := q + 2
  entry := fun _ => loopEntry q L t
  exit := fun _ => loopExit q L t
  blank_eq := rfl
  entry_start := fun _ => loopEntry_start q L t
  round_run := fun _ => round_run q L t
  round_accept := fun _ => loopExit_accept q L t
  round_noHalt := fun _ j hj => toLeft_noHalt_run q L t j hj
  hand_run := fun _ => hand_run q L t
  hand_noHalt := fun _ j hj => hand_noHalt q L t j hj
  clock_mid := fun k j hj => clock_mid q L t k j hj
  clock_noacc := clock_noacc q
  clock_norej := clock_norej q

/-- 闭环机的一条**整圈**（`2q+6` 步）：入口 → 同一台机的下一圈入口（**同一类型、同一带子**）。 -/
theorem loopTM_concrete_round (q : ℕ) (L t : List ΓH) :
    (RestartTM.loopTM (concreteLoopSystem q L t)).run
        (RestartTM.LoopSystem.loopLen (concreteLoopSystem q L t))
        (RestartTM.inlCfg (loopEntry q L t))
      = RestartTM.inlCfg (loopEntry q L t) := by
  have h := RestartTM.LoopSystem.loopTM_delta_round (concreteLoopSystem q L t) 0
  simpa [concreteLoopSystem, loopEntry, RestartTM.LoopSystem.loopLen] using h

/-- **主定理（`k` 圈，机器级）**：一台机（状态类型 `Q3 ⊕ Q3`）跑 `k * (2q+6)` 步，
回到入口带形；带形逐字 = `loopEntry`。 -/
theorem loopTM_concrete_run (q : ℕ) (L t : List ΓH) : ∀ k,
    (RestartTM.loopTM (concreteLoopSystem q L t)).run
        (k * RestartTM.LoopSystem.loopLen (concreteLoopSystem q L t))
        (RestartTM.inlCfg (loopEntry q L t))
      = RestartTM.inlCfg (loopEntry q L t) := by
  intro k
  have h := RestartTM.LoopSystem.loopTM_iterate (concreteLoopSystem q L t) k
  simpa [concreteLoopSystem, loopEntry, RestartTM.LoopSystem.loopLen] using h

/-- **沿途不停机**（`k` 圈）：任一前 `k * (2q+6)` 步都还没停机。 -/
theorem loopTM_concrete_noHalt (q : ℕ) (L t : List ΓH) (k j : ℕ)
    (hj : j < k * RestartTM.LoopSystem.loopLen (concreteLoopSystem q L t)) :
    ¬ (RestartTM.loopTM (concreteLoopSystem q L t)).halted
        ((RestartTM.loopTM (concreteLoopSystem q L t)).run j
          (RestartTM.inlCfg (loopEntry q L t))) :=
  RestartTM.LoopSystem.loopTM_iterate_noHalt (concreteLoopSystem q L t) k j hj

/-! ## 5. 审计 -/

#print axioms PvsNP.LoopInstantiateH.clock_run
#print axioms PvsNP.LoopInstantiateH.clock_mid
#print axioms PvsNP.LoopInstantiateH.clock_noacc
#print axioms PvsNP.LoopInstantiateH.clock_norej
#print axioms PvsNP.LoopInstantiateH.hand_run
#print axioms PvsNP.LoopInstantiateH.hand_noHalt
#print axioms PvsNP.LoopInstantiateH.loopTM_concrete_round
#print axioms PvsNP.LoopInstantiateH.loopTM_concrete_run
#print axioms PvsNP.LoopInstantiateH.loopTM_concrete_noHalt

end LoopInstantiateH
end PvsNP
