import PvsNP.PSPACEHalting

/-!
# E5 · 限步模拟器：把 `PSPACEVerdictSim` 拆成三条可核查的账

`PSPACEHalting.lean` 把 `PSPACE ⊆ DSPACEStrict` 压到一条机器义务 `VerdictSimulates`：
对每台 `SpaceDecider s`，要造一台**全停机**的多项式空间机 `N`，判定与 `s.M` 在
`s` 自己的预算下逐点相同。

本文件不动 `VerdictSimulates` 的定义（那是 `PSPACEHalting.lean` 的），只做两件事：

## 一、把这条义务拆成三条**分开可查**的账（`StepTrace`）

模拟器要做的事其实只有三件，每件都能单独验证、单独构造：

1. **轨迹账**（`trace`）：`N` 每跑 `L` 步（`L` 是「一个模拟步用几步」的常数，`0 < L`）
   就复现 `s.M` 的一步：`N.run (t*L) = f (s.M.run t)`，`f` 是固定映射；
2. **计数停机账**（`halts`）：跑到 `T·L`（`T = configCount`，即「空间 `S` 里所有格局数」）
   时 `N` **已经停机** —— 这是整个缺口真正难的那一条（要计数器）；
3. **空间账**（`spaceLe`）：`N` 从第 0 步到 `T·L` 步，格数都 `≤ n^d' + d'`。

外加两条**语义桥**（`stateProj` / `overflowKill`），把「轨迹」翻译成「判定」：

* 若 `s.M` 全程没超出空间 `S`（即 `acceptsInSpace` 的 `runInSpace` 不会返回 `none`），
  则 `N` 终态的「是不是 accept」与 `s.M` 第 `T` 步的「是不是 accept」等价；
* 若 `s.M` 中途超出空间 `S`（此时 `acceptsInSpace s.M x S = false`，见
  `acceptsInSpace_false_of_overflow`），则 `N` 必须拒绝。

## 二、证明 三条账 ⇒ `VerdictSimulates`

`verdictSimulates_of_stepTrace`：`StepTrace s → VerdictSimulates s`。
关键输入是仓库已有的 `Interp.acceptsInSpace_eq_state`（跑满 `configCount` 步后
「看到的状态」就是答案）和 `Clock.HaltsInSpace` 的两钟换算。

所以缺口从「一整台模拟器」变成「**一台步进器 + 一个计数器**」，
而前半截仓库其实已经证了（`Clock.tableTM_simulates`：`tableTMOf` 走 `t` 步
= 原机走 `t` 步，且带子格数**逐点相等**）；剩下的只有 `ℕ → Fin` 有限化 + 计数停机。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

/-! ## §1 两个算术引理（空间/步数换算的地基） -/

/-- `n^d + d` 对 `d` 单调（`n = 0` 要单独看：`0^0 = 1`）。 -/
theorem pow_add_le_Mbudget {n d d' : ℕ} (h : d ≤ d') : n ^ d + d ≤ n ^ d' + d' := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    cases d with
    | zero =>
      have h1 : (1 : ℕ) ≤ 0 ^ d' + d' := by
        cases d' with
        | zero => simp
        | succ j => rw [Nat.zero_pow (Nat.succ_pos j), Nat.zero_add]; omega
      simpa using h1
    | succ j =>
      rw [Nat.zero_pow (Nat.succ_pos j), Nat.zero_add]
      have hle : d' ≤ 0 ^ d' + d' := Nat.le_add_left d' (0 ^ d')
      omega
  · have h1 : n ^ d ≤ n ^ d' := Nat.pow_le_pow_right hn h
    omega

/-- **步数账**：`configCount k m S * L ≤ configCount K M' S'`。

只要 `L * (k+1) ≤ K`（状态空间按「计数器相位 × 被模拟状态」撑开）、`m ≤ M'`、
`S ≤ S'` 就够了 —— 也就是说「计数器要多花的 `L` 步」被状态数吸收，空间不用多花。
这条是 `trace` 的 `L` 倍步数能塞进 `N` 自己的 `configCount` 里的唯一算术。 -/
theorem configCount_mul_le {k m K M' S S' L : ℕ} (hK : L * (k + 1) ≤ K) (hm : m ≤ M')
    (hS : S ≤ S') :
    configCount k m S * L ≤ configCount K M' S' := by
  unfold configCount
  set Z : ℕ := (S' + 1) * (M' + 1) ^ S' with hZdef
  have hZ : 1 ≤ Z := by
    rw [hZdef]
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos S') (pow_pos (Nat.succ_pos M') S'))
  have hP : (m + 1) ^ S ≤ (M' + 1) ^ S' :=
    le_trans (Nat.pow_le_pow_left (by omega) S) (Nat.pow_le_pow_right (by omega) hS)
  have hX : k * (S + 1) * (m + 1) ^ S ≤ k * Z := by
    rw [hZdef, mul_assoc]
    exact Nat.mul_le_mul_left k (Nat.mul_le_mul (by omega) hP)
  have hX1 : k * (S + 1) * (m + 1) ^ S + 1 ≤ (k + 1) * Z := by
    calc k * (S + 1) * (m + 1) ^ S + 1 ≤ k * Z + Z := Nat.add_le_add hX hZ
      _ = (k + 1) * Z := by rw [Nat.succ_mul]
  have hmain : (k * (S + 1) * (m + 1) ^ S + 1) * L ≤ K * Z := by
    calc (k * (S + 1) * (m + 1) ^ S + 1) * L ≤ ((k + 1) * Z) * L :=
          Nat.mul_le_mul_right L hX1
      _ = L * ((k + 1) * Z) := by ring
      _ = (L * (k + 1)) * Z := by ring
      _ ≤ K * Z := Nat.mul_le_mul_right Z hK
  have hZ' : K * Z = K * (S' + 1) * (M' + 1) ^ S' := by
    rw [hZdef, mul_assoc]
  rw [hZ'] at hmain
  omega

/-! ## §2 三条账的打包（`StepTrace`） -/

/-- `s.M` 在输入 `x` 上的空间预算 `|x|^d + d`。 -/
def Mbudget (s : SpaceDecider) (x : List Bool) : ℕ := x.length ^ s.d + s.d

/-- 空间 `S` 内的格局总数（`Interp`/`SpaceSim` 的 `configCount`）。 -/
def Tbudget (s : SpaceDecider) (x : List Bool) : ℕ := configCount s.k s.m (Mbudget s x)

/-- **限步模拟的三条账**（比 `VerdictSimulates` 更细：只谈轨迹、停机时刻、格数，
不谈 `acceptsInSpace` 那个打包谓词）。

字段按「谁负责」分组：

* `L, hL, f, trace` —— **步进器**：`N` 的 `t*L` 步复现 `s.M` 的 `t` 步；
* `halts` —— **计数器**：`T·L` 步时 `N` 已经停机；
* `spaceLe` —— **布局**：`N` 前 `T·L` 步不超 `n^d' + d'`；
* `stateProj` / `overflowKill` —— **语义桥**：把「终态是不是 accept」翻成判定。 -/
structure StepTrace (s : SpaceDecider) where
  /-- 模拟器的状态数 -/
  K : ℕ
  /-- 模拟器的字母表大小 -/
  M' : ℕ
  /-- 模拟器本体 -/
  N : TM (Fin K) (Fin M')
  /-- 一个模拟步要用几步（计数器/布局带来的常数） -/
  L : ℕ
  hL : 0 < L
  /-- 轨迹映射：`s.M` 的格局 ↦ `N` 的格局 -/
  f : Cfg (Fin s.k) (Fin s.m) → Cfg (Fin K) (Fin M')
  /-- 模拟器的空间指数（可以随便抬大，只要能吸收 `L` 倍步数与 `s.d`） -/
  d' : ℕ
  /-- 状态数要能装下「计数器相位 × 被模拟状态」 -/
  hK : L * (s.k + 1) ≤ K
  /-- 字母表不缩水 -/
  hm : s.m ≤ M'
  /-- 空间指数不缩水（保证 `S ≤ S'`，见 `pow_add_le`） -/
  hd : s.d ≤ d'
  /-- **轨迹账**：`t ≤ T` 时，`N` 的 `t*L` 步就是 `s.M` 的 `t` 步的像 -/
  trace : ∀ (x : List Bool) (t : ℕ), t ≤ Tbudget s x →
    N.run (t * L) (N.init x) = f (s.M.run t (s.M.init x))
  /-- **计数停机账**：跑满 `T·L` 步时已经停机（这是真正要造计数器的那条） -/
  halts : ∀ x : List Bool, N.halted (N.run (Tbudget s x * L) (N.init x))
  /-- **空间账**：前 `T·L` 步格数都 `≤ |x|^d' + d'` -/
  spaceLe : ∀ (x : List Bool) (i : ℕ), i ≤ Tbudget s x * L →
    (N.run i (N.init x)).space ≤ x.length ^ d' + d'
  /-- **语义桥（正常分支）**：`s.M` 全程不超空间时，终态 accept 与否一致 -/
  stateProj : ∀ x : List Bool,
    (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      ((N.run (Tbudget s x * L) (N.init x)).state = N.accept ↔
        (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept)
  /-- **语义桥（溢出分支）**：`s.M` 中途超空间时 `N` 必须拒绝 -/
  overflowKill : ∀ x : List Bool,
    ¬ (∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x) →
      (N.run (Tbudget s x * L) (N.init x)).state ≠ N.accept

/-! ## §3 溢出 ⇒ 判定为假

`acceptsInSpace` 在 `runInSpace` 返回 `none`（中途超空间）时就是 `false`。
把它写成一条独立引理，`StepTrace` 的溢出分支要用。 -/

/-- `runInSpace` 只要出现 `some`，前 `t` 步就都不超空间（`Interp.runInSpace_run_of_some`）
—— 取逆否：有一步超空间，`runInSpace` 就是 `none`。 -/
theorem runInSpace_eq_none_of_overflow {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ)
    (h : ¬ ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S) :
    M.runInSpace S (configCount k m S) (M.init x) = none := by
  by_contra hne
  cases hv : M.runInSpace S (configCount k m S) (M.init x) with
  | none => exact hne hv
  | some c => exact h (runInSpace_run_of_some M S _ (M.init x) hv).2

/-- **溢出 ⇒ 拒绝**：`s.M` 中途超出空间 `S` 时，`acceptsInSpace` 就是 `false`。 -/
theorem acceptsInSpace_false_of_overflow {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    (S : ℕ) (h : ¬ ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S) :
    acceptsInSpace M x S = false := by
  unfold acceptsInSpace TM.acceptsInSpaceBound
  rw [runInSpace_eq_none_of_overflow M x S h]

/-! ## §4 主定理：三条账 ⇒ `VerdictSimulates` -/

/-- **三条账 ⇒ 限步模拟**。

证明骨架（两条分支都只用到 `acceptsInSpace_eq_state`）：

* 取 `S = |x|^d+d`、`S' = |x|^d'+d'`、`T = configCount s.k s.m S`；
* `T·L ≤ configCount K M' S'`（`configCount_mul_le` + `S ≤ S'`，`pow_add_le`）；
* 停机：`HaltsInSpace N x S'` 由「`T·L` 步内停机 + 空间不超」加两钟换算给出；
* 判定：`N` 跑到 `configCount K M' S'` 时已经（在 `T·L` 步）停机，之后定住，
  所以它「看到的状态」= `f (s.M.run T)` 的状态；再按 `s.M` 是否溢出分两支，
  分别用 `stateProj` / `overflowKill` + `acceptsInSpace_false_of_overflow`。 -/
theorem verdictSimulates_of_stepTrace {s : SpaceDecider} (h : StepTrace s) :
    VerdictSimulates s := by
  obtain ⟨K, M', N, L, hL, _f, d', hK, hm, hd, htrace, hhalts, hspace, hstate, hover⟩ := h
  refine ⟨K, M', N, d', ?_, ?_⟩
  · -- 停机账
    intro x
    have hSS : Mbudget s x ≤ x.length ^ d' + d' := pow_add_le_Mbudget hd
    have hfit : Tbudget s x * L ≤ configCount K M' (x.length ^ d' + d') :=
      configCount_mul_le hK hm hSS
    exact haltsInSpace_of_haltsInTime N x hfit (hhalts x) (fun i hi => hspace x i hi)
  · -- 判定账
    intro x
    have hSS : Mbudget s x ≤ x.length ^ d' + d' := pow_add_le_Mbudget hd
    have hfit : Tbudget s x * L ≤ configCount K M' (x.length ^ d' + d') :=
      configCount_mul_le hK hm hSS
    -- `N` 的空间账一直延长到它自己的 `configCount`（停机后定住，格数不变）
    have hspN : ∀ i ≤ configCount K M' (x.length ^ d' + d'),
        (N.run i (N.init x)).space ≤ x.length ^ d' + d' := by
      intro i hi
      by_cases hle : i ≤ Tbudget s x * L
      · exact hspace x i hle
      · rw [TM.run_stable N (hhalts x) (by omega)]
        exact hspace x (Tbudget s x * L) le_rfl
    have haccN : acceptsInSpace N x (x.length ^ d' + d')
        = decide ((N.run (configCount K M' (x.length ^ d' + d')) (N.init x)).state = N.accept) :=
      acceptsInSpace_eq_state N x (x.length ^ d' + d') (configCount K M' (x.length ^ d' + d'))
        le_rfl hspN
    have hrunN : N.run (configCount K M' (x.length ^ d' + d')) (N.init x)
        = N.run (Tbudget s x * L) (N.init x) :=
      TM.run_stable N (hhalts x) hfit
    by_cases hov : ∀ i ≤ Tbudget s x, (s.M.run i (s.M.init x)).space ≤ Mbudget s x
    · -- 正常分支：`s.M` 全程不超空间
      have haccM : acceptsInSpace s.M x (x.length ^ s.d + s.d)
          = decide ((s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept) :=
        acceptsInSpace_eq_state s.M x (Mbudget s x) (Tbudget s x) le_rfl hov
      rw [haccN, haccM, hrunN]
      rw [decide_eq_decide.mpr (hstate x hov)]
    · -- 溢出分支：两边都拒
      have hfalseM : acceptsInSpace s.M x (x.length ^ s.d + s.d) = false :=
        acceptsInSpace_false_of_overflow s.M x (Mbudget s x) hov
      have hfalseN : acceptsInSpace N x (x.length ^ d' + d') = false := by
        rw [haccN, hrunN]
        simp [hover x hov]
      rw [hfalseM, hfalseN]

/-! ## §5 缺口的最细形态与总线 -/

/-- **本卡片的最细缺口**：每台 `SpaceDecider` 都有一条 `StepTrace`。

它比 `VerdictSimulates` 细，因为：
* 谈的是 `run`（轨迹）而不是 `acceptsInSpace`（打包谓词）；
* 把「步进」「计数停机」「空间」「语义桥」四件事**分开**列账，
  其中「步进」仓库已证（`Clock.tableTM_simulates`），只剩「计数停机」与 `ℕ → Fin` 有限化。 -/
def StepSimGap : Prop := ∀ s : SpaceDecider, Nonempty (StepTrace s)

/-- **最细缺口 ⇒ `PSPACEVerdictSim`**。 -/
theorem pspaceVerdictSim_of_stepSimGap (h : StepSimGap) : PSPACEVerdictSim :=
  fun s => verdictSimulates_of_stepTrace (Classical.choice (h s))

/-- **缺口到底缺什么**：只要被模拟机自己在预算内停机，`VerdictSimulates` 就是免费的
（取 `N := s.M`、`d' := s.d`，判定逐字相等）。

所以 `PSPACEVerdictSim` 的全部内容就是「把**可能永不停机**的机器换成**全停机**的机器」，
其余部分（接受语义、空间预算）一个字都不用改。 -/
theorem verdictSimulates_of_halting (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) : VerdictSimulates s :=
  ⟨s.k, s.m, s.M, s.d, h, fun _ => Iff.rfl⟩

/-- 推论：如果全 `PSPACE` 见证机都真停机，则 `PSPACEVerdictSim` 直接成立。 -/
theorem pspaceVerdictSim_of_all_halting
    (h : ∀ (s : SpaceDecider) (x : List Bool), HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    PSPACEVerdictSim :=
  fun s => verdictSimulates_of_halting s (h s)

/-! ## §6 步进那一半：仓库已经证了（`ℕ` 层面）

`Clock.tableTMOf M d : TM ℕ ℕ` 是把转移表放进 `δ` 的**值层面**解释器：
`Clock.tableTM_simulates` 说它走 `t` 步 = 原机走 `t` 步、格数**逐点相等**、停机同真同假。

把这三条照 `StepTrace` 的字段排一遍，就是「`L = 1`、`f = castCfg`」的轨迹账；
差的两条只有：(a) `ℕ` 状态/符号 → `Fin K, Fin M'`（有限化，`Finitize.lean` 已有骨架，
但要求字母表是 `ΓH = Fin 10`）；(b) 计数器（`Counter.incTM` 是加一的样板）。 -/

/-- 轨迹账（`ℕ` 层面，已证）：`tableTMOf` 走 `t` 步 = 原机走 `t` 步的抹索引。 -/
theorem nLevel_trace {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool) (t : ℕ) :
    (tableTMOf M d).run t ((tableTMOf M d).init x) = castCfg (M.run t (M.init x)) :=
  tableTM_run_init M d x t

/-- 空间账（`ℕ` 层面，已证，而且是**等式**不是上界）。 -/
theorem nLevel_space {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool) (t : ℕ) :
    ((tableTMOf M d).run t ((tableTMOf M d).init x)).space = (M.run t (M.init x)).space :=
  tableTM_run_space_eq_init M d x t

/-- 停机账（`ℕ` 层面，已证）：两边停机同真同假。 -/
theorem nLevel_halts_iff {k m : ℕ} (M : TM (Fin k) (Fin m)) (d : ℕ) (x : List Bool) (t : ℕ) :
    (tableTMOf M d).halted ((tableTMOf M d).run t ((tableTMOf M d).init x))
      ↔ M.halted (M.run t (M.init x)) :=
  tableTM_halts_iff M d x t

/-! ## §7 计数器零件：二进制减一（低位在头下，向右借位）

`Counter.incTM` 是「加一」的样板。这里补它对偶的那半：减一。

* `1 → 0`，停（接受）；
* `0 → 1`，向右借位（下一位继续）；
* 走到空白（计数器本来就是 0）→ 下溢，进拒绝态。

两条硬账：**(a) 总是停**（一次右移扫，`j+2` 步内撞上 `1` 或空白）；
**(b) 空间只按 `step_space_le` 的通用速率涨**（`run i` 的格数 `≤ 起始 + i`），
没有「编码膨胀」那种额外开销。 -/

/-- 减一机器：低位在头下，向右借位。字母表与 `incTM` 一致（`Option Bool`）。 -/
def decTM : TM (Fin 3) (Option Bool) where
  start := 0
  accept := 1
  reject := 2
  blank := none
  inp := some
  δ := fun q g =>
    if q = 0 then
      match g with
      | some true => (1, some false, Dir.stay)
      | some false => (0, some true, Dir.right)
      | none => (2, none, Dir.stay)
    else (q, g, Dir.stay)

/-- 头下是 1：一步变 0，完成（接受）。 -/
theorem decTM_step_one (L R : List (Option Bool)) :
    decTM.run 1 ⟨0, L, some true, R⟩ = ⟨1, L, some false, R⟩ := by
  simp [TM.run, TM.step, TM.halted, decTM, TM.move]

/-- 头下是 0、右边还有格子：写 1，向右进一位（继续借位）。 -/
theorem decTM_step_zero (L : List (Option Bool)) (g : Option Bool) (R : List (Option Bool)) :
    decTM.run 1 ⟨0, L, some false, g :: R⟩ = ⟨0, some true :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, decTM, TM.move]

/-- 头下是 0、右边没了：写 1、向右出一格（空白），下一步必然下溢。 -/
theorem decTM_step_zero_end (L : List (Option Bool)) :
    decTM.run 1 ⟨0, L, some false, []⟩ = ⟨0, some true :: L, none, []⟩ := by
  simp [TM.run, TM.step, TM.halted, decTM, TM.move]

/-- 头下是空白：下溢，进拒绝态。 -/
theorem decTM_step_blank (L R : List (Option Bool)) :
    decTM.run 1 ⟨0, L, none, R⟩ = ⟨2, L, none, R⟩ := by
  simp [TM.run, TM.step, TM.halted, decTM, TM.move]

/-- **减一总是停（有位可借）**：`0^{j+1} 1 rest`（头在最低位的 0 上）跑 `j+2` 步进接受态。 -/
theorem decTM_hit_halted : ∀ (j : ℕ) (L R : List (Option Bool)),
    decTM.halted (decTM.run (j + 2) ⟨0, L, some false,
      List.replicate j (some false) ++ some true :: R⟩)
  | 0, L, R => by
      have hc : (⟨0, L, some false, List.replicate 0 (some false) ++ some true :: R⟩ :
          Cfg (Fin 3) (Option Bool)) = ⟨0, L, some false, some true :: R⟩ := by simp
      rw [hc, show (0 + 2 : ℕ) = 1 + 1 by omega, TM.run_add, decTM_step_zero L (some true) R,
        decTM_step_one]
      exact Or.inl rfl
  | j + 1, L, R => by
      have hc : (⟨0, L, some false, List.replicate (j + 1) (some false) ++ some true :: R⟩ :
          Cfg (Fin 3) (Option Bool))
          = ⟨0, L, some false, some false :: (List.replicate j (some false) ++ some true :: R)⟩ := by
        rw [List.replicate_succ, List.cons_append]
      rw [hc, show (j + 1 + 2 : ℕ) = 1 + (j + 2) by omega, TM.run_add,
        decTM_step_zero L (some false) (List.replicate j (some false) ++ some true :: R)]
      exact decTM_hit_halted j (some true :: L) R

/-- **减一总是停（下溢）**：`0^{j+1}`（头在最低位 0 上、全是 0）跑 `j+2` 步进拒绝态。 -/
theorem decTM_end_halted : ∀ (j : ℕ) (L : List (Option Bool)),
    decTM.halted (decTM.run (j + 2) ⟨0, L, some false, List.replicate j (some false)⟩)
  | 0, L => by
      have hc : (⟨0, L, some false, List.replicate 0 (some false)⟩ :
          Cfg (Fin 3) (Option Bool)) = ⟨0, L, some false, []⟩ := by simp
      rw [hc, show (0 + 2 : ℕ) = 1 + 1 by omega, TM.run_add, decTM_step_zero_end,
        decTM_step_blank]
      exact Or.inr rfl
  | j + 1, L => by
      have hc : (⟨0, L, some false, List.replicate (j + 1) (some false)⟩ :
          Cfg (Fin 3) (Option Bool))
          = ⟨0, L, some false, some false :: List.replicate j (some false)⟩ := by
        rw [List.replicate_succ]
      rw [hc, show (j + 1 + 2 : ℕ) = 1 + (j + 2) by omega, TM.run_add,
        decTM_step_zero L (some false) (List.replicate j (some false))]
      exact decTM_end_halted j (some true :: L)

/-- **空间账**：`decTM` 跑 `i` 步，格数 `≤ 起始 + i`（通用 `step_space_le` 逐层累加）。 -/
theorem decTM_run_space_le : ∀ (i : ℕ) (c : Cfg (Fin 3) (Option Bool)),
    (decTM.run i c).space ≤ c.space + i
  | 0, c => by simp [TM.run]
  | i + 1, c => by
      have h1 : (decTM.run i (decTM.step c)).space ≤ (decTM.step c).space + i :=
        decTM_run_space_le i (decTM.step c)
      have h2 : (decTM.step c).space ≤ c.space + 1 := step_space_le decTM c
      have he : (decTM.run (i + 1) c).space = (decTM.run i (decTM.step c)).space := rfl
      rw [he]
      omega

/-- **计数器零件总结**：两种规范形状（有位可借 / 下溢）都在 `j+2` 步内停机，
且全程格数 `≤ 起始 + (j+2)`。复合时这一段直接吃这张卡。 -/
theorem decTM_halts_counter (j : ℕ) (L R : List (Option Bool)) :
    (∃ t ≤ j + 2, decTM.halted (decTM.run t ⟨0, L, some false,
        List.replicate j (some false) ++ some true :: R⟩) ∧
      (decTM.run t ⟨0, L, some false,
        List.replicate j (some false) ++ some true :: R⟩).space ≤
        (⟨0, L, some false, List.replicate j (some false) ++ some true :: R⟩ :
          Cfg (Fin 3) (Option Bool)).space + (j + 2)) ∧
    (∃ t ≤ j + 2, decTM.halted (decTM.run t ⟨0, L, some false,
        List.replicate j (some false)⟩) ∧
      (decTM.run t ⟨0, L, some false, List.replicate j (some false)⟩).space ≤
        (⟨0, L, some false, List.replicate j (some false)⟩ :
          Cfg (Fin 3) (Option Bool)).space + (j + 2)) :=
  ⟨⟨j + 2, le_rfl, decTM_hit_halted j L R, decTM_run_space_le (j + 2) _⟩,
   ⟨j + 2, le_rfl, decTM_end_halted j L, decTM_run_space_le (j + 2) _⟩⟩

/-! ## §8 结构不自相矛盾：真停机机上 `StepTrace` 现成可造

`StepTrace` 有一堆界面条件（`hK` / `hm` / `hd`），要说明它们**不互相打架**、
不是把缺口「定义成空」：只要被模拟机自己真停机，取 `N := padTM s.M`（垫一个状态）、
`L := 1`、`d' := s.d`，五条账全部由 `mapTM_*` / `padTM_*` 免费给出。

副产品：`StepTrace` 是 `VerdictSimulates` 的**充分条件**（§4）且**在停机机上可满足**（本节），
所以它把缺口精确地钉在「可能永不停机」那一块。 -/

/-- `Fin.castLE` 单射（`padTM` 的状态嵌入不合并状态）。 -/
theorem finPad_fwd_inj {k K : ℕ} (h : k ≤ K) :
    Function.Injective (Fin.castLE h : Fin k → Fin K) :=
  fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)

/-- **真停机的机器自带 `StepTrace`**：缺口只在「可能永不停机」的机器上。 -/
theorem stepTrace_of_halting (s : SpaceDecider)
    (h : ∀ x : List Bool, HaltsInSpace s.M x (x.length ^ s.d + s.d)) :
    Nonempty (StepTrace s) := by
  classical
  have hk : s.k ≤ s.k + 1 := Nat.le_succ _
  have hm : s.m ≤ s.m := le_rfl
  -- 垫过的机器逐点复现原机器
  have hrun : ∀ (x : List Bool) (i : ℕ),
      (padTM s.M hk hm).run i ((padTM s.M hk hm).init x)
        = mapCfg (finPad hk (Nat.zero_lt_of_lt s.M.start.isLt))
            (finPad hm (Nat.zero_lt_of_lt s.M.blank.isLt)) (s.M.run i (s.M.init x)) := by
    intro x i
    have hinit := mapTM_init (rq := finPad hk (Nat.zero_lt_of_lt s.M.start.isLt))
      (rg := finPad hm (Nat.zero_lt_of_lt s.M.blank.isLt)) s.M x
    have hrun' := mapTM_run (rq := finPad hk (Nat.zero_lt_of_lt s.M.start.isLt))
      (rg := finPad hm (Nat.zero_lt_of_lt s.M.blank.isLt)) s.M i (s.M.init x)
    show (mapTM _ _ s.M).run i ((mapTM _ _ s.M).init x) = _
    rw [hinit, hrun']
  -- 停机数据
  have hdata : ∀ x : List Bool, ∃ t ≤ Tbudget s x,
      s.M.halted (s.M.run t (s.M.init x)) ∧
      ∀ i ≤ t, (s.M.run i (s.M.init x)).space ≤ Mbudget s x := by
    intro x
    obtain ⟨t, ht, hhalt, hspace⟩ :=
      (haltsInSpace_iff_steps s.M x (Mbudget s x)).1 (h x)
    exact ⟨t, ht, hhalt, hspace⟩
  refine ⟨{
    K := s.k + 1
    M' := s.m
    N := padTM s.M hk hm
    L := 1
    hL := by omega
    f := mapCfg (finPad hk (Nat.zero_lt_of_lt s.M.start.isLt))
      (finPad hm (Nat.zero_lt_of_lt s.M.blank.isLt))
    d' := s.d
    hK := by omega
    hm := le_rfl
    hd := le_rfl
    trace := ?_
    halts := ?_
    spaceLe := ?_
    stateProj := ?_
    overflowKill := ?_ }⟩
  · -- trace
    intro x t _
    rw [hrun x (t * 1), Nat.mul_one]
  · -- halts
    intro x
    obtain ⟨t, ht, hhalt, -⟩ := hdata x
    have hT : s.M.halted (s.M.run (Tbudget s x) (s.M.init x)) := by
      rw [TM.run_stable s.M hhalt ht]
      exact hhalt
    rw [hrun x (Tbudget s x * 1), Nat.mul_one]
    exact (mapTM_halted (finPad hk (Nat.zero_lt_of_lt s.M.start.isLt))
      (finPad hm (Nat.zero_lt_of_lt s.M.blank.isLt)) s.M _).2 hT
  · -- spaceLe
    intro x i hi
    rw [Nat.mul_one] at hi
    obtain ⟨t, ht, hhalt, hspace⟩ := hdata x
    rw [hrun x i, mapCfg_space]
    by_cases hit : i ≤ t
    · exact hspace i hit
    · rw [TM.run_stable s.M hhalt (by omega)]
      exact hspace t le_rfl
  · -- stateProj
    intro x _
    obtain ⟨t, ht, hhalt, -⟩ := hdata x
    rw [hrun x (Tbudget s x * 1), Nat.mul_one, mapCfg_state]
    show Fin.castLE hk (s.M.run (Tbudget s x) (s.M.init x)).state
        = Fin.castLE hk s.M.accept ↔
      (s.M.run (Tbudget s x) (s.M.init x)).state = s.M.accept
    exact ⟨fun hh => finPad_fwd_inj hk hh, fun hh => by rw [hh]⟩
  · -- overflowKill
    intro x hov
    obtain ⟨t, ht, hhalt, hspace⟩ := hdata x
    exact absurd (fun i hi => by
      by_cases hit : i ≤ t
      · exact hspace i hit
      · rw [TM.run_stable s.M hhalt (by omega)]
        exact hspace t le_rfl) hov

end PvsNP

#print axioms PvsNP.pow_add_le_Mbudget
#print axioms PvsNP.configCount_mul_le
#print axioms PvsNP.runInSpace_eq_none_of_overflow
#print axioms PvsNP.acceptsInSpace_false_of_overflow
#print axioms PvsNP.verdictSimulates_of_stepTrace
#print axioms PvsNP.pspaceVerdictSim_of_stepSimGap
#print axioms PvsNP.verdictSimulates_of_halting
#print axioms PvsNP.pspaceVerdictSim_of_all_halting
#print axioms PvsNP.nLevel_trace
#print axioms PvsNP.nLevel_space
#print axioms PvsNP.nLevel_halts_iff
#print axioms PvsNP.decTM_hit_halted
#print axioms PvsNP.decTM_end_halted
#print axioms PvsNP.decTM_run_space_le
#print axioms PvsNP.decTM_halts_counter
#print axioms PvsNP.finPad_fwd_inj
#print axioms PvsNP.stepTrace_of_halting
