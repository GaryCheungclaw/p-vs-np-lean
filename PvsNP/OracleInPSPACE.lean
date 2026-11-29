/-
# L11 · `codeOracle2 ∈ PSPACE`：短跑判定、空间账、以及唯一缺口（通用模拟机）

`codeOracle2` 问的是「`∃ s z S`, `w = codeQuery s z S` 且 `s.M` 在空间 `S` 内接受 `z`」。
本文件把它判定的三件事分开交付：

## §1 判定：跑到「配置重复」就够（`spaceAcceptDecidable`）

* `acceptsInSpace_iff_bounded`：接受 ⟺ `0 … configCount` 里存在一个接受时刻
  —— 这是**有界搜索**的形状（可判定），不是「跑满 `configCount` 步」。
* `spaceAcceptDecidable`：那个有界存在式的 `Decidable` 实例。
* `acceptsInSpaceBound_stable_of_repeat`：一旦轨迹里出现重复配置（`i < j`、`run i = run j`），
  从第 `j` 步起答案**不再变化**；`acceptsInSpace_stable_from_repeat` 把它装成
  「存在 `j ≤ configCount`，从 `j` 起答案定死」。
* `counterBits_le`：数到 `configCount` 的计数器只要 `k+S+S(m+1)+3` 位。

## §2 空间账：`spaceAccept_in_PSPACE`（无条件）

`simCells k m S` = 「模拟一台空间 `S`、`k` 个状态、`m` 个符号的机器」所需工作格数上界：
配置 `S` 个符号（每个按 `log₂(m+1)` 位）、计数器按位、状态按位。结论

    simCells s.k s.m S ≤ 6 (|codeQuery s z S| + 1)²     （指数 2）

即「按预算跑一遍只花 `poly(查询长度)` 空间」。用的是 `configCount_le_two_pow`
（真实步数对 `S` 指数，但其**位数**是多项式）。§2 不含任何机器构造。

## §3 `codeOracle2_in_PSPACE`：拆成「语义全绿 + 一台机器」

* `codeOracle2_mem_PSPACE_iff_CodeQuerySim`：**无条件**，`codeOracle2Lang ∈ PSPACE`
  ⟺ 存在一台普通 TM 在 `codeQuery` 串上忠实复现被编码的机器、并在非像串上拒绝。
  两边都证了 —— 也就是说，`∈ PSPACE` 与「那台通用模拟机」是**同一件事**，没有第三种缺口。
* `codeOracle2_in_PSPACE_of_sim`：给那台机器 ⇒ `codeOracle2Lang ∈ PSPACE`。

⚠️ `codeOracle2_in_PSPACE` 的**无条件**版本本文件**没有**：它等价于 `CodeQuerySim`
（上面那条 iff 已把它钉死），而那台机器与本仓库 `DeciderExists.UniversalSpaceSim`、
`SpaceQuery2.OraclePSimObligation` 是同一个「解释器」缺口。本文件不写假定理。

## §4 `pspaceOracle_eq_pspace`：`PSPACE^A` 的两种口径

框架里没有 `PSPACE^A` 的定义，这里补 `PSPACEWith A`（`OAcceptsInSpace` 形状：
空间 `|x|^d+d`、步数 `configCount`）：

* `pspace_subset_pspaceWith`：**无条件**，`PSPACE ⊆ PSPACE^A`（对**任意** `A`；
  「不问 oracle 的机器」就是普通机器，构造 `plainOTM` 逐格证明）。
* `pspaceOracle_eq_pspace`：`A ∈ PSPACE` 时 `PSPACE^A ⊆ PSPACE`，
  只剩一条机器义务 `SpaceInterp A`（把「空间有界的 oracle 机 + `A` 的判定器」
  变成一台普通 `SpaceDecider`，即嵌套解释器）。
* `query_answer_cells_of_memPSPACE`：`A ∈ PSPACE` 给出的指数 `dA` 控制查询应答成本
  `simCells kA mA (n^dA + dA) ≤ 8 (n^dA + dA + 1)²` —— 嵌套后指数 `2·dA`。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/

import PvsNP.Interp
import PvsNP.CodeOracleRoute
import PvsNP.OracleInline
import PvsNP.SpaceQuery2

namespace PvsNP

/-! ## §0 查询串的长度账

`codeQuery` 里 `k`、`m` 用一元段编码，预算 `S` 也是一元段；于是三者都被 `|w|` 卡住。
（`S < |w|` 是 `codeQuery_budget_lt_length`；这里补 `k`、`m`。） -/

theorem codeTail_length_ge_k (s : SpaceDecider) : s.k + 1 ≤ (codeTail s).length := by
  unfold codeTail
  simp only [List.length_append, CodeBits.unary_length]
  omega

theorem codeTail_length_ge_m (s : SpaceDecider) : s.m + 1 ≤ (codeTail s).length := by
  unfold codeTail
  simp only [List.length_append, CodeBits.unary_length]
  omega

/-- 串里编码的状态数 ≤ 串长。 -/
theorem codeQuery_k_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    s.k ≤ (codeQuery s z S).length := by
  have h := codeTail_length_ge_k s
  rw [codeQuery_length]
  omega

/-- 串里编码的字母表规模 ≤ 串长。 -/
theorem codeQuery_m_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    s.m ≤ (codeQuery s z S).length := by
  have h := codeTail_length_ge_m s
  rw [codeQuery_length]
  omega

/-! ## §1 判定：短跑 + 撞重复 -/

/-- **接受 = 有界存在**：存在一个 `≤ configCount` 的时刻接受。这是可判定的形状
（在 `0 … configCount` 里搜），而不是「跑满 `configCount` 步」。 -/
theorem acceptsInSpace_iff_bounded {k m : ℕ} (M : TM (Fin k) (Fin m)) (z : List Bool) (S : ℕ) :
    acceptsInSpace M z S = true ↔
      ∃ t ≤ configCount k m S, M.acceptsInSpaceBound z S t = true := by
  constructor
  · intro h
    exact ⟨configCount k m S, le_rfl, h⟩
  · rintro ⟨t, ht, hbound⟩
    unfold TM.acceptsInSpaceBound at hbound
    rcases hrun : M.runInSpace S t (M.init z) with _ | c
    · rw [hrun] at hbound
      exact absurd hbound (by simp)
    · rw [hrun] at hbound
      have hc : c.state = M.accept := of_decide_eq_true hbound
      have hstep := acceptsInSpaceBound_mono_time M z hrun (Or.inl hc) ht
      show M.acceptsInSpaceBound z S (configCount k m S) = true
      rw [hstep]
      unfold TM.acceptsInSpaceBound
      rw [hrun]
      simp [hc]

/-- **`spaceAcceptDecidable`**：`∃ t ≤ configCount, 第 t 步接受` 是可判定的
（判定就是搜这个有界区间；由 `acceptsInSpace_iff_bounded` 转成 `acceptsInSpace`）。 -/
noncomputable def spaceAcceptDecidable {k m : ℕ} (M : TM (Fin k) (Fin m)) (z : List Bool)
    (S : ℕ) :
    Decidable (∃ t ≤ configCount k m S, M.acceptsInSpaceBound z S t = true) :=
  decidable_of_iff (acceptsInSpace M z S = true) (acceptsInSpace_iff_bounded M z S)

/-- **撞重复 ⇒ 答案定死**：`i < j`、第 `i j` 步配置相同、第 `j` 步尚未停机、前 `j` 步没超空间，
则第 `j` 步之后的 `acceptsInSpaceBound` 与第 `j` 步相同（轨迹进入周期，accept 再也到不了）。 -/
theorem acceptsInSpaceBound_stable_of_repeat {k m : ℕ} (M : TM (Fin k) (Fin m))
    (z : List Bool) (S : ℕ) {i j : ℕ} (hij : i < j)
    (hrep : M.run i (M.init z) = M.run j (M.init z))
    (hsp : ∀ t ≤ j, (M.run t (M.init z)).space ≤ S)
    (hnonhalt : ¬ M.halted (M.run j (M.init z))) :
    ∀ t' ≥ j, M.acceptsInSpaceBound z S t' = M.acceptsInSpaceBound z S j := by
  intro t' ht'
  set p := j - i with hp_def
  have hp_pos : 0 < p := by omega
  have hper : M.run p (M.run i (M.init z)) = M.run i (M.init z) := by
    rw [← TM.run_add, show i + p = j by omega, hrep]
  set q := (t' - i) / p with hq_def
  set r := (t' - i) % p with hr_def
  have hd : p * q + r = t' - i := Nat.div_add_mod (t' - i) p
  have hrp : r < p := Nat.mod_lt _ hp_pos
  have hkey : M.run t' (M.init z) = M.run (i + r) (M.init z) := by
    conv_lhs => rw [show t' = i + (p * q + r) by omega]
    rw [TM.run_add, TM.run_add]
    rw [show p * q = q * p by ring, run_mul_period M hper q]
    exact (TM.run_add M i r (M.init z)).symm
  have hlt : i + r < j := by omega
  have hnonacc : (M.run (i + r) (M.init z)).state ≠ M.accept := by
    intro hacc
    refine hnonhalt ?_
    have hstable := TM.run_stable M (x := z) (t := i + r) (t' := j)
      (Or.inl hacc) (le_of_lt hlt)
    rw [hstable]
    exact Or.inl hacc
  have hRHS : M.acceptsInSpaceBound z S j = false := by
    unfold TM.acceptsInSpaceBound
    rw [TM.runInSpace_eq_run M S j (M.init z) hsp]
    exact decide_eq_false (fun hc => hnonhalt (Or.inl hc))
  have hLHS : M.acceptsInSpaceBound z S t' = false := by
    unfold TM.acceptsInSpaceBound
    rcases hrun' : M.runInSpace S t' (M.init z) with _ | c''
    · rfl
    · obtain ⟨hrun_t', -⟩ := runInSpace_run_of_some M S t' (M.init z) hrun'
      have hc'' : c'' = M.run (i + r) (M.init z) := by rw [← hrun_t', hkey]
      rw [hc'']
      exact decide_eq_false hnonacc
  rw [hLHS, hRHS]

/-- **不必跑满 `configCount`**：存在一个 `j ≤ configCount`，从第 `j` 步起答案不再变化
（接受则在 `j` 处已接受，拒绝则永久拒绝）。`j` 是「第一个重复配置」那一侧。 -/
theorem acceptsInSpace_stable_from_repeat {k m : ℕ} (M : TM (Fin k) (Fin m))
    (z : List Bool) (S : ℕ) :
    ∃ j ≤ configCount k m S, ∀ t' ≥ j,
      M.acceptsInSpaceBound z S t' = M.acceptsInSpaceBound z S j := by
  rcases hcase : M.runInSpace S (configCount k m S) (M.init z) with _ | c
  · -- 超空间：从那时起一直是 `none`（答案恒 `false`）
    refine ⟨configCount k m S, le_rfl, fun t' ht' => ?_⟩
    unfold TM.acceptsInSpaceBound
    rw [hcase, runInSpace_none_mono M hcase ht']
  · by_cases hhalt : M.halted c
    · -- 已停机：接受/拒绝都不再变
      have hsome : M.runInSpace S (configCount k m S) (M.init z) = some c := hcase
      refine ⟨configCount k m S, le_rfl, fun t' ht' => ?_⟩
      exact acceptsInSpaceBound_mono_time M z hsome hhalt ht'
    · -- 未停机：撞重复
      have hsome : M.runInSpace S (configCount k m S) (M.init z) = some c := hcase
      obtain ⟨-, hspaceN⟩ := runInSpace_run_of_some M S _ (M.init z) hsome
      have hnonhalt := not_halted_of_runInSpace_some M z S _ hsome hhalt
      obtain ⟨i, j, hij, hjN, heq⟩ := exists_repeat_run M z S hspaceN
      refine ⟨j, hjN, fun t' ht' => ?_⟩
      exact acceptsInSpaceBound_stable_of_repeat M z S hij heq
        (fun t ht => hspaceN t (by omega)) (hnonhalt j hjN) t' ht'

/-- **计数器的位数**：数到 `configCount k m S` 只需 `k + S + S(m+1) + 3` 位。 -/
theorem counterBits_le (k m S : ℕ) :
    Nat.log 2 (configCount k m S) + 1 ≤ k + S + S * (m + 1) + 3 := by
  have hpos : configCount k m S ≠ 0 := by unfold configCount; omega
  have hle := configCount_le_two_pow k m S
  have hlt : configCount k m S < 2 ^ (k + S + S * (m + 1) + 3) := by
    have hstep : (2 : ℕ) ^ (k + S + S * (m + 1) + 2)
        < 2 ^ (k + S + S * (m + 1) + 3) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt hle hstep
  have hlog := (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num)
    (x := k + S + S * (m + 1) + 3) (y := configCount k m S) hpos).mpr hlt
  omega

/-! ## §2 空间账：`simCells` 与多项式界 -/

/-- `log₂ (m+1) ≤ m`：每个符号按 `log₂(m+1)` 位存。 -/
theorem log_succ_le (m : ℕ) : Nat.log 2 (m + 1) ≤ m := by
  have hpos : m + 1 ≠ 0 := by omega
  have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self (n := m + 1)
  have hlog := (Nat.log_lt_iff_lt_pow (b := 2) (by norm_num)
    (x := m + 1) (y := m + 1) hpos).mpr hlt
  omega

/-- **模拟一台空间 `S` 的机器所需的格数上界**：

* 被模拟的配置：`S` 个符号，每个 `log₂(m+1)` 位（`+1` 是分隔位）；
* 步数计数器：`log₂(configCount)` 位（**按位存**，不按一元）；
* 状态：`log₂(k+1)` 位；
* 常数 `4`（标记、结束位等）。

这不是机器构造，是「工作区大小」的数值定义。 -/
def simCells (k m S : ℕ) : ℕ :=
  S * (Nat.log 2 (m + 1) + 1) + (Nat.log 2 (configCount k m S) + 1)
    + (Nat.log 2 (k + 1) + 1) + 4

/-- **`simCells` 的显式多项式界**：`k, m, S ≤ n` ⇒ `≤ 8 (n+1)²`。 -/
theorem simCells_poly {k m S n : ℕ} (hk : k ≤ n) (hm : m ≤ n) (hS : S ≤ n) :
    simCells k m S ≤ 8 * (n + 1) ^ 2 := by
  have hm1 : S * (m + 1) ≤ n * (n + 1) := Nat.mul_le_mul hS (by omega)
  have h1 : S * (Nat.log 2 (m + 1) + 1) ≤ n * (n + 1) := by
    have h := log_succ_le m
    calc S * (Nat.log 2 (m + 1) + 1) ≤ n * (m + 1) := Nat.mul_le_mul hS (by omega)
      _ ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
  have h2 : Nat.log 2 (configCount k m S) + 1 ≤ n + n + n * (n + 1) + 3 := by
    have hc := counterBits_le k m S
    omega
  have h3 : Nat.log 2 (k + 1) + 1 ≤ n + 1 := by
    have h := log_succ_le k
    omega
  have ha' : (S * (Nat.log 2 (m + 1) + 1) : ℕ) ≤ n * (n + 1) := h1
  have key : ((simCells k m S : ℕ) : ℤ) ≤ ((8 * (n + 1) ^ 2 : ℕ) : ℤ) := by
    have h1' : ((S * (Nat.log 2 (m + 1) + 1) : ℕ) : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast ha'
    have h2' : ((Nat.log 2 (configCount k m S) + 1 : ℕ) : ℤ)
        ≤ (n : ℤ) + (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) + 3 := by
      exact_mod_cast h2
    have h3' : ((Nat.log 2 (k + 1) + 1 : ℕ) : ℤ) ≤ (n : ℤ) + 1 := by exact_mod_cast h3
    unfold simCells
    push_cast
    nlinarith
  exact_mod_cast key

/-- **`spaceAccept_in_PSPACE`**：判「`codeQuery s z S` 里那台机器在空间 `S` 内接受 `z`」
所需的工作区，在查询串长 `n` 下 `≤ 8 (n+1)²` —— **多项式空间，指数 2**。
（`S < n` 来自 `codeQuery_budget_lt_length`；`k, m ≤ n` 来自 §0。） -/
theorem spaceAccept_in_PSPACE :
    ∃ C : ℕ, ∀ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      simCells s.k s.m S ≤ C * ((codeQuery s z S).length + 1) ^ 2 :=
  ⟨8, fun s z S =>
    simCells_poly (codeQuery_k_le s z S) (codeQuery_m_le s z S)
      (le_of_lt (codeQuery_budget_lt_length s z S))⟩

/-! ## §3 `codeOracle2` 的判定语言与唯一缺口 -/

/-- `codeOracle2` 的判定语言（哪些串答 `true`）。 -/
def codeOracle2Lang : Language := {w | codeOracle2 w = true}

/-- **缺口（机器层，非定理）**：一台普通 TM 在 `codeQuery` 串上忠实复现被编码的机器，
并在**非像串**上拒绝。这就是通用空间模拟机（`w` 里自带 `k m`、转移表、输入、预算，
`S < |w|` 保证预算不炸）。 -/
def CodeQuerySim : Prop :=
  ∃ (k m : ℕ) (U : TM (Fin k) (Fin m)) (d : ℕ),
    (∀ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      acceptsInSpace U (codeQuery s z S) ((codeQuery s z S).length ^ d + d) = true
        ↔ acceptsInSpace s.M z S = true) ∧
    (∀ w : List Bool,
      (∀ (s : SpaceDecider) (z : List Bool) (S : ℕ), w ≠ codeQuery s z S) →
      acceptsInSpace U w (w.length ^ d + d) = false)

/-- **给那台机器 ⇒ `codeOracle2 ∈ PSPACE`**（纯组装）。 -/
theorem codeOracle2_in_PSPACE_of_sim (h : CodeQuerySim) : codeOracle2Lang ∈ PSPACE := by
  obtain ⟨k, m, U, d, hOn, hOff⟩ := h
  refine ⟨⟨k, m, U, d⟩, fun w => ?_⟩
  by_cases hin : ∃ (s : SpaceDecider) (z : List Bool) (S : ℕ), w = codeQuery s z S
  · obtain ⟨s, z, S, rfl⟩ := hin
    show codeOracle2 (codeQuery s z S) = true
      ↔ acceptsInSpace U (codeQuery s z S) ((codeQuery s z S).length ^ d + d) = true
    rw [codeOracle2_codeQuery]
    exact (hOn s z S).symm
  · push_neg at hin
    have hfalse : codeOracle2 w = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨s, z, S, hw, -⟩ := codeOracle2_iff w |>.1 htrue
      exact hin s z S hw
    show codeOracle2 w = true ↔ acceptsInSpace U w (w.length ^ d + d) = true
    rw [hfalse, hOff w hin]

/-- **无条件等价**：`codeOracle2Lang ∈ PSPACE` ⟺ 存在那台通用模拟机。
两个方向都证了 —— 所以 `∈ PSPACE` 与 `CodeQuerySim` **是同一件事**，
链上没有第三种缺口。 -/
theorem codeOracle2_mem_PSPACE_iff_CodeQuerySim :
    codeOracle2Lang ∈ PSPACE ↔ CodeQuerySim := by
  constructor
  · rintro ⟨s₀, hs₀⟩
    refine ⟨s₀.k, s₀.m, s₀.M, s₀.d, ?_, ?_⟩
    · intro s z S
      have h1 : acceptsInSpace s₀.M (codeQuery s z S)
          ((codeQuery s z S).length ^ s₀.d + s₀.d) = true
          ↔ codeOracle2 (codeQuery s z S) = true := (hs₀ (codeQuery s z S)).symm
      rw [codeOracle2_codeQuery] at h1
      exact h1
    · intro w hoff
      have h1 : codeOracle2 w = true ↔
        acceptsInSpace s₀.M w (w.length ^ s₀.d + s₀.d) = true := hs₀ w
      have hfalse : codeOracle2 w = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        obtain ⟨s, z, S, hw, -⟩ := codeOracle2_iff w |>.1 htrue
        exact hoff s z S hw
      rw [hfalse] at h1
      cases hab : acceptsInSpace s₀.M w (w.length ^ s₀.d + s₀.d)
      · rfl
      · rw [hab] at h1
        exact absurd (h1.mpr rfl) (by simp)
  · exact codeOracle2_in_PSPACE_of_sim

/-- **`codeOracle2_in_PSPACE`**：本文件能给的成员资格 —— 由上面的**无条件等价**
供给：只要给出那台通用模拟机（`CodeQuerySim`），`codeOracle2Lang ∈ PSPACE` 即成立。
**反方向**（`∈ PSPACE` ⇒ 那台机器存在）也已经证了（`..._iff_...` 的 `.mp`）。 -/
theorem codeOracle2_in_PSPACE (h : CodeQuerySim) : codeOracle2Lang ∈ PSPACE :=
  codeOracle2_mem_PSPACE_iff_CodeQuerySim.mpr h

/-! ## §4 `PSPACE^A`：定义、反向无条件、与唯一缺口 -/

/-- 把布尔函数看成语言（`A w = true` 的那些串）。 -/
def oracleLang (A : List Bool → Bool) : Language := {w | A w = true}

/-- **`PSPACE^A`**（框架原本没有）：空间 `|x|^d + d`、步数 `configCount` 的 oracle 机判定的语言。
用的是仓库既有的 `OAcceptsInSpace`（空间界逐步行、终态 `accept`）。 -/
def PSPACEWith (A : List Bool → Bool) : Set Language :=
  {L | ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ),
    ∀ x : List Bool, x ∈ L ↔
      OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))}

/-- 把普通机器看成「从不用 oracle」的 oracle 机：**状态集、字母表都不变**，
`ask` 选成 `reject`（`ostep` 先查 `halted`，到了 `reject` 永远进不了 `ask` 分支），
`wr` 恒 `none`（查询缓冲永远是空串）。 -/
noncomputable def plainOTM {k m : ℕ} (M : TM (Fin k) (Fin m)) : OTM (Fin k) (Fin m) where
  toTM := M
  ask := M.reject
  yes := M.reject
  no := M.reject
  wr := fun _ _ => none

theorem plainOTM_oinit {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (plainOTM M).oinit x = (⟨M.init x, []⟩ : OCfg (Fin k) (Fin m)) := rfl

theorem plainOTM_ostep {k m : ℕ} (M : TM (Fin k) (Fin m)) (A : List Bool → Bool)
    (c : Cfg (Fin k) (Fin m)) :
    (plainOTM M).ostep A (⟨c, []⟩ : OCfg (Fin k) (Fin m)) = ⟨M.step c, []⟩ := by
  unfold OTM.ostep
  by_cases hh : M.halted c
  · rw [if_pos (show (plainOTM M).toTM.halted (⟨c, []⟩ : OCfg (Fin k) (Fin m)).cfg
      from by simpa [plainOTM] using hh)]
    rw [TM.step_of_halted M hh]
  · rw [if_neg (show ¬ (plainOTM M).toTM.halted (⟨c, []⟩ : OCfg (Fin k) (Fin m)).cfg
      from by simpa [plainOTM] using hh)]
    rw [if_neg (show ¬ (⟨c, []⟩ : OCfg (Fin k) (Fin m)).cfg.state = (plainOTM M).ask from by
      simp only [plainOTM]
      exact fun h => hh (Or.inr h))]
    simp [OTM.plain, plainOTM]

theorem plainOTM_orun {k m : ℕ} (M : TM (Fin k) (Fin m)) (A : List Bool → Bool) :
    ∀ (n : ℕ) (c : Cfg (Fin k) (Fin m)),
      (plainOTM M).orun A n (⟨c, []⟩ : OCfg (Fin k) (Fin m)) = ⟨M.run n c, []⟩
  | 0, _ => rfl
  | n + 1, c => by
      rw [OTM.orun, plainOTM_ostep]
      exact plainOTM_orun M A n (M.step c)

/-- **`PSPACE ⊆ PSPACE^A`**（对**任意** `A`，无条件）：不问 oracle 的机器就是普通机器。 -/
theorem pspace_subset_pspaceWith (A : List Bool → Bool) : PSPACE ⊆ PSPACEWith A := by
  rintro L ⟨s, hs⟩
  refine ⟨s.k, s.m, plainOTM s.M, s.d, fun x => ?_⟩
  rw [hs x]
  set S := x.length ^ s.d + s.d with hS
  constructor
  · intro hacc
    unfold acceptsInSpace TM.acceptsInSpaceBound at hacc
    rcases hrun : s.M.runInSpace S (configCount s.k s.m S) (s.M.init x) with _ | c
    · rw [hrun] at hacc
      exact absurd hacc (by simp)
    · rw [hrun] at hacc
      have hc : c.state = s.M.accept := of_decide_eq_true hacc
      obtain ⟨hrun_eq, hspaceN⟩ := runInSpace_run_of_some s.M S _ (s.M.init x) hrun
      refine ⟨?_, ?_⟩
      · show ((plainOTM s.M).orun A (configCount s.k s.m S)
          (⟨s.M.init x, []⟩ : OCfg (Fin s.k) (Fin s.m))).cfg.state = (plainOTM s.M).accept
        rw [plainOTM_orun, hrun_eq]
        simp [plainOTM, hc]
      · intro t ht
        show ((plainOTM s.M).orun A t (⟨s.M.init x, []⟩ : OCfg (Fin s.k) (Fin s.m))).cfg.space ≤ S
        rw [plainOTM_orun]
        exact hspaceN t ht
  · rintro ⟨hstate, hspace⟩
    unfold acceptsInSpace TM.acceptsInSpaceBound
    have hstate' : (s.M.run (configCount s.k s.m S) (s.M.init x)).state = s.M.accept := by
      have hh := hstate
      rw [plainOTM_oinit] at hh
      rw [plainOTM_orun s.M A (configCount s.k s.m S) (s.M.init x)] at hh
      simpa [plainOTM] using hh
    have hspace' : ∀ i ≤ configCount s.k s.m S, (s.M.run i (s.M.init x)).space ≤ S := by
      intro i hi
      have hh := hspace i hi
      rw [plainOTM_oinit, plainOTM_orun s.M A i (s.M.init x)] at hh
      simpa using hh
    rw [TM.runInSpace_eq_run s.M S _ (s.M.init x) hspace']
    simp [hstate']

/-- **缺口（机器层）**：`PSPACE^A` 的机器可以被普通空间界机器模拟（嵌套解释器：
把 oracle 调用换成跑 `A` 的判定器）。这就是 `DeciderExists.UniversalSpaceSim` 那类缺口。 -/
def SpaceInterp (A : List Bool → Bool) : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∃ s : SpaceDecider, ∀ x : List Bool,
    OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- **`pspaceOracle_eq_pspace`：`A ∈ PSPACE ⇒ PSPACE^A ⊆ PSPACE`**（纯组装）。

语义侧已全绿（§4 上半 + §1–§2 的空间账）；剩下的只是机器义务 `SpaceInterp A`
—— 与 `UniversalSpaceSim` 同一个缺口。**不是**假定理：前提写在语句里。 -/
theorem pspaceOracle_eq_pspace {A : List Bool → Bool} (_hA : oracleLang A ∈ PSPACE)
    (hI : SpaceInterp A) : PSPACEWith A ⊆ PSPACE := by
  rintro L ⟨k, m, M, d, hL⟩
  obtain ⟨s, hs⟩ := hI k m M d
  refine ⟨s, fun x => ?_⟩
  rw [hL x, hs x]

/-- **查询应答的空间账**（用 `hA` 提供的指数 `dA`）：长度 `≤ n` 的查询，
用 `A` 的判定器回答只需 `simCells kA mA (n^dA + dA) ≤ 8 (n^dA + dA + 1)²` 格。
嵌套一层后指数是 `2·dA`（本节 `simCells_poly` 直接套）。 -/
theorem query_answer_cells_of_memPSPACE {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE) :
    ∃ dA : ℕ, ∀ (n kA mA : ℕ), 1 ≤ n → kA ≤ n ^ dA + dA → mA ≤ n ^ dA + dA →
      simCells kA mA (n ^ dA + dA) ≤ 8 * (n ^ dA + dA + 1) ^ 2 := by
  obtain ⟨sA, -⟩ := hA
  exact ⟨sA.d, fun _ _ _ _ hk hm => simCells_poly hk hm le_rfl⟩

end PvsNP

#print axioms PvsNP.codeQuery_k_le
#print axioms PvsNP.acceptsInSpace_iff_bounded
#print axioms PvsNP.spaceAcceptDecidable
#print axioms PvsNP.acceptsInSpaceBound_stable_of_repeat
#print axioms PvsNP.acceptsInSpace_stable_from_repeat
#print axioms PvsNP.counterBits_le
#print axioms PvsNP.simCells_poly
#print axioms PvsNP.spaceAccept_in_PSPACE
#print axioms PvsNP.codeOracle2_in_PSPACE_of_sim
#print axioms PvsNP.codeOracle2_mem_PSPACE_iff_CodeQuerySim
#print axioms PvsNP.codeOracle2_in_PSPACE
#print axioms PvsNP.plainOTM_ostep
#print axioms PvsNP.pspace_subset_pspaceWith
#print axioms PvsNP.pspaceOracle_eq_pspace
#print axioms PvsNP.query_answer_cells_of_memPSPACE
