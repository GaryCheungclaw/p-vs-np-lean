import PvsNP.CertEnumTM
import PvsNP.PhaseSpaceFix
import PvsNP.SpaceBoundTM

/-!
# S2-N78 · 组合构造：把「枚举器 + 验证器」接成 `InlineCertSearch` 的判定器

三件零件（求值 / 枚举 / 验证）各自能跑，但**没人把它们接成一个判定器**。本文件做「接」，
并把接不上的地方**证成定理**。

## 核心结论：§1 的组合器 `certSearchTM` 在 `TM` 层写不出来

1. `TM` 只有 `start / accept / reject / blank / inp / δ`：**没有「调用子机器」的字段**，
   也没有「从任意格局起步」的入口（`init` 只吃一条 `List Bool`，头钉在 0 号格、`left = []`）。
2. `TM` 层做「子机器」只有一条路：**忠实嵌入** `Wires`（§1.2，`δ` 在整个 `Q × Γ` 上交换）；
   这条路**能证**（`run_map`：子机器轨迹逐字搬进大机器）。
3. **但这条路由不了「验证相」**（§1.4 `no_clean_tape_for_verify`）：`Wires` 要求整条带子
   都是子机器的像，于是验证相起步 `space = |V.init W| = |W|`；而枚举相收尾带子已是 `m + 2` 格、
   `space` 沿时间单调不降（`run_space_le_run`）⇒ `m + 2 ≤ m` 矛盾。语义上还有第二刀：
   忠实嵌入的验证相只判**大机器自己的输入**（`wired_accept_is_input_accept`），不是候选。
   所以单带机上「带着枚举残留调用验证机」只能是**解释器**（仓库自评 1500–3000 行），
   `TM` 结构不给这个字段。本文件交付：接口 + 不可行性定理 + 剩下能证的两件事
   （空间收口到加法账、把「机器 + 正确性」打包成 `InlineCertSearch`）。

## 与既有件的关系

`CertEnumTM`（枚举机 `certEnumTM`、`certEnumTM_halts`）；`PhaseSpaceFix`（加法账
`enumPeakAdd`、`init_peak_le_enumPeakAdd`，§2 收口）；`PhaseSpace.twoPhase_space_max_fails`
（`max` 口径已证伪）；`SpaceBoundTM.run_space_le_run`（`space` 沿时间单调不降，§1.4 引擎）；
`SliceGapCert`（规格 `InlineCertSearch` + `sliceGapFor_codeOracle2_of_inlineCertSearch`）。

判据：零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace PvsNP
namespace CertSearchAssemble

/-! ## §0 两条带子长度小账

`Cfg.space = left.length + 1 + right.length`（`SpaceSim.lean`）。
`init` 的带子：空输入 1 格，非空输入恰 `|W|` 格 —— §1.4 的「干净起步」就卡在这个数上。 -/

/-- 非空输入时，`init` 的空间恰为 `|W|`（头在 0 号格，右边是其余符号）。 -/
theorem init_space_eq_of_ne_nil {Q Γ : Type} (M : TM Q Γ) {W : List Bool} (hW : W ≠ []) :
    (M.init W).space = W.length := by
  cases W with
  | nil => exact absurd rfl hW
  | cons b bs => simp [TM.init, Cfg.space, List.length_map]; omega

/-- 枚举机的溢出格局空间恰为 `m + 2`（`m` 格计数器 + 高位一格空白 + 头下空白）。 -/
theorem certEnumFinal_space (m : ℕ) :
    (CertEnumTM.certEnumFinal m).space = m + 2 := by
  simp [Cfg.space, List.length_append]

/-! ## §1 组合器：能写到哪一步、卡在哪里

### §1.1 带子映射：沿 `τ`（态）、`σ`（符号）把格局搬进另一台机器的世界 -/

/-- 格局搬运：状态沿 `τ`、带子三个部件沿 `σ`。 -/
def mapCfg {Q Γ Q' Γ' : Type} (τ : Q → Q') (σ : Γ → Γ') (c : Cfg Q Γ) : Cfg Q' Γ' :=
  ⟨τ c.state, c.left.map σ, σ c.head, c.right.map σ⟩

/-- 搬运不改空间（`List.map` 不改变长度）。 -/
theorem mapCfg_space {Q Γ Q' Γ' : Type} (τ : Q → Q') (σ : Γ → Γ') (c : Cfg Q Γ) :
    (mapCfg τ σ c).space = c.space := by
  simp [mapCfg, Cfg.space]

/-! ### §1.2 忠实嵌入（`Wires`）：`TM` 层「调用子机器」唯一可想的形态。

`δ` 在**整个** `Q × Γ` 上交换（字段 `t_delta : ∀ q a`，不是「某一区域」）——§1.4 里这是硬伤。 -/

/-- **忠实嵌入**：`M` 的全部行为被 `M'` 逐字复刻（态、符号、`δ`、`init` 全部交换）。 -/
structure Wires {Q Γ Q' Γ' : Type} (M : TM Q Γ) (M' : TM Q' Γ') where
  onQ : Q → Q'
  onG : Γ → Γ'
  injQ : ∀ {a b : Q}, onQ a = onQ b → a = b
  t_start : onQ M.start = M'.start
  t_accept : onQ M.accept = M'.accept
  t_reject : onQ M.reject = M'.reject
  t_blank : onG M.blank = M'.blank
  t_inp : ∀ b : Bool, M'.inp b = onG (M.inp b)
  t_delta : ∀ (q : Q) (a : Γ), M'.δ (onQ q) (onG a)
    = (onQ (M.δ q a).1, onG (M.δ q a).2.1, (M.δ q a).2.2)

namespace Wires

variable {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
variable {M : TM Q Γ} {M' : TM Q' Γ'}

/-- 停机判定搬运：大机器在「像格局」上停机 ⟺ 子机器停机。 -/
theorem halted_map (h : Wires M M') (c : Cfg Q Γ) :
    M'.halted (mapCfg h.onQ h.onG c) ↔ M.halted c := by
  obtain ⟨q, l, a, r⟩ := c
  simp only [TM.halted, mapCfg]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (h.injQ (by rw [h.t_accept]; exact h1))
    · exact Or.inr (h.injQ (by rw [h.t_reject]; exact h1))
  · rintro (h1 | h1)
    · exact Or.inl (by rw [h1, h.t_accept])
    · exact Or.inr (by rw [h1, h.t_reject])

/-- 单步搬运：`move` 交换（空白符号在两头补 `[]` 时要用 `t_blank`）。 -/
theorem move_map (h : Wires M M') (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    M'.move (h.onQ s) (l.map h.onG) (h.onG a) (r.map h.onG) d
      = mapCfg h.onQ h.onG (M.move s l a r d) := by
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp [TM.move, mapCfg, h.t_blank]
    | cons b l' => simp [TM.move, mapCfg]
  | right =>
    cases r with
    | nil => simp [TM.move, mapCfg, h.t_blank]
    | cons b r' => simp [TM.move, mapCfg]

/-- **单步全交换**：`M'.step (搬运 c) = 搬运 (M.step c)`。 -/
theorem step_map (h : Wires M M') (c : Cfg Q Γ) :
    M'.step (mapCfg h.onQ h.onG c) = mapCfg h.onQ h.onG (M.step c) := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases hc : M.halted (⟨q, l, a, r⟩ : Cfg Q Γ)
  · have hc' : M'.halted (mapCfg h.onQ h.onG ⟨q, l, a, r⟩) := (halted_map h _).mpr hc
    rw [TM.step_of_halted M hc, TM.step_of_halted M' hc']
  · have hc' : ¬ M'.halted
        ({ state := h.onQ q, left := l.map h.onG, head := h.onG a, right := r.map h.onG } : Cfg Q' Γ') :=
      fun hh => hc ((halted_map h _).mp hh)
    rcases hδ : M.δ q a with ⟨s, g, d⟩
    have hδ' : M'.δ (h.onQ q) (h.onG a) = (h.onQ s, h.onG g, d) := by
      have hl := h.t_delta q a
      rw [hδ] at hl
      simpa using hl
    have hMs : M.step ⟨q, l, a, r⟩ = M.move s l g r d := by
      rw [TM.step, if_neg hc, hδ]
    have hMs' : M'.step ⟨h.onQ q, l.map h.onG, h.onG a, r.map h.onG⟩
        = M'.move (h.onQ s) (l.map h.onG) (h.onG g) (r.map h.onG) d := by
      rw [TM.step, if_neg hc', hδ']
    show M'.step ⟨h.onQ q, l.map h.onG, h.onG a, r.map h.onG⟩
        = mapCfg h.onQ h.onG (M.step ⟨q, l, a, r⟩)
    rw [hMs', hMs]
    exact move_map h s l g r d

/-- **跑 `t` 步全交换**：子机器的整条轨迹搬进大机器后逐字一致。 -/
theorem run_map (h : Wires M M') (t : ℕ) (c : Cfg Q Γ) :
    M'.run t (mapCfg h.onQ h.onG c) = mapCfg h.onQ h.onG (M.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show M'.run t (M'.step (mapCfg h.onQ h.onG c)) = mapCfg h.onQ h.onG (M.run t (M.step c))
    rw [step_map h c]
    exact ih (M.step c)

/-- 搬运保持空间（跑 `t` 步后也一样）。 -/
theorem run_map_space (h : Wires M M') (t : ℕ) (c : Cfg Q Γ) :
    (M'.run t (mapCfg h.onQ h.onG c)).space = (M.run t c).space := by
  rw [run_map h t c, mapCfg_space]

/-- `init` 也搬运。 -/
theorem init_map (h : Wires M M') (x : List Bool) : M'.init x = mapCfg h.onQ h.onG (M.init x) := by
  cases x with
  | nil => simp [TM.init, mapCfg, h.t_start, h.t_blank]
  | cons b bs =>
    have hmap : bs.map M'.inp = (bs.map M.inp).map h.onG := by
      rw [List.map_map]
      exact List.map_congr_left (fun b _ => h.t_inp b)
    simp only [TM.init, mapCfg, List.map_nil]
    rw [← h.t_start, ← h.t_inp b, hmap]

/-- **大机器在整个 `init` 上的轨迹 = 子机器轨迹的搬运**（这条是 §1.4 的引信）：
忠实嵌入的子机器只可能跑**大机器自己的输入**，永远看不到别的串。 -/
theorem run_from_init (h : Wires M M') (x : List Bool) (t : ℕ) :
    M'.run t (M'.init x) = mapCfg h.onQ h.onG (M.run t (M.init x)) := by
  rw [init_map h x, run_map h t (M.init x)]

end Wires

/-! ### §1.3 语义层：`Wires` 唯一能白拿的那一半

注意 `certSearch_forward` 是「大机器**以 `W` 为输入**」——不是「以 `x` 为输入、把 `W` 当候选」。
两者之差就是 §1.4。 -/

/-- **前进方向（能拿的一半）**：`V` 在 `W` 上接受 ⇒ 嵌入它的 `M'` 在 `W` 上也接受。 -/
theorem certSearch_forward {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    {V : TM Q Γ} {M' : TM Q' Γ'} (h : Wires V M') {W : List Bool} {t : ℕ}
    (hacc : (V.run t (V.init W)).state = V.accept) :
    (M'.run t (M'.init W)).state = M'.accept := by
  rw [h.run_from_init W t]
  show h.onQ (V.run t (V.init W)).state = M'.accept
  rw [hacc, h.t_accept]

/-- **语义层的硬伤**：忠实嵌入的验证相**只能判大机器自己的输入**。
若 `M'` 在 `x` 上接受，则 `V` 在 `x` 上接受 —— 与「存在候选 `W` 使 `V` 接受」无关。
这条加上 §1.4 主定理，就是「`TM` 层没有 `certSearchTM`」的完整两句：
(i) 验证相无法以干净带子起步（空间账）；(ii) 就算起步了，它判的也是 `x` 而不是候选。 -/
theorem wired_accept_is_input_accept {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
    {V : TM Q Γ} {M' : TM Q' Γ'} (h : Wires V M') (x : List Bool) (t : ℕ)
    (hacc : (M'.run t (M'.init x)).state = M'.accept) :
    (V.run t (V.init x)).state = V.accept := by
  rw [h.run_from_init x t] at hacc
  have h1 : h.onQ (V.run t (V.init x)).state = M'.accept := hacc
  rw [← h.t_accept] at h1
  exact h.injQ h1

/-! ### §1.4 不可行性（本卡的核心问题）

**为什么「枚举相残留 + 验证相起步」不可能是一次忠实嵌入。**
`space` 沿时间单调不降（`run_space_le_run`）；枚举相收尾恰用 `m + 2` 格；
而忠实嵌入的验证相起步必须**整条带子都是 `V.init W` 的像**，于是 `space = |W| = m`。
`m + 2 ≤ m` 矛盾。 -/

/-- **§1.4 主定理**：单带机上，枚举相已写下 `m + 2` 格之后，
**不可能**在某个时刻把验证机的初格局 `V.init W`（`|W| = m`）忠实嵌入。
—— 所以 `Wires` 恰好接不上我们要的那次「调用」；要接，只能写解释器。 -/
theorem no_clean_tape_for_verify {k' m' : ℕ} (M' : TM (Fin k') (Fin m')) (m : ℕ)
    {kV mV : ℕ} (V : TM (Fin kV) (Fin mV))
    (hEnum : Wires (CertEnumTM.certEnumTM m) M') (hV : Wires V M')
    (x W : List Bool) (K₀ t₀ : ℕ)
    (henum : M'.run K₀ (M'.init x)
      = mapCfg hEnum.onQ hEnum.onG (CertEnumTM.certEnumFinal m))
    (hKt : K₀ ≤ t₀) (hWlen : W.length = m)
    (hstart : M'.run t₀ (M'.init x) = mapCfg hV.onQ hV.onG (V.init W)) : False := by
  have hspK : (M'.run K₀ (M'.init x)).space = m + 2 := by
    rw [henum, mapCfg_space, certEnumFinal_space]
  have hmono : (M'.run K₀ (M'.init x)).space ≤ (M'.run t₀ (M'.init x)).space :=
    run_space_le_run M' (M'.init x) hKt
  rw [hspK, hstart, mapCfg_space] at hmono
  cases W with
  | nil =>
    simp [TM.init, Cfg.space] at hmono
  | cons b bs =>
    have hsp : (V.init (b :: bs)).space = (b :: bs).length :=
      init_space_eq_of_ne_nil V (by simp)
    omega

/-- **另一条硬伤（`δ` 是整条 `Q' × Γ'` 上的单函数）**：两台机器若在 `(态, 符号)` 上
撞到同一个像，则它们的 `δ` 必须逐字一致。于是「两相共用控制」不是省事，是**矛盾**：
组合机必须给两相分配**不交的** `(态, 符号)` 区域。 -/
theorem wires_delta_agree {Q₁ Γ₁ Q₂ Γ₂ Q' Γ' : Type}
    {M₁ : TM Q₁ Γ₁} {M₂ : TM Q₂ Γ₂} {M' : TM Q' Γ'}
    (h₁ : Wires M₁ M') (h₂ : Wires M₂ M') {q₁ : Q₁} {a₁ : Γ₁} {q₂ : Q₂} {a₂ : Γ₂}
    (hq : h₁.onQ q₁ = h₂.onQ q₂) (hg : h₁.onG a₁ = h₂.onG a₂) :
    h₁.onQ (M₁.δ q₁ a₁).1 = h₂.onQ (M₂.δ q₂ a₂).1 ∧
    h₁.onG (M₁.δ q₁ a₁).2.1 = h₂.onG (M₂.δ q₂ a₂).2.1 ∧
    (M₁.δ q₁ a₁).2.2 = (M₂.δ q₂ a₂).2.2 := by
  have h1 := h₁.t_delta q₁ a₁
  have h2 := h₂.t_delta q₂ a₂
  rw [← hq, ← hg] at h2
  rw [h1] at h2
  exact ⟨by simpa using congrArg Prod.fst h2,
    by simpa using congrArg (fun p => p.2.1) h2,
    by simpa using congrArg (fun p => p.2.2) h2⟩

/-! ## §2 空间收口到加法账 `enumPeakAdd`（不是 `max`）

`twoPhase_space_max_fails` 已证伪「两相取 `max`」（带子只增不减、格子不回收），
峰值是加法账（`enumPeakAdd = certPeak + 1`）。本节的**枚举相界是从 `certEnumTM_halts` 导出的**，不是假设。 -/

/-- 枚举机任意步数的空间都 ≤ `m + 2`（溢出后进接受态、`run` 冻结、`space` 不再涨）。 -/
theorem certEnumTM_space_all (m t : ℕ) :
    ((CertEnumTM.certEnumTM m).run t (CertEnumTM.certEnumInit m)).space ≤ m + 2 := by
  obtain ⟨K, hK, hrun, hsp⟩ := CertEnumTM.certEnumTM_halts m
  by_cases h : t ≤ K
  · exact hsp t h
  · have hhalt : (CertEnumTM.certEnumTM m).halted
        ((CertEnumTM.certEnumTM m).run K (CertEnumTM.certEnumInit m)) := by
      rw [hrun]
      exact Or.inl rfl
    have hstep : (CertEnumTM.certEnumTM m).run t (CertEnumTM.certEnumInit m)
        = (CertEnumTM.certEnumTM m).run K (CertEnumTM.certEnumInit m) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ t by omega)
      rw [TM.run_add (CertEnumTM.certEnumTM m)]
      exact TM.run_of_halted (CertEnumTM.certEnumTM m) hhalt d
    rw [hstep]
    exact hsp K le_rfl

/-- **枚举相的空间是从枚举机导出的**：组合机若在 `K₀` 步走到 (搬运后的) 计数器初格局，
则此后再跑 `k` 步，空间仍 ≤ `m + 2`。 -/
theorem enum_phase_space_le {Q' Γ' : Type} [DecidableEq Q'] (M' : TM Q' Γ') (m : ℕ)
    (hW : Wires (CertEnumTM.certEnumTM m) M') (K₀ k : ℕ) (x : List Bool)
    (hstart : M'.run K₀ (M'.init x)
      = mapCfg hW.onQ hW.onG (CertEnumTM.certEnumInit m)) :
    (M'.run (K₀ + k) (M'.init x)).space ≤ m + 2 := by
  rw [TM.run_add (M'), hstart, hW.run_map k (CertEnumTM.certEnumInit m), mapCfg_space]
  exact certEnumTM_space_all m k

/-- **两相预算不可比较（`max` 口径必错）**：`b ≥ 2`、`K ≥ 1` 时，
验证相下界严格大于计数器相预算 —— 所以峰值只能是加法，不能取 `max`。 -/
theorem phase_budget_gap {b K : ℕ} (hb : 2 ≤ b) (hK : 1 ≤ K) :
    b + 2 < 2 * (b ^ K + K) + 2 + 8 * (b ^ K + K + 2) ^ 2 := by
  have h1 : b ≤ b ^ K := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ b) hK
    simpa using this
  have h2 : 0 < 8 * (b ^ K + K + 2) ^ 2 := by positivity
  omega

/-- **§2 主定理（卡片形状）**：两相结构 ⇒ 全程空间 ≤ `enumPeakAdd`。
`h1` 来自枚举相（§2 `enum_phase_space_le`），`h2` 是验证相**续跑新写**的格数
（`extendCount`，不是「隔离跑峰值」——`PhaseSpace.twoPhase_space_max_fails` 已否掉后者）。 -/
theorem certSearchTM_space {Q' Γ' : Type} [DecidableEq Q'] (M' : TM Q' Γ')
    (q : Polynomial ℕ) (K : ℕ) (x : List Bool) (k1 k2 : ℕ)
    (h1 : (M'.run k1 (M'.init x)).space ≤ q.eval x.length + 2)
    (h2 : PhaseSpace.extendCount M' k2 (M'.run k1 (M'.init x))
      ≤ 2 * (q.eval x.length ^ K + K) + 2 + 8 * (q.eval x.length ^ K + K + 2) ^ 2) :
    ∀ t ≤ k1 + k2, (M'.run t (M'.init x)).space
      ≤ PhaseSpaceFix.enumPeakAdd q K x.length :=
  PhaseSpaceFix.init_peak_le_enumPeakAdd M' x k1 k2 q K x.length h1 h2

/-- **§2 组合版**：`h1` **不再是假设** —— 由枚举机的 `certEnumTM_halts` 经 `Wires` 搬运得到。 -/
theorem certSearchTM_space_of_enum {Q' Γ' : Type} [DecidableEq Q'] (M' : TM Q' Γ')
    (q : Polynomial ℕ) (K : ℕ) (x : List Bool) (K₀ k2 : ℕ)
    (hW : Wires (CertEnumTM.certEnumTM (q.eval x.length)) M')
    (hstart : M'.run K₀ (M'.init x)
      = mapCfg hW.onQ hW.onG (CertEnumTM.certEnumInit (q.eval x.length)))
    (h2 : PhaseSpace.extendCount M' k2 (M'.run K₀ (M'.init x))
      ≤ 2 * (q.eval x.length ^ K + K) + 2 + 8 * (q.eval x.length ^ K + K + 2) ^ 2) :
    ∀ t ≤ K₀ + k2, (M'.run t (M'.init x)).space
      ≤ PhaseSpaceFix.enumPeakAdd q K x.length := by
  refine certSearchTM_space M' q K x K₀ k2 ?_ h2
  have hsp := enum_phase_space_le M' (q.eval x.length) hW K₀ 0 x hstart
  simpa using hsp

/-! ## §3 接上规格 `InlineCertSearch`

§1 证明了组合器写不出来；§2 把空间收口。§3 做剩下那件**能证**的事：
**只要有人交出一台机器 `M`（具体机器）+ 峰值空间界 + 正确性，
`InlineCertSearch` 的全部字段就自动齐了** —— 缺的不是空间，是 `M` 本身。 -/

/-- **§3 主定理**：组件 ⇒ `InlineCertSearch`。
`hpeak` 来自 §2（峰值 ≤ `enumPeakAdd`），`hD` 来自 `enumPeakAdd_bound`（压成 `n^D + D`），
`hcorrect` 是唯一不可自动化的字段（判定语义）。 -/
def inlineCertSearch_of_components (j : ℕ) (q : Polynomial ℕ) (K : ℕ)
    (k m : ℕ) (M : TM (Fin k) (Fin m)) (D : ℕ)
    (hD : ∀ n : ℕ, PhaseSpaceFix.enumPeakAdd q K n ≤ n ^ D + D)
    (hpeak : ∀ (x : List Bool) (t : ℕ),
      (M.run t (M.init x)).space ≤ PhaseSpaceFix.enumPeakAdd q K x.length)
    (hcorrect : ∀ x : List Bool,
      acceptsInSpace M x (x.length ^ D + D) = true ↔ x ∈ oracleSliceLang codeOracle2 j q) :
    InlineCertSearch j q where
  k := k
  m := m
  M := M
  d := D
  space_le := fun x _ _ => le_trans (hpeak x _) (hD x.length)
  correct := hcorrect

/-- **§3 组件包**：`InlineCertSearch` 缺的就这三样 —— 机器 `M`（具体写出来的那台）、
峰值空间界（§2 自动给）、判定语义（唯一不可自动化的一条）。 -/
structure CertSearchComponent (j : ℕ) (q : Polynomial ℕ) where
  K : ℕ
  k : ℕ
  m : ℕ
  M : TM (Fin k) (Fin m)
  D : ℕ
  bound : ∀ n : ℕ, PhaseSpaceFix.enumPeakAdd q K n ≤ n ^ D + D
  peak : ∀ (x : List Bool) (t : ℕ),
    (M.run t (M.init x)).space ≤ PhaseSpaceFix.enumPeakAdd q K x.length
  correct : ∀ x : List Bool,
    acceptsInSpace M x (x.length ^ D + D) = true ↔ x ∈ oracleSliceLang codeOracle2 j q

/-- **§3 全档装配**：每个 `(j,q)` 交出一包组件 ⇒ `SliceGapFor codeOracle2`
（走 `SliceGapCert.sliceGapFor_codeOracle2_of_inlineCertSearch`，不重复它的证明）。 -/
theorem sliceGapFor_of_components
    (h : ∀ (j : ℕ) (q : Polynomial ℕ), CertSearchComponent j q) :
    SliceGapFor codeOracle2 :=
  sliceGapFor_codeOracle2_of_inlineCertSearch (fun j q =>
    inlineCertSearch_of_components j q (h j q).K (h j q).k (h j q).m (h j q).M
      (h j q).D (h j q).bound (h j q).peak (h j q).correct)

end CertSearchAssemble
end PvsNP

#print axioms PvsNP.CertSearchAssemble.init_space_eq_of_ne_nil
#print axioms PvsNP.CertSearchAssemble.certEnumFinal_space
#print axioms PvsNP.CertSearchAssemble.Wires.halted_map
#print axioms PvsNP.CertSearchAssemble.Wires.move_map
#print axioms PvsNP.CertSearchAssemble.Wires.step_map
#print axioms PvsNP.CertSearchAssemble.Wires.run_map
#print axioms PvsNP.CertSearchAssemble.Wires.run_map_space
#print axioms PvsNP.CertSearchAssemble.Wires.init_map
#print axioms PvsNP.CertSearchAssemble.Wires.run_from_init
#print axioms PvsNP.CertSearchAssemble.certSearch_forward
#print axioms PvsNP.CertSearchAssemble.wired_accept_is_input_accept
#print axioms PvsNP.CertSearchAssemble.no_clean_tape_for_verify
#print axioms PvsNP.CertSearchAssemble.wires_delta_agree
#print axioms PvsNP.CertSearchAssemble.certEnumTM_space_all
#print axioms PvsNP.CertSearchAssemble.enum_phase_space_le
#print axioms PvsNP.CertSearchAssemble.phase_budget_gap
#print axioms PvsNP.CertSearchAssemble.certSearchTM_space
#print axioms PvsNP.CertSearchAssemble.certSearchTM_space_of_enum
#print axioms PvsNP.CertSearchAssemble.inlineCertSearch_of_components
#print axioms PvsNP.CertSearchAssemble.sliceGapFor_of_components
