import PvsNP.SelfRef
import PvsNP.AskSpace
import PvsNP.AskRoundKStart

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

/-!
# T6 · `VerifierSimulation` 的两条可算账：`hstep` 与 `Fin` 形态
（外加一条意外免费的 `hspace`）

## 0. 本文件补的三件事

`CollapseFinal.VerifierSimulation` 四条账：`hspace` / `hstep` / `hhalt` / `hsem`。
T5 已判：`hhalt` 有、`hsem` 是唯一数学内容。本文件：

1. **`hstep`**（§1）：设备步数 `t + k + b + 7` 里 `t`（内层判机到 `ask`）与
   `b`（子机出答案）各自被多项式时间界卡住 ⇒ 整机步数是一个**显式多项式**：
   `tp := pt + pb + C (k+7)`。这条就是 `VerifierSimulation.hstep` 的字段形状。
2. **`Fin` 形态**（§3）：任意 `TM Q Γ`（`Q`、`Γ` 有限）都能用
   `reindex`（状态）+ `mapSym`（字母表）搬到 `TM (Fin k) (Fin m)`，
   判定结果**逐字不变**（步数上限 `configCount k m S` 照旧）。这就是
   `AskRoundK.askRoundBK` 进 `SpaceDecider` 的全部机械劳动。
3. **`hspace` 意外免费**（§2）：`AskSpace.run_cells_le` 说任何机器 `n` 步最多多占 `n` 格，
   于是 `space ≤ init.space + i ≤ |x| + 1 + tp.eval |x|`。也就是说
   **`hstep` ⇒ `hspace`**，`sp := C 1 + X + tp` 直接可取。
   三层相位（判机 / 扫描 / 子机）的数值账 `AskSpace.askSpace_poly` 反而**不必**拼进 `hspace`，
   它只在需要「`|z|` 界」的地方（`zOf_length_poly`）才用得上。

## 1'. 结论（对四条账的更新）

| 账 | 状态 |
|---|---|
| `hhalt` | ✅ T4（`HangKRej`） |
| `hstep` | ✅ 本文件 §1（给定内层/子机的多项式时间界 —— 那本来就是调用方的数据） |
| `hspace` | ✅ 本文件 §2（**由 `hstep` 直接推**，`sp := C 1 + X + tp`；`n = 0` 也成立） |
| `hsem` | ❌ 唯一数学内容（枚举 × 模拟 × lane 语义） |
| `Fin k` / `Fin m` | ✅ 本文件 §3（机械，已做成一条定理） |
-/

namespace PvsNP
namespace SelfRefStep

open TM
open Polynomial
open PvsNP.CollapseFinal
open PvsNP.AskRoundKStart
open PvsNP.SeqBranchK
open PvsNP.SeqBranchK.OutWire

/-! ## 1. `hstep`：`t + k + b + 7` 的多项式界

`pt`：内层判机 `M`（跑到 `ask`）的时间界；`pb`：子机 `S`（给出答案）的时间界。
两者都是 `VerifierSimulation` 里 `sp`/`tp` 同级的**数据**，不是被证对象。
一旦有了，整机步数上界就是 `pt + pb + C (k+7)`（`k` 是缓冲区长度，`7` 是固定开销）。 -/

/-- **`hstep` 主定理**（`VerifierSimulation.hstep` 的字段形状，逐字）：
`t ≤ pt.eval n`、`b ≤ pb.eval n` ⇒ `t + k + b + 7 ≤ (pt + pb + C (k+7)).eval n`。 -/
theorem hstep_of_poly_bounds (k : ℕ) {pt pb : ℕ[X]} {t b : List Bool → ℕ}
    (ht : ∀ x, t x ≤ pt.eval x.length) (hb : ∀ x, b x ≤ pb.eval x.length) :
    ∀ x, t x + k + b x + 7 ≤ (pt + pb + Polynomial.C (k + 7)).eval x.length := by
  intro x
  have h1 := ht x
  have h2 := hb x
  have he : (pt + pb + Polynomial.C (k + 7)).eval x.length
      = pt.eval x.length + pb.eval x.length + (k + 7) := by
    simp [Polynomial.eval_add]
  rw [he]
  omega

/-- **`hstep` 的 `∃ tp` 版**：设备步数函数 `t + k + b + 7` 有一个**显式**多项式上界。 -/
theorem exists_tp_device_steps (k : ℕ) {pt pb : ℕ[X]} {t b : List Bool → ℕ}
    (ht : ∀ x, t x ≤ pt.eval x.length) (hb : ∀ x, b x ≤ pb.eval x.length) :
    ∃ tp : ℕ[X], ∀ x, t x + k + b x + 7 ≤ tp.eval x.length :=
  ⟨pt + pb + Polynomial.C (k + 7), hstep_of_poly_bounds k ht hb⟩

/-! ## 2. `hspace` 是免费的：`space ≤ init.space + 步数`

`AskSpace.run_cells_le`（零假设，对**任何**机器成立）：
第 `n` 步的格数 `≤` 初始格数 `+ n`。再配 `init.space ≤ |x| + 1`，
就得到「每步 `≤ 1 + |x| + tp.eval |x|`」——一个 `ℕ[X]`：`C 1 + X + tp`。

**所以 `hspace` 不用三相位拼接**；`AskSpace` 的三段账只在需要 `|z|` 界时用。 -/

/-- `init` 的格数 `≤ |x| + 1`（零假设）。 -/
theorem init_space_le {Q Γ : Type} (M : TM Q Γ) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs =>
    simp [TM.init, Cfg.space]
    omega

/-- **`hspace`（通用形状）**：只假设步数界 `T x ≤ tp.eval |x|`，
就得到「每个 `i ≤ T x` 的格数 `≤ (C 1 + X + tp).eval |x|`」。
这就是 `VerifierSimulation.hspace` 的字段形状。 -/
theorem hspace_of_step_bound {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {T : List Bool → ℕ} {tp : ℕ[X]}
    (hstep : ∀ x, T x ≤ tp.eval x.length) :
    ∀ x, ∀ i ≤ T x,
      (M.run i (M.init x)).space ≤ (Polynomial.C 1 + Polynomial.X + tp).eval x.length := by
  intro x i hi
  have h1 : (M.run i (M.init x)).space ≤ (M.init x).space + i :=
    PvsNP.AskSpace.run_cells_le M i (M.init x)
  have h2 : (M.init x).space ≤ x.length + 1 := init_space_le M x
  have h3 : i ≤ tp.eval x.length := le_trans hi (hstep x)
  have he : (Polynomial.C 1 + Polynomial.X + tp).eval x.length
      = 1 + x.length + tp.eval x.length := by
    simp [Polynomial.eval_add]
  rw [he]
  omega

/-- **`hspace` 与 `VerifierSimulation` 对齐**：`sp` 记作 `C 1 + X + tp`，形状逐字。 -/
theorem hspace_field {k K : ℕ} (M : TM (Fin k) (Fin K))
    {T : List Bool → ℕ} {tp : ℕ[X]}
    (hstep : ∀ x, T x ≤ tp.eval x.length) :
    ∀ x, ∀ i ≤ T x,
      (M.run i (M.init x)).space ≤ (Polynomial.C 1 + Polynomial.X + tp).eval x.length :=
  hspace_of_step_bound M hstep

/-! ### 2'. `AskSpace` 三段数 → 一个显式多项式 `sp`

如果手上有「整段跑完格数 `≤ (n^d+d) + ((n^e+e)^D+D)`」（`AskSpace.askSpace_poly` 给的就是这个），
下面把它变成**真多项式对象** `askSp d e D : ℕ[X]`，并且**对所有 `n`（含 `n = 0`）**成立。 -/

/-- `0 ^ m ≤ 1`（`n = 0` 那一格要用）。 -/
theorem zero_pow_le_one (m : ℕ) : 0 ^ m ≤ 1 := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.pow_succ]; simp

/-- 把 `AskSpace` 的三段数值账装成一支多项式（常数项吸收 `n = 0` 那一格）。 -/
noncomputable def askSp (d e D : ℕ) : ℕ[X] :=
  Polynomial.C (PvsNP.AskSpace.spaceCoef d e D) * Polynomial.X ^ PvsNP.AskSpace.spaceDeg d e D
    + Polynomial.C (1 + d + (1 + e) ^ D + D)

/-- `askSp` 求值（逐字）。 -/
theorem askSp_eval (d e D n : ℕ) :
    (askSp d e D).eval n
      = PvsNP.AskSpace.spaceCoef d e D * n ^ PvsNP.AskSpace.spaceDeg d e D
        + (1 + d + (1 + e) ^ D + D) := by
  simp [askSp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]

/-- **三段 → 一支多项式**：`(n^d+d) + ((n^e+e)^D+D) ≤ (askSp d e D).eval n`，**对全部 `n`**。 -/
theorem askSp_bound (d e D : ℕ) (hD : 1 ≤ D) :
    ∀ n : ℕ, (n ^ d + d) + ((n ^ e + e) ^ D + D) ≤ (askSp d e D).eval n := by
  intro n
  rw [askSp_eval]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : 0 ^ d ≤ 1 := zero_pow_le_one d
    have he0 : 0 ^ e ≤ 1 := zero_pow_le_one e
    have hE : (0 ^ e + e) ^ D ≤ (1 + e) ^ D := Nat.pow_le_pow_left (by omega) D
    omega
  · have hb := PvsNP.AskSpace.space_bound d e D n hD hn
    omega

/-- **逐相位拼接**：若每一步都落在三段数值界内，则整机落在 `askSp d e D` 内
（`VerifierSimulation.hspace` 的字段形状，`sp := askSp d e D`）。 -/
theorem hspace_of_phase_bound {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    {T : List Bool → ℕ} (d e D : ℕ) (hD : 1 ≤ D)
    (hph : ∀ x, ∀ i ≤ T x,
      (M.run i (M.init x)).space
        ≤ (x.length ^ d + d) + ((x.length ^ e + e) ^ D + D)) :
    ∀ x, ∀ i ≤ T x,
      (M.run i (M.init x)).space ≤ (askSp d e D).eval x.length := by
  intro x i hi
  exact le_trans (hph x i hi) (askSp_bound d e D hD x.length)

/-! ## 3. `Fin k` / `Fin m` 形态（`reindex` + `mapSym`，机械）

`exists_fin_form`（`CollapseFinal`）只做 `EnumLoop.loopTM` 一种形状。这里给**通用版**：
任意 `TM Q Γ`（`Q`、`Γ` 有限且非空）都能搬成 `TM (Fin (card Q)) (Fin (card Γ))`，
`acceptsInSpace` 判定结果**逐字相同**。

两步：`TM.reindex (Fintype.equivFin Q)` 换状态名，`TM.mapSym (Fintype.equivFin Γ)` 换字母表。 -/

/-- **通用 `Fin` 形态**：任意有限状态 / 有限字母表机器 → `TM (Fin k) (Fin m)`，
判定结果逐字不变（步数上限 `configCount k m S` 照旧）。 -/
theorem exists_fin_form_general {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] [Nonempty Q] [Nonempty Γ] (M : TM Q Γ) :
    ∃ (k m : ℕ) (N : TM (Fin k) (Fin m)),
      0 < k ∧ 0 < m ∧
      ∀ x S, acceptsInSpace N x S = M.acceptsInSpaceBound x S (configCount k m S) := by
  classical
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let eΓ : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  refine ⟨Fintype.card Q, Fintype.card Γ,
    ((M.reindex eQ).mapSym (fun a => eΓ a)),
    Fintype.card_pos, Fintype.card_pos, ?_⟩
  intro x S
  have hm : ((M.reindex eQ).mapSym (fun a => eΓ a)).acceptsInSpaceBound x S (configCount
      (Fintype.card Q) (Fintype.card Γ) S)
      = (M.reindex eQ).acceptsInSpaceBound x S (configCount (Fintype.card Q) (Fintype.card Γ) S) :=
    mapSym_acceptsInSpaceBound (fun a => eΓ a) eΓ.injective (M.reindex eQ) x S _
  show acceptsInSpace ((M.reindex eQ).mapSym (fun a => eΓ a)) x S = _
  rw [acceptsInSpace, hm]
  exact acceptsInSpaceBound_reindex eQ M x S _

/-- **直接装配成 `SpaceDecider`**：给定设备 `D : TM Q Γ` 与一个指数 `d`，
有一台 `Fin` 形态的 `SpaceDecider` 在**同一预算** `|x|^d + d` 上判定结果完全一致。 -/
theorem exists_spaceDecider_of_device {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] [Nonempty Q] [Nonempty Γ] (D : TM Q Γ) (d : ℕ) :
    ∃ s : SpaceDecider, s.d = d ∧ ∀ x : List Bool,
      acceptsInSpace s.M x (x.length ^ d + d)
        = D.acceptsInSpaceBound x (x.length ^ d + d)
            (configCount s.k s.m (x.length ^ d + d)) := by
  classical
  obtain ⟨k, m, N, hk, hm, hN⟩ := exists_fin_form_general D
  exact ⟨⟨k, m, N, d⟩, rfl, fun x => hN x (x.length ^ d + d)⟩

/-- **`askRoundBK` 的 `Fin` 形态**（设备专用）：状态集是
`(Q ⊕ Ctl k Qs) ⊕ (Fin k × (Q ⊕ Ctl k Qs))`，字母表 `Γ`，都能搬干净。
`Fintype (Ctl k Qs)` 是唯一的外部机械件（`inductive` 4 构造子，`deriving` 即可）。 -/
theorem askRoundBK_fin_form {Q Qs Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Qs] [DecidableEq Qs] [Fintype Γ] [DecidableEq Γ]
    [Nonempty Γ] [Nonempty Q] (k : ℕ) [Fintype (Ctl k Qs)]
    (D : TM ((Q ⊕ Ctl k Qs) ⊕ (Fin k × (Q ⊕ Ctl k Qs))) Γ) :
    ∃ s : SpaceDecider, ∀ x S,
      acceptsInSpace s.M x S
        = D.acceptsInSpaceBound x S (configCount s.k s.m S) := by
  classical
  haveI : Nonempty ((Q ⊕ Ctl k Qs) ⊕ (Fin k × (Q ⊕ Ctl k Qs))) :=
    ⟨Sum.inl (Sum.inl (Classical.arbitrary Q))⟩
  obtain ⟨k', m', N, _, _, hN⟩ := exists_fin_form_general D
  exact ⟨⟨k', m', N, 0⟩, hN⟩

end SelfRefStep
end PvsNP

#print axioms PvsNP.SelfRefStep.hstep_of_poly_bounds
#print axioms PvsNP.SelfRefStep.exists_tp_device_steps
#print axioms PvsNP.SelfRefStep.init_space_le
#print axioms PvsNP.SelfRefStep.hspace_of_step_bound
#print axioms PvsNP.SelfRefStep.askSp_bound
#print axioms PvsNP.SelfRefStep.hspace_of_phase_bound
#print axioms PvsNP.SelfRefStep.exists_fin_form_general
#print axioms PvsNP.SelfRefStep.exists_spaceDecider_of_device
#print axioms PvsNP.SelfRefStep.askRoundBK_fin_form
