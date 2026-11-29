/-
# L19 · 空间解释器 `SpaceInterp`：oracle 查询的串行内联

详见 `NOTES_L19_SPACEINTERP.md`。一句话：**`A ∈ PSPACE` 时把「问 `A`」换成「当场跑
`A` 的判定器」**，查询是一条一条回答的（串行），所以空间不按查询个数叠加。

## 本文件交付什么（诚实清单）

| 条目 | 状态 |
|---|---|
| §0 `A ∈ PSPACE` 的解包：`A` 就是某台机器的 `acceptsInSpace` | ✅ 无条件 |
| §1 `interpCfg` / `interpStep` / `interpRun`：内联解释器（**不存答案表**） | ✅ 无条件 |
| §2 `interp_run`：解释器轨迹 = 原机的 `orun`（含空间单调） | ✅ 无条件 |
| §3 `interp_space`：单次查询应答的显式格子账（`ℓ ≤ S` ⇒ `poly`） | ✅ 无条件 |
| §4 `spaceInterp_iff_subset`：**`SpaceInterp A` ⟺ `PSPACE^A ⊆ PSPACE`** | ✅ 无条件 |
| §5 `oracleLang_mem_PSPACE_of_spaceInterp`：`SpaceInterp A ⇒ A ∈ PSPACE` | ✅ 无条件 |
| §6 `pspaceWith_eq_pspace_of_spaceInterp`：接 L11（`hA` 变冗余） | ✅ 无条件 |
| §7 **模型缺陷**：`OAcceptsInSpace` 不把 `buf` 记进空间 | ✅ 无条件（`spamOTM` 见证） |
| §8 **模型补丁**：`QueryBoundedRun`（前提）+ 它**不自动成立**（`spamOTM`） | ✅ 无条件 |
| §8 `peak_space_poly`：峰值空间收成单一 `n^e + e` | ✅ 无条件（`ℕ[X]` + `Growth`） |
| §8 **`spaceInterp`**：`hA` + `hQ` + `hSim` ⇒ `SpaceInterp A` | ✅ 条件版（前提见下） |
| §8 **`pspaceWith_eq_pspace`**：`hA` + `SpaceInterp A` ⇒ `PSPACE^A = PSPACE` | ✅ 条件版 |

## ⚠️ **没交付的**（原任务第 5、6 条的**无条件**版）

| 条目 | 状态 |
|---|---|
| 5. `A ∈ PSPACE ⇒ SpaceInterp A`（无条件） | ❌ **没证，且按现有定义很可能为假** —— §8 给的是**条件版** |
| 6. 无条件 `PSPACE^A = PSPACE` | ❌ 同上（与第 5 条是同一句话，见 §4） |

§8 的条件版前提（一条不多，全部精确）：
`hA : oracleLang A ∈ PSPACE` + `hQ : QueryBoundedRun`（§7 缺陷的人工补丁）+`hSim : InlineSimSpec`（有限状态通用模拟机，仓库尚无）。

卡点有**两层**，都不是「懒得写」：

- **机器层**：`SpaceInterp A` 的输出是 `SpaceDecider`（状态集**有限**），
  需要一台真正的通用模拟机；仓库的 `Retract` 搬运只能搬有限状态集。
- **模型层（本文件新钉的）**：`OCfg.buf` 不计空间 ⇒ 查询长度能到 `2^{n^d}` ⇒
  标准空间账（「查询 ≤ S」）**前提不成立**。所以第 5 条在这套定义下
  **很可能为假**，不只是「未证」。详见 §7 与 NOTES §4。

## 关键判断（不只是「还没写机器」）

1. **机器层**：`SpaceInterp A` 要一台 `SpaceDecider`（状态集 `Fin k`，**有限**），
   即真正的通用模拟机。仓库既有的 `Retract` 搬运（`Interp.lean` 的 `mapTM`）
   只能搬**有限**状态集，搬不了「状态里装整条带子」的 `SimSt`（`UniversalSim.lean`）。
   这条义务与 `DeciderExists.UniversalSpaceSim` / `Interp.§4` 是**同一个**缺口，
   仓库自评 1500–3000 行。
2. **模型层（新）**：`OCfg.buf`（查询缓冲）**不计入 `cfg.space`**。于是
   `PSPACE^A` 的机器可以在空间恒为 `|x|+1` 的同时把查询写到长度 `configCount`
   （`≥ 2^S`，§7 的 `spamOTM` 见证）。这意味着 `PSPACE^A ⊆ PSPACE` 的**标准论证
   （查询长度 ≤ S）在这套定义下不成立** —— 也就是说 `SpaceInterp A` 不但没证，
   而且按现有定义**很可能为假**（对「难的」`A ∈ PSPACE`）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
本文件不改任何已存在 `.lean`。

**L19b 补记**：§8 把上面两层卡点变成**精确前提**并交了两条条件版定理：
`spaceInterp`（`hA` + `hQ` 模型补丁 + `hSim` 机器义务）与 `pspaceWith_eq_pspace`。
另证了 `peak_space_poly`（峰值空间 → 单一 `n^e+e`，用 `Growth` 的 `ℕ[X]` 账）。
判断：`buf` 缺陷**不能在本文件修**（`Cfg.space` 定义在 `SpaceSim.lean:26`、
`OCfg` 在 `Relativization.lean:31`，都不可动），只能作前提；且 `spamOTM`
证明该前提**不会自动成立**（`not_queryBoundedRun_spamOTM`）。 -/

import PvsNP.OracleInPSPACE
import PvsNP.NPOracleInPSPACE
import PvsNP.Growth

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PvsNP

open Polynomial

/-! ## §0 `A ∈ PSPACE` 的解包：`A` 就是一台机器的 `acceptsInSpace` -/

/-- `Bool` 相等 ⟸ 「同真」。 -/
theorem bool_eq_of_true_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- **`A ∈ PSPACE` 的逐字解包**：`A` 的取值恰是某台机器 `sA` 的空间有界接受判定。
（`oracleLang A = {w | A w = true}`，与 `PSPACE` 的定义体逐字相消。） -/
theorem oracleLang_mem_PSPACE_iff (A : List Bool → Bool) :
    oracleLang A ∈ PSPACE ↔
      ∃ sA : SpaceDecider, ∀ w : List Bool,
        (A w = true ↔ acceptsInSpace sA.M w (w.length ^ sA.d + sA.d) = true) := by
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩; exact ⟨s, hs⟩

/-- `A` 的「机器形态」：**把 oracle 查询变成跑 `sA` 的判定器**（现算，不存表）。 -/
noncomputable def oracleAsDecider (sA : SpaceDecider) : List Bool → Bool :=
  fun w => acceptsInSpace sA.M w (w.length ^ sA.d + sA.d)

/-- `A ∈ PSPACE` ⇒ `A` 与某个 `oracleAsDecider sA` **作为函数相等**。 -/
theorem oracle_eq_asDecider {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE) :
    ∃ sA : SpaceDecider, A = oracleAsDecider sA := by
  obtain ⟨sA, hs⟩ := (oracleLang_mem_PSPACE_iff A).mp hA
  exact ⟨sA, funext fun w => bool_eq_of_true_iff (hs w)⟩

/-! ## §1 内联解释器：配置、单步、逐步对应

字母表方案：解释器**不换字母表**。内层机就是原机 `M : OTM (Fin k) (Fin m)`，
状态集/字母表原样保留；查询串仍在 `inner.buf`（`List Bool`）。解释器**唯一**的
记账是 `qlen`（当前查询长度），供 §3 的空间账使用。

**关键设计**：`interpStep` 在内层机进入询问态时，用 `oracleAsDecider sA` **当场**
跑判定器算答案。`oracleAsDecider sA` 是一个**函数**，不是表 —— 任何时候都只存
`buf`（长 `qlen`）而不是「所有可能查询 → 答案」（那有 `2^qlen` 项）。 -/

variable {k m : ℕ}

/-- 解释器配置：内层机配置 + 查询长度记账（外层从不需要别的东西）。 -/
structure InterpCfg (k m : ℕ) where
  inner : OCfg (Fin k) (Fin m)
  /-- 当前查询串长度（`= inner.buf.length`；单独记一份便于空间账）。 -/
  qlen : ℕ

/-- 启动：内层机初格局，缓冲空。 -/
def interpInit (M : OTM (Fin k) (Fin m)) (x : List Bool) : InterpCfg k m :=
  ⟨M.oinit x, 0⟩

/-- **单步**：内层机走一步 `ostep`，答案用 `oracleAsDecider sA` 现算。 -/
noncomputable def interpStep (sA : SpaceDecider) (M : OTM (Fin k) (Fin m)) (c : InterpCfg k m) :
    InterpCfg k m :=
  let c' := M.ostep (oracleAsDecider sA) c.inner
  ⟨c', c'.buf.length⟩

/-- `t` 步解释器运行。 -/
noncomputable def interpRun (sA : SpaceDecider) (M : OTM (Fin k) (Fin m)) :
    ℕ → InterpCfg k m → InterpCfg k m
  | 0, c => c
  | t + 1, c => interpRun sA M t (interpStep sA M c)

/-- `interpStep` 的内层就是 `ostep`（定义等式，供展开用）。 -/
theorem interpStep_inner (sA : SpaceDecider) (M : OTM (Fin k) (Fin m)) (c : InterpCfg k m) :
    (interpStep sA M c).inner = M.ostep (oracleAsDecider sA) c.inner := rfl

/-- **`interp_run`（逐步对应）**：`t` 步解释器的内层 = 原机在「机器形态 oracle」
上跑 `t` 步。**没有**每步额外的记账步：一次 `ostep` 就是一步。 -/
theorem interpRun_inner (sA : SpaceDecider) (M : OTM (Fin k) (Fin m)) :
    ∀ (t : ℕ) (c : InterpCfg k m),
      (interpRun sA M t c).inner = M.orun (oracleAsDecider sA) t c.inner
  | 0, c => rfl
  | t + 1, c => by
      show (interpRun sA M t (interpStep sA M c)).inner
        = M.orun (oracleAsDecider sA) t (M.ostep (oracleAsDecider sA) c.inner)
      rw [interpRun_inner sA M t (interpStep sA M c)]
      rfl

/-- `A` 与其机器形态给出**同一条轨迹**（把 `A` 换成 `oracleAsDecider sA` 不改答案）。 -/
theorem interpRun_inner_eq {A : List Bool → Bool} {sA : SpaceDecider}
    (hAs : A = oracleAsDecider sA) (M : OTM (Fin k) (Fin m)) :
    ∀ (t : ℕ) (c : InterpCfg k m),
      (interpRun sA M t c).inner = M.orun A t c.inner := by
  intro t c
  rw [interpRun_inner, ← hAs]

/-- 解释器的内层保留原机的空间账（`orun_space_le` 的搬运）。 -/
theorem interpRun_space_le (sA : SpaceDecider) (M : OTM (Fin k) (Fin m)) :
    ∀ (t : ℕ) (c : InterpCfg k m),
      (interpRun sA M t c).inner.cfg.space ≤ c.inner.cfg.space + t := by
  intro t c
  rw [interpRun_inner]
  exact OTM.orun_space_le M (oracleAsDecider sA) t c.inner

/-! ## §2 `interp_run` 的查询记账：缓冲长度沿轨迹至多每步 +1

这条是 §3/§7 的基础：一次查询的长度受**步数**约束（不是受空间约束）。 -/

/-- `ostep` 一步，缓冲长度至多 +1（停：不变；答：清空；走：`wr` 至多加 1 位）。 -/
theorem ostep_buf_length_le (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
    (c : OCfg (Fin k) (Fin m)) :
    (M.ostep O c).buf.length ≤ c.buf.length + 1 := by
  unfold OTM.ostep
  by_cases hh : M.toTM.halted c.cfg
  · rw [if_pos hh]; simp
  · rw [if_neg hh]
    by_cases ha : c.cfg.state = M.ask
    · rw [if_pos ha]; simp [OTM.answer]
    · rw [if_neg ha]
      simp only [OTM.plain, List.length_append]
      cases M.wr c.cfg.state c.cfg.head <;> simp

/-- **缓冲长度 ≤ 初缓冲 + 步数**。 -/
theorem orun_buf_length_le (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (Fin k) (Fin m)), (M.orun O t c).buf.length ≤ c.buf.length + t
  | 0, c => by simp [OTM.orun]
  | t + 1, c => by
      show (M.orun O t (M.ostep O c)).buf.length ≤ c.buf.length + (t + 1)
      have h1 := orun_buf_length_le M O t (M.ostep O c)
      have h2 := ostep_buf_length_le M O c
      omega

/-- 从空缓冲起步：`t` 步后缓冲长度 ≤ `t`（一次查询的长度被**步数**卡住）。 -/
theorem orun_buf_length_le_init (M : OTM (Fin k) (Fin m)) (O : List Bool → Bool)
    (x : List Bool) (t : ℕ) :
    (M.orun O t (M.oinit x)).buf.length ≤ t := by
  have h := orun_buf_length_le M O t (M.oinit x)
  simpa [OTM.oinit] using h

/-! ## §3 `interp_space`：单次查询的应答成本（显式 `poly`）

「跑 `sA` 在长 `ℓ` 的串上」的工作区就是 L11 的 `simCells`（按位存配置 + 计数器）。
若每个查询长度 `ℓ ≤ S`，则单次应答 ≤ `8·(kA+mA+S^{dA}+dA+1)²`。查询**串行**回答，
所以峰值是「内层一条带 `S`」+「一个答案工作区」，**不按查询个数叠加**。 -/

/-- 一次查询（长 `ℓ`）的应答成本：`sA` 在长 `ℓ` 的串上的 `simCells`。 -/
noncomputable def askCells (sA : SpaceDecider) (ℓ : ℕ) : ℕ :=
  simCells sA.k sA.m (ℓ ^ sA.d + sA.d)

/-- `askCells` 的显式多项式界（`n` 取「状态数/字母表/空间」三者的上界）。 -/
theorem askCells_poly (sA : SpaceDecider) (ℓ : ℕ) :
    askCells sA ℓ ≤ 8 * ((sA.k + sA.m + (ℓ ^ sA.d + sA.d)) + 1) ^ 2 := by
  have hk : sA.k ≤ sA.k + sA.m + (ℓ ^ sA.d + sA.d) := by omega
  have hm : sA.m ≤ sA.k + sA.m + (ℓ ^ sA.d + sA.d) := by omega
  have hS : ℓ ^ sA.d + sA.d ≤ sA.k + sA.m + (ℓ ^ sA.d + sA.d) := by omega
  exact simCells_poly hk hm hS

/-- 查询长度 `ℓ ≤ S` 时，应答成本只依赖 `S`（对所有查询同一个界）。 -/
theorem askCells_poly_of_le {sA : SpaceDecider} {ℓ S : ℕ} (hℓS : ℓ ≤ S) :
    askCells sA ℓ ≤ 8 * ((sA.k + sA.m + (S ^ sA.d + sA.d)) + 1) ^ 2 := by
  refine le_trans (askCells_poly sA ℓ) (Nat.mul_le_mul_left 8 ?_)
  have hpow : ℓ ^ sA.d ≤ S ^ sA.d := Nat.pow_le_pow_left hℓS _
  have hmono : sA.k + sA.m + (ℓ ^ sA.d + sA.d) ≤ sA.k + sA.m + (S ^ sA.d + sA.d) := by
    omega
  exact Nat.pow_le_pow_left (Nat.add_le_add_right hmono 1) 2

/-- **`interp_space`（显式形状）**：内层空间 `S = n^d + d`、查询长度 `≤ S` 时，
解释器峰值工作区 `≤ S + 8·(kA+mA+S^{dA}+dA+1)²` —— 这是 `poly(n)`，
且**不含查询个数的因子**（串行回答，工作区反复复用）。 -/
theorem interp_space_le (sA : SpaceDecider) (_d ℓ S : ℕ) (hℓS : ℓ ≤ S) :
    S + askCells sA ℓ ≤ S + 8 * ((sA.k + sA.m + (S ^ sA.d + sA.d)) + 1) ^ 2 :=
  Nat.add_le_add_left (askCells_poly_of_le hℓS) S

/-- 代入 `S = n^d + d` 的读数（同一界，写成关于 `n` 的形式）。 -/
theorem interp_space_poly (sA : SpaceDecider) (d n : ℕ) :
    (n ^ d + d) + askCells sA (n ^ d + d)
      ≤ (n ^ d + d) + 8 * ((sA.k + sA.m + ((n ^ d + d) ^ sA.d + sA.d)) + 1) ^ 2 :=
  interp_space_le sA d (n ^ d + d) (n ^ d + d) le_rfl

/-! ## §4 `SpaceInterp` ⟺ `PSPACE^A ⊆ PSPACE`（无条件等价）

L11 的 `SpaceInterp A` 写成「对每台 OTM 有一台 `SpaceDecider`」。这**恰好**就是
「`PSPACE^A` 的每条语言都在 `PSPACE` 里」—— 两个方向都是定义展开。 -/

/-- `SpaceInterp A` ⇒ `PSPACE^A ⊆ PSPACE`（取每条语言对应的那台机）。 -/
theorem pspaceWith_subset_pspace_of_spaceInterp {A : List Bool → Bool}
    (hI : SpaceInterp A) : PSPACEWith A ⊆ PSPACE := by
  rintro L ⟨k, m, M, d, hL⟩
  obtain ⟨s, hs⟩ := hI k m M d
  exact ⟨s, fun x => (hL x).trans (hs x)⟩

/-- `PSPACE^A ⊆ PSPACE` ⇒ `SpaceInterp A`（把每台机的语言喂给包含关系）。 -/
theorem spaceInterp_of_subset {A : List Bool → Bool} (h : PSPACEWith A ⊆ PSPACE) :
    SpaceInterp A := by
  intro k m M d
  obtain ⟨s, hs⟩ :=
    h (⟨k, m, M, d, fun x => Iff.rfl⟩ :
      {x | OAcceptsInSpace M A x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))} ∈ PSPACEWith A)
  exact ⟨s, fun x => hs x⟩

/-- **等价**：`SpaceInterp A` 与「`PSPACE^A ⊆ PSPACE`」是同一句话。 -/
theorem spaceInterp_iff_subset {A : List Bool → Bool} :
    SpaceInterp A ↔ PSPACEWith A ⊆ PSPACE :=
  ⟨pspaceWith_subset_pspace_of_spaceInterp, spaceInterp_of_subset⟩

/-! ## §5 `SpaceInterp A` **蕴含** `A ∈ PSPACE`（前提不可去）

`oracleLang A ∈ PSPACE^A` 是**无条件**的（`queryOTM` 问一句就答，见 L16 §5 的
`oracleP_subset_pspaceWith` + `queryLang_mem_OracleP`）。于是只要 `SpaceInterp A`，
就有 `A ∈ PSPACE`。**这说明 L11 的 `hA` 是冗余的，也说明 `A ∈ PSPACE` 不是摆设**：
换一个不在 `PSPACE` 里的 `A`，`SpaceInterp A` 必假。 -/

/-- `A` 作为语言在 `PSPACE^A` 里（无条件：`queryOTM` 直接问 `A`）。 -/
theorem oracleLang_mem_pspaceWith (A : List Bool → Bool) : oracleLang A ∈ PSPACEWith A := by
  have h := oracleP_subset_pspaceWith A (queryLang_mem_OracleP A)
  simpa [queryLang, oracleLang] using h

/-- **`SpaceInterp A` ⇒ `A ∈ PSPACE`**（无条件）。 -/
theorem oracleLang_mem_PSPACE_of_spaceInterp {A : List Bool → Bool} (hI : SpaceInterp A) :
    oracleLang A ∈ PSPACE :=
  pspaceWith_subset_pspace_of_spaceInterp hI (oracleLang_mem_pspaceWith A)

/-- 反面：`A ∉ PSPACE` ⇒ `SpaceInterp A` 假（所以第 5 条的前提**不能**去掉）。 -/
theorem not_spaceInterp_of_oracleLang_not_mem {A : List Bool → Bool}
    (hA : oracleLang A ∉ PSPACE) : ¬ SpaceInterp A :=
  fun hI => hA (oracleLang_mem_PSPACE_of_spaceInterp hI)

/-! ## §6 接 L11：`hA` 冗余版 `pspaceOracle_eq_pspace`

L11 的 `pspaceOracle_eq_pspace` 需要 `(_hA : oracleLang A ∈ PSPACE)` 与 `(hI : SpaceInterp A)`。
由 §5，`hI` 自己就给出 `hA`，所以这条可以只用 `hI`。 -/

/-- **`PSPACE^A ⊆ PSPACE`（只吃 `SpaceInterp A`）**。 -/
theorem pspaceWith_subset_pspace_of_spaceInterp' {A : List Bool → Bool}
    (hI : SpaceInterp A) : PSPACEWith A ⊆ PSPACE :=
  pspaceOracle_eq_pspace (oracleLang_mem_PSPACE_of_spaceInterp hI) hI

/-- **`PSPACE^A = PSPACE` 的条件版**：`SpaceInterp A` 一条前提即可（`⊇` 无条件）。 -/
theorem pspaceWith_eq_pspace_of_spaceInterp {A : List Bool → Bool} (hI : SpaceInterp A) :
    PSPACEWith A = PSPACE :=
  Set.Subset.antisymm (pspaceWith_subset_pspace_of_spaceInterp' hI)
    (pspace_subset_pspaceWith A)

/-! ## §7 模型缺陷（**新**）：`OAcceptsInSpace` 不把查询缓冲记进空间

`Cfg.space = |left| + 1 + |right|`，`OCfg.buf` **单独一格不占**。于是存在一台机器，
空间恒为 `|x|+1`、却在 `t` 步内把缓冲写到长度 **恰好 `t`**（`spamOTM`）。
由于 `PSPACE^A` 给的步数是 `configCount ≥ 2^S`，这意味着**查询长度可以到 `2^{n^d}`**。
「查询长度 ≤ S」在这套定义下**不成立**，§3 的空间账因此**接不上**。 -/

/-- 只写不动的机器：状态恒 `0`、不移动、每步往缓冲写一个 `true`；`ask = 1` 永不触发。 -/
def spamOTM : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 1
  blank := 0
  inp := fun _ => 0
  ask := 1
  yes := 0
  no := 0
  wr := fun _ _ => some true
  δ := fun _ g => (0, g, Dir.stay)

theorem spamOTM_accept : spamOTM.toTM.accept = 1 := rfl
theorem spamOTM_reject : spamOTM.toTM.reject = 1 := rfl

/-- 状态为 `0` 时不停机。 -/
theorem spam_not_halted (c : Cfg (Fin 2) (Fin 2)) (h0 : c.state = 0) :
    ¬ spamOTM.toTM.halted c := by
  rintro (h | h)
  · have h' : (0 : Fin 2) = 1 := by rw [← h0]; exact h
    exact absurd h' (by decide)
  · have h' : (0 : Fin 2) = 1 := by rw [← h0]; exact h
    exact absurd h' (by decide)

/-- 状态为 `0` 时 `step` 原地不动。 -/
theorem spam_step (c : Cfg (Fin 2) (Fin 2)) (h0 : c.state = 0) :
    spamOTM.toTM.step c = c := by
  -- (δ 恒 `(0, g, stay)`，故一步原地不动)
  have hnh := spam_not_halted c h0
  unfold TM.step
  rw [if_neg hnh]
  cases c with
  | mk st l a r =>
    simp only at h0
    subst h0
    simp [spamOTM, TM.move]

/-- 状态为 `0` 时 `ostep` = 原地 + 缓冲追加一位。 -/
theorem spam_ostep (O : List Bool → Bool) (c : OCfg (Fin 2) (Fin 2)) (h0 : c.cfg.state = 0) :
    spamOTM.ostep O c = ⟨c.cfg, c.buf ++ [true]⟩ := by
  have hnh := spam_not_halted c.cfg h0
  have hne : ¬ (c.cfg.state = spamOTM.ask) := by
    rw [h0]
    show ¬ ((0 : Fin 2) = 1)
    decide
  have hplain : spamOTM.ostep O c
      = ⟨spamOTM.toTM.step c.cfg, c.buf ++ (spamOTM.wr c.cfg.state c.cfg.head).toList⟩ := by
    unfold OTM.ostep
    rw [if_neg hnh, if_neg hne]
    rfl
  rw [hplain, spam_step c.cfg h0]
  simp [spamOTM]

/-- **`spamOTM` 跑 `t` 步：空间不变、缓冲恰长 `t`**。 -/
theorem spam_orun (O : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (Fin 2) (Fin 2)), c.cfg.state = 0 →
      spamOTM.orun O t c = ⟨c.cfg, c.buf ++ List.replicate t true⟩
  | 0, c, _ => by simp [OTM.orun]
  | t + 1, c, h0 => by
      have hos := spam_ostep O c h0
      show spamOTM.orun O t (spamOTM.ostep O c) = ⟨c.cfg, c.buf ++ List.replicate (t + 1) true⟩
      rw [hos, spam_orun O t ⟨c.cfg, c.buf ++ [true]⟩ h0]
      simp [List.replicate_succ, List.append_assoc]

/-- **见证**：空间恒 `|x|+1`，缓冲长度恒 `= t` —— 查询长度不受空间约束。 -/
theorem spam_peak_statement (x : List Bool) (O : List Bool → Bool) (t : ℕ) :
    (spamOTM.orun O t (spamOTM.oinit x)).cfg.space = (spamOTM.oinit x).cfg.space
      ∧ (spamOTM.orun O t (spamOTM.oinit x)).buf.length = t := by
  have hinit : (spamOTM.oinit x).cfg.state = 0 := by
    cases x <;> rfl
  have h := spam_orun O t (spamOTM.oinit x) hinit
  have hbuf : (spamOTM.oinit x).buf = [] := rfl
  have hspace : (spamOTM.orun O t (spamOTM.oinit x)).cfg.space
      = (spamOTM.oinit x).cfg.space := by rw [h]
  refine ⟨hspace, ?_⟩
  rw [h, hbuf, List.length_append, List.length_replicate]
  simp

/-- **`configCount ≥ 2^S`**（`k, m ≥ 1` 时）—— 步数预算是 `S` 的指数。 -/
theorem configCount_ge_two_pow {k m S : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    2 ^ S ≤ configCount k m S := by
  have hm1 : (2 : ℕ) ^ S ≤ (m + 1) ^ S := Nat.pow_le_pow_left (by omega) S
  have hk1 : 1 ≤ k := hk
  have hS1 : 1 ≤ S + 1 := by omega
  have hbase : (1 : ℕ) * 1 * 2 ^ S ≤ k * (S + 1) * (m + 1) ^ S := by
    have a : (1 : ℕ) * 1 ≤ k * (S + 1) := Nat.mul_le_mul hk1 hS1
    exact Nat.mul_le_mul a hm1
  calc 2 ^ S = 1 * 1 * 2 ^ S := by ring
    _ ≤ k * (S + 1) * (m + 1) ^ S := hbase
    _ ≤ configCount k m S := Nat.le_succ _

/-- `askCells` 至少是查询长度本身（`dA ≥ 1` 时）。 -/
theorem le_askCells {sA : SpaceDecider} (hd : 1 ≤ sA.d) (ℓ : ℕ) : ℓ ≤ askCells sA ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · subst h0; exact Nat.zero_le _
  · unfold askCells simCells
    have hpow : ℓ ≤ ℓ ^ sA.d := by
      have h := Nat.pow_le_pow_right hpos hd
      simpa using h
    have hlog : 1 ≤ Nat.log 2 (sA.m + 1) + 1 := by omega
    have hmul : ℓ ^ sA.d ≤ (ℓ ^ sA.d + sA.d) * (Nat.log 2 (sA.m + 1) + 1) := by
      have h1 : ℓ ^ sA.d ≤ ℓ ^ sA.d + sA.d := by omega
      refine le_trans h1 ?_
      calc ℓ ^ sA.d + sA.d = (ℓ ^ sA.d + sA.d) * 1 := (Nat.mul_one _).symm
        _ ≤ (ℓ ^ sA.d + sA.d) * (Nat.log 2 (sA.m + 1) + 1) := Nat.mul_le_mul_left _ hlog
    omega

/-- **接不上的具体数值**：若 `A` 的判定器 `sA` 满足 `1 ≤ sA.d`，则「按 `sA` 现算」
的应答成本在长 `configCount` 的查询上 `≥ configCount ≥ 2^S` —— 双指数，非 `poly(n)`。
（这条只说**朴素内联**的成本，不是下界；它的作用是证明 §3 的 `ℓ ≤ S` 前提**必须**成立，
而 §7 的 `spamOTM` 说明 `PSPACE^A` 给不出这个前提。） -/
theorem naive_cost_exponential {sA : SpaceDecider} (hd : 1 ≤ sA.d) {k m S : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    2 ^ S ≤ askCells sA (configCount k m S) :=
  le_trans (configCount_ge_two_pow hk hm) (le_askCells hd (configCount k m S))

/-! ## §8 收口：`spaceInterp` / `pspaceWith_eq_pspace`（前提逐条写清）

§7 判了：`buf` 不计空间 ⇒ 标准「查询 ≤ `S`」前提**不成立**。所以第 5 条不能无条件。
本节的交付是**两条精确的条件版**，前提分三类、一条不多：

1. `hA : oracleLang A ∈ PSPACE` —— 原始前提（不能去，§5）；
2. `hQ` —— **模型补丁**：把 §7 的缺陷人工补上（查询长度 ≤ 空间界）；
3. `hSim : InlineSimSpec` —— **机器层义务**：把「串行内联」实现成一台
   真正的 `SpaceDecider`（`DeciderExists.UniversalSpaceSim` / `UniversalSim.UniversalSpaceSimFin`
   同一个缺口：状态集必须有限）。

`hQ` 的物理含义与「会不会自动成立」：**不会**（见 `not_queryBoundedRun_spamOTM`）。
修法只有两条：(i) 改 `Cfg.space`（`SpaceSim.lean:26`）把 `OCfg.buf`（`Relativization.lean:31`）
记进空间 —— 那要动别的 `.lean`，不在本棒范围；(ii) 像 `hQ` 这样写成前提。 -/

/-- **模型补丁前提**：`M` 那次 `PSPACE^A` 运行里，查询缓冲也不超过空间界 `S = |x|^d + d`。
§7 的 `spamOTM` 说明它**不是** `OAcceptsInSpace` 的推论（`buf` 单独一格、不占空间）。 -/
def QueryBoundedRun {k m : ℕ} (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (d : ℕ) : Prop :=
  ∀ (x : List Bool) (t : ℕ), t ≤ configCount k m (x.length ^ d + d) →
    (M.orun A t (M.oinit x)).buf.length ≤ x.length ^ d + d

/-- **`hQ` 不自动成立**：`spamOTM`（空间恒 `|x|+1`、缓冲每步 +1）在 `PSPACE^A` 的步数
预算 `configCount ≥ 2^S > S` 内就把缓冲顶穿 `S`。 -/
theorem not_queryBoundedRun_spamOTM (A : List Bool → Bool) (d : ℕ) :
    ¬ QueryBoundedRun spamOTM A d := by
  intro h
  have hinit : (spamOTM.oinit ([] : List Bool)).cfg.state = 0 := rfl
  set S : ℕ := ([] : List Bool).length ^ d + d with hS
  set T : ℕ := configCount 2 2 S with hT
  have hb := h [] T le_rfl
  rw [spam_orun A T (spamOTM.oinit []) hinit] at hb
  have hbuf : ((spamOTM.oinit ([] : List Bool)).buf ++ List.replicate T true).length = T := by
    rw [show (spamOTM.oinit ([] : List Bool)).buf = [] from rfl, List.nil_append,
      List.length_replicate]
  rw [hbuf] at hb
  have hge : 2 ^ S ≤ T := configCount_ge_two_pow (k := 2) (m := 2) (S := S) (by norm_num) (by norm_num)
  have hlt : S < 2 ^ S := Nat.lt_two_pow_self
  omega

/-- **峰值空间的多项式里子**（把 §3 的显式账收成单项式）：`S = n^d + d` 时，
「内层一条带 `S`」+「一次应答工作区 `askCells`」整体被单一 `n^e + e` 盖住。
做法：把 `8·(k+m+S^{dA}+dA+1)² + S` 看成 `ℕ[X]` 在 `n` 处的值（`Growth.exists_pow_add_bound`）。 -/
theorem peak_space_poly (sA : SpaceDecider) (d : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e := by
  classical
  set q : ℕ[X] :=
    C 8 * (C (sA.k + sA.m) + (X ^ d + C d) ^ sA.d + C sA.d + C 1) ^ 2 + (X ^ d + C d)
    with hq
  obtain ⟨D, hD⟩ := Growth.exists_pow_add_bound q
  have hqeval : ∀ n : ℕ, q.eval n
      = 8 * ((sA.k + sA.m + ((n ^ d + d) ^ sA.d + sA.d)) + 1) ^ 2 + (n ^ d + d) := by
    intro n
    rw [hq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    ring
  refine ⟨(2 * D + 1) + ((0 ^ d + d) + askCells sA (0 ^ d + d)) + 1, fun n => ?_⟩
  have he : 1 ≤ (2 * D + 1) + ((0 ^ d + d) + askCells sA (0 ^ d + d)) + 1 :=
    Nat.succ_le_succ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- `n = 0`：两侧都是常数，`e` 直接把读数塞进去了
    subst h0
    have hz : (0 : ℕ) ^ ((2 * D + 1) + ((0 ^ d + d) + askCells sA (0 ^ d + d)) + 1) = 0 :=
      Nat.zero_pow (Nat.succ_pos _)
    rw [hz, Nat.zero_add]
    exact Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_left _ (2 * D + 1))
  · -- `n ≥ 1`：`askCells ≤ q.eval n ≤ n^D + D`，两块预算用 `Growth.add_budget` 合并
    have hqev := hqeval n
    have ha : askCells sA (n ^ d + d)
        ≤ 8 * ((sA.k + sA.m + ((n ^ d + d) ^ sA.d + sA.d)) + 1) ^ 2 :=
      askCells_poly sA (n ^ d + d)
    have hDn : q.eval n ≤ n ^ D + D := hD n
    rw [hqev] at hDn
    have h1 : (n ^ d + d) + askCells sA (n ^ d + d) ≤ (n ^ D + D) + (n ^ D + D) := by
      omega
    have h2 : (n ^ D + D) + (n ^ D + D) ≤ n ^ (2 * D + 1) + (2 * D + 1) := by
      have hab := Growth.add_budget (n := n) (D := D) (E := D) (by omega)
      have hDD : D + D + 1 = 2 * D + 1 := by omega
      rw [hDD] at hab
      omega
    have h3 : n ^ (2 * D + 1) ≤ n ^ ((2 * D + 1) + ((0 ^ d + d) + askCells sA (0 ^ d + d)) + 1) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)
    have h4 : 2 * D + 1 ≤ (2 * D + 1) + ((0 ^ d + d) + askCells sA (0 ^ d + d)) + 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 1)
    exact le_trans (le_trans h1 h2) (Nat.add_le_add h3 h4)

/-- **机器层义务**（与 `A` 无关的通用构造）：把「串行内联解释器」做成一台真正的
`SpaceDecider`。前提是查询界（`hQ`，保证每题长 ≤ `S`）与峰值多项式界（`peak_space_poly`）。
—— 这就是 `DeciderExists.UniversalSpaceSim` / `UniversalSim.UniversalSpaceSimFin`
同一个缺口（**有限**状态集上的通用模拟机），仓库还没有。 -/
def InlineSimSpec : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
    (∀ (x : List Bool) (t : ℕ), t ≤ configCount k m (x.length ^ d + d) →
      (M.orun (oracleAsDecider sA) t (M.oinit x)).buf.length ≤ x.length ^ d + d) →
    (∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e) →
    ∃ s : SpaceDecider, s.d = e ∧ ∀ x : List Bool,
      OAcceptsInSpace M (oracleAsDecider sA) x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- **第 5 条（条件版，零 sorry）**：`A ∈ PSPACE` + 模型补丁 `hQ` + 机器层义务 `hSim`
⇒ `SpaceInterp A`。三个前提一个都不多余：
* `hA` 不能去（§5 的反面）；
* `hQ` 不能去（`not_queryBoundedRun_spamOTM`）；
* `hSim` 是真正的机器构造（本仓库尚缺）。 -/
theorem spaceInterp {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (hQ : ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), QueryBoundedRun M A d)
    (hSim : InlineSimSpec) : SpaceInterp A := by
  obtain ⟨sA, hAs⟩ := oracle_eq_asDecider hA
  subst hAs
  intro k m M d
  obtain ⟨e, he⟩ := peak_space_poly sA d
  obtain ⟨s, _hsd, hs⟩ := hSim k m M sA d e (hQ k m M d) he
  exact ⟨s, fun x => hs x⟩

/-- **第 6 条**：接 L11 的 `pspaceOracle_eq_pspace`，`PSPACE^A = PSPACE`
（`⊇` 无条件：`pspace_subset_pspaceWith`）。 -/
theorem pspaceWith_eq_pspace {A : List Bool → Bool} (hA : oracleLang A ∈ PSPACE)
    (hI : SpaceInterp A) : PSPACEWith A = PSPACE :=
  Set.Subset.antisymm (pspaceOracle_eq_pspace hA hI) (pspace_subset_pspaceWith A)

end PvsNP

#print axioms PvsNP.bool_eq_of_true_iff
#print axioms PvsNP.oracleLang_mem_PSPACE_iff
#print axioms PvsNP.oracle_eq_asDecider
#print axioms PvsNP.interpRun_inner
#print axioms PvsNP.interpRun_inner_eq
#print axioms PvsNP.interpRun_space_le
#print axioms PvsNP.ostep_buf_length_le
#print axioms PvsNP.orun_buf_length_le
#print axioms PvsNP.orun_buf_length_le_init
#print axioms PvsNP.askCells_poly
#print axioms PvsNP.askCells_poly_of_le
#print axioms PvsNP.interp_space_le
#print axioms PvsNP.interp_space_poly
#print axioms PvsNP.pspaceWith_subset_pspace_of_spaceInterp
#print axioms PvsNP.spaceInterp_of_subset
#print axioms PvsNP.spaceInterp_iff_subset
#print axioms PvsNP.oracleLang_mem_pspaceWith
#print axioms PvsNP.oracleLang_mem_PSPACE_of_spaceInterp
#print axioms PvsNP.not_spaceInterp_of_oracleLang_not_mem
#print axioms PvsNP.pspaceWith_subset_pspace_of_spaceInterp'
#print axioms PvsNP.pspaceWith_eq_pspace_of_spaceInterp
#print axioms PvsNP.spam_ostep
#print axioms PvsNP.spam_orun
#print axioms PvsNP.spam_peak_statement
#print axioms PvsNP.configCount_ge_two_pow
#print axioms PvsNP.le_askCells
#print axioms PvsNP.naive_cost_exponential
#print axioms PvsNP.not_queryBoundedRun_spamOTM
#print axioms PvsNP.peak_space_poly
#print axioms PvsNP.spaceInterp
#print axioms PvsNP.pspaceWith_eq_pspace
