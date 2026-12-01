/-
# S2-N67 · `SliceGapFor codeOracle2` 的证书搜索机：峰值空间记账

`RelativizationBarrier.exists_collapse_of_sliceGap` 已经把 BGS 坍缩方向压成一格：

    SliceGapFor codeOracle2
      := ∀ (j : ℕ) (q : ℕ[X]), ∃ s : SpaceDecider, ∀ x,
           acceptsInSpace s.M x (|x| ^ s.d + s.d) = true ↔ x ∈ oracleSliceLang codeOracle2 j q

（`TqbfRoute.lean`）。本文件**不造那台机**（那是几千行的机器工程，仓库自评
1500–3000 行，见 `SpaceInterp` 头注），而是把造机**唯一的技术性坑**——
「`codeQuery` 解码 + 内联应答到底吃多少空间」——算清楚，并把「空间界不是障碍」
这件事机检出来。

## 交付清单

| § | 内容 | 状态 |
|---|---|---|
| §1 | 查询串字段上界：`s.k s.m s.d z.length ≤ |w|`、`S < |w|`（`w = codeQuery s z S`） | ✅ 无条件 |
| §2 | **单次应答成本**：`simCells s.k s.m S ≤ 8·(|w|+1)²` —— **不依赖 `S`、不依赖 `d` 的次数** | ✅ 无条件 |
| §3 | 峰值账 `certPeak` + 主算术引理：`∃ D, ∀ n, certPeak q K n ≤ n^D + D` | ✅ 无条件（参数 `q, K` 全称） |
| §4 | 机器规格 `InlineCertSearch`（TM 层）+ 装配到 `SliceGapFor` 的**逐点**与**全档**形式 | ✅ 无条件（规格 ⇒ 结论） |
| §5 | **非空实例**：常多项式切片 `q = C c` 的 `SliceGapFor`-逐点**无条件成立**（`s.d = 1`） | ✅ 无条件 |
| §6 | 卡点：剩余义务 = 一台满足 §4 规格的 `TM`（枚举器），不是空间界 | 📄 文档 |

## 空间账（§3 的公式，抄在这里）

对固定 `(j, q)`，设验证机（`enumDecider j`）在证书 `y` 上的空间峰值是
`u = b^K + K`（`b = q.eval n`，`K` 是该验证机的空间指数），则枚举机一次跑完的峰值

    certPeak q K n  =  (b + 1)          -- 证书 + 计数器
                     + (u + 1)          -- 验证机自己的带子
                     + W                -- 当前查询串（|w| ≤ W = u + 1，因为缓冲每步至多 +1）
                     + 8·(W + 1)²       -- 用 simCells 内联回答它（§2）

主引理：`∃ D, ∀ n, certPeak q K n ≤ n^D + D`。也就是说 **`SliceGapFor` 里那个
`s.d` 存在（= §3 给出的 `D`）**，缺口纯在「把 §4 的规格实现成一台 `TM`」。

## 为什么 `codeOracle2` 能，`upspaceOracle` 不能（与 L286 的对照）

`upspaceOracle` 的查询是 `tagEncode i z`，带的是**机器编号**不带预算：回答它得按
机器 `i` 自己的精确预算 `|z|^{d_i}+d_i` 重跑，而 `d_i` 无界（`NOTES_L286` 的
`exists_tag_budget_exceeds`）⇒ 任何固定 `D` 都被某个 tag 撑爆，**空间账本身**就断了。
`codeOracle2` 的查询自带一元预算 `S`，且有接缝 `S < |w|`
（`CodeOracleRoute.codeQuery_budget_lt_length`）⇒ §2 里的 `simCells` 三个参数
全被 `|w|` 压住，`S` 的**次数不进账**。这一格正是当年换 oracle 格式的全部红利。

判据：零 sorry / 零 admit；公理只 `propext / Classical.choice / Quot.sound`。
-/
import PvsNP.CodeOracleRoute
import PvsNP.CertSearch
import PvsNP.Growth
import PvsNP.OracleInPSPACE

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 查询串的字段上界（解码时每个字段都被 `|w|` 卡住）

上游（`OracleInPSPACE`）已交了 `codeQuery_k_le` / `codeQuery_m_le` / 两个
`codeTail_length_ge_*`。这里补缺的两条：**机器次数** `s.d` 与输入 `z`，
以及 `codeTail` 里 `d` 段的位置界。 -/

/-- 第三段是一元 `s.d`（**机器次数**也 ≤ 查询长度 —— 这是 `codeOracle2` 相对
`upspaceOracle` 的关键差别之一：次数不再能无界地躲进 tag）。 -/
theorem codeTail_d_le (s : SpaceDecider) : s.d ≤ (codeTail s).length := by
  unfold codeTail
  simp only [List.length_append, CodeBits.unary_length]
  omega

/-- 对 `w = codeQuery s z S`：机器次数 `s.d ≤ |w|`。 -/
theorem codeQuery_d_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    s.d ≤ (codeQuery s z S).length := by
  rw [codeQuery_length]
  have := codeTail_d_le s
  omega

/-- 对 `w = codeQuery s z S`：输入 `z` 也 ≤ `|w|`。 -/
theorem codeQuery_z_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    z.length ≤ (codeQuery s z S).length := by
  rw [codeQuery_length]
  omega

/-- **打包**：`codeQuery` 的所有可变字段（含预算 `S`）都被查询长度压住。 -/
theorem codeQuery_fields_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    s.k ≤ (codeQuery s z S).length ∧ s.m ≤ (codeQuery s z S).length ∧
      s.d ≤ (codeQuery s z S).length ∧ S < (codeQuery s z S).length ∧
        z.length ≤ (codeQuery s z S).length :=
  ⟨codeQuery_k_le s z S, codeQuery_m_le s z S, codeQuery_d_le s z S,
    codeQuery_budget_lt_length s z S, codeQuery_z_le s z S⟩

/-! ## §2 单次内联应答的空间成本

`simCells k m S`（`OracleInPSPACE.lean:222`）是「串行模拟一台机器」的工作区格子数，
三个参数是**状态数、字母表、空间预算**。对 `codeOracle2` 的查询，三者全被 `|w|`
压住（§1），所以单次应答 `≤ 8·(|w|+1)²` —— 与 `S` 的**次数无关**。 -/

/-- **单次应答成本（本卡的核心空间账）**：`w = codeQuery s z S` 时，
回答这次查询只需 `8·(|w|+1)²` 个格子。 -/
theorem codeQuery_answer_cells_le (s : SpaceDecider) (z : List Bool) (S : ℕ) :
    simCells s.k s.m S ≤ 8 * ((codeQuery s z S).length + 1) ^ 2 :=
  simCells_poly (codeQuery_k_le s z S) (codeQuery_m_le s z S)
    (le_of_lt (codeQuery_budget_lt_length s z S))

/-- 同上，写成「查询长度 ≤ W ⇒ 成本 ≤ 8(W+1)²」的形状（`W` = 步数上界）。 -/
theorem codeQuery_answer_cells_le_of_le {s : SpaceDecider} {z : List Bool} {S W : ℕ}
    (hW : (codeQuery s z S).length ≤ W) :
    simCells s.k s.m S ≤ 8 * (W + 1) ^ 2 := by
  refine le_trans (codeQuery_answer_cells_le s z S) (Nat.mul_le_mul_left 8 ?_)
  exact Nat.pow_le_pow_left (by omega) 2

/-! ## §3 峰值账与主算术引理

对固定 `(j, q)` 的枚举机，一次跑完的空间峰值（`b = q.eval n`、`K` = 验证机空间指数）：

* `b + 1`：计数器（`b` 位）+ 当前证书（`b` 位，复用同一块）；
* `u + 1`：验证机 `enumDecider j` 自己的带子，`u = b^K + K`；
* `W`：当前查询串的暂存，`|w| ≤ 步数 = u + 1`（`orun_buf_length_le_init`）；
* `8(W+1)²`：§2 的内联应答工作区（**串行复用**，不按查询个数叠加）。

于是峰值就是下面这个函数；本节的活是把它压成**单一**指数 `n^D + D`。 -/

/-- 枚举机一次跑完的空间峰值（见文件头的公式）。 -/
noncomputable def certPeak (q : ℕ[X]) (K : ℕ) (n : ℕ) : ℕ :=
  let b := q.eval n
  let u := b ^ K + K
  let W := u + 1
  (b + 1) + (u + 1) + W + 8 * (W + 1) ^ 2

/-- `a ≤ n^E ⇒ a + 1 ≤ n^(E+1)`（`n ≥ 2`）。 -/
theorem add_one_le_pow_succ {a n E : ℕ} (hn : 2 ≤ n) (h : a ≤ n ^ E) :
    a + 1 ≤ n ^ (E + 1) := by
  have h1 : 1 ≤ n ^ E := Nat.one_le_pow E n (by omega)
  calc a + 1 ≤ n ^ E + n ^ E := by omega
    _ = n ^ E * 2 := by ring
    _ ≤ n ^ E * n := Nat.mul_le_mul_left _ hn
    _ = n ^ (E + 1) := (pow_succ n E).symm

/-- **三件套 ⇒ 单一指数**：`b, u ≤ n^E` 且 `W ≤ n^(E+1)` 时峰值 ≤ `n^(2E+8)`。 -/
theorem peakSum_le_pow {b u W n E : ℕ} (hn : 2 ≤ n) (hb : b ≤ n ^ E) (hu : u ≤ n ^ E)
    (hW : W ≤ n ^ (E + 1)) :
    (b + 1) + (u + 1) + W + 8 * (W + 1) ^ 2 ≤ n ^ (2 * E + 8) := by
  have hb1 : b + 1 ≤ n ^ (E + 1) := add_one_le_pow_succ hn hb
  have hu1 : u + 1 ≤ n ^ (E + 1) := add_one_le_pow_succ hn hu
  have hW1 : W + 1 ≤ n ^ (E + 2) := add_one_le_pow_succ hn hW
  have hsq : (W + 1) ^ 2 ≤ n ^ (2 * E + 4) := by
    calc (W + 1) ^ 2 ≤ (n ^ (E + 2)) ^ 2 := Nat.pow_le_pow_left hW1 2
      _ = n ^ ((E + 2) * 2) := (pow_mul n (E + 2) 2).symm
      _ = n ^ (2 * E + 4) := by rw [show (E + 2) * 2 = 2 * E + 4 by ring]
  have h8 : 8 * (W + 1) ^ 2 ≤ n ^ (2 * E + 7) := by
    have h8le : 8 ≤ n ^ 3 := by
      have h : (2 : ℕ) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
      simpa using h
    calc 8 * (W + 1) ^ 2 ≤ n ^ 3 * n ^ (2 * E + 4) := Nat.mul_le_mul h8le hsq
      _ = n ^ (3 + (2 * E + 4)) := (pow_add n 3 (2 * E + 4)).symm
      _ = n ^ (2 * E + 7) := by rw [show 3 + (2 * E + 4) = 2 * E + 7 by ring]
  have hfirst : (b + 1) + (u + 1) + W ≤ n ^ (2 * E + 7) := by
    have h3 : (b + 1) + (u + 1) + W ≤ 3 * n ^ (E + 1) := by omega
    have h3le : 3 * n ^ (E + 1) ≤ n ^ (2 * E + 7) := by
      have h9 : 3 ≤ n ^ 2 := by nlinarith
      calc 3 * n ^ (E + 1) ≤ n ^ 2 * n ^ (E + 1) := Nat.mul_le_mul_right _ h9
        _ = n ^ (2 + (E + 1)) := (pow_add n 2 (E + 1)).symm
        _ ≤ n ^ (2 * E + 7) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h3 h3le
  calc (b + 1) + (u + 1) + W + 8 * (W + 1) ^ 2
      ≤ n ^ (2 * E + 7) + n ^ (2 * E + 7) := Nat.add_le_add hfirst h8
    _ = 2 * n ^ (2 * E + 7) := by ring
    _ ≤ n * n ^ (2 * E + 7) := Nat.mul_le_mul_right _ hn
    _ = n ^ ((2 * E + 7) + 1) := by rw [Nat.mul_comm n, ← pow_succ]
    _ = n ^ (2 * E + 8) := by rw [show (2 * E + 7) + 1 = 2 * E + 8 by ring]

/-- 小输入（`n ≤ 1`）时的常数吸收版：峰值 ≤ 参数决定的一个常数 `P0`。 -/
theorem certPeak_le_of_small {q : ℕ[X]} {K n C0 U0 : ℕ}
    (hb : q.eval n ≤ C0) (hu : q.eval n ^ K + K ≤ U0) :
    certPeak q K n ≤ (C0 + 1) + (U0 + 1) + (U0 + 1) + 8 * (U0 + 2) ^ 2 := by
  have h1 : q.eval n + 1 ≤ C0 + 1 := by omega
  have h2 : q.eval n ^ K + K + 1 ≤ U0 + 1 := by omega
  have hs : ((q.eval n ^ K + K) + 1 + 1) ^ 2 ≤ ((U0 + 1) + 1) ^ 2 := by
    apply Nat.pow_le_pow_left
    omega
  have h8 : 8 * ((q.eval n ^ K + K) + 1 + 1) ^ 2 ≤ 8 * ((U0 + 1) + 1) ^ 2 :=
    Nat.mul_le_mul_left 8 hs
  have hU2 : (U0 + 1) + 1 = U0 + 2 := by omega
  simp only [certPeak]
  rw [← hU2]
  omega

/-- **主算术引理**：峰值空间被**单一**指数 `n^D + D` 压住，`D` 只依赖 `q` 与 `K`。 -/
theorem certPeak_le_pow (q : ℕ[X]) (K : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, certPeak q K n ≤ n ^ D + D := by
  classical
  set A : ℕ := q.eval 1 + q.natDegree with hA
  set C₀ : ℕ := A + 1 with hC₀
  set U₀ : ℕ := C₀ ^ K + K with hU₀
  set P₀ : ℕ := (C₀ + 1) + (U₀ + 1) + (U₀ + 1) + 8 * (U₀ + 2) ^ 2 with hP₀
  refine ⟨P₀ + (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8), fun n => ?_⟩
  have hbA : q.eval n ≤ n ^ A + A := by
    have h := Growth.eval_le_pow_add q n
    rw [hA]
    exact h
  by_cases hsmall : n ≤ 1
  · have hpow1 : n ^ A ≤ 1 := by
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with h0 | h1
      · subst h0; cases A <;> simp
      · subst h1; simp
    have hbC : q.eval n ≤ C₀ := by rw [hC₀]; omega
    have huU : q.eval n ^ K + K ≤ U₀ := by
      rw [hU₀]
      exact Nat.add_le_add_right (Nat.pow_le_pow_left hbC K) K
    have hpeak := certPeak_le_of_small (q := q) (K := K) (n := n) hbC huU
    omega
  · have hn : 2 ≤ n := by omega
    have hAle : A ≤ n ^ A := Growth.le_pow_self A n hn
    have hb1 : q.eval n ≤ n ^ (A + 1) := by
      calc q.eval n ≤ n ^ A + A := hbA
        _ ≤ n ^ A + n ^ A := Nat.add_le_add_left hAle _
        _ = n ^ A * 2 := by ring
        _ ≤ n ^ A * n := Nat.mul_le_mul_left _ hn
        _ = n ^ (A + 1) := (pow_succ n A).symm
    -- 指数阶梯：(A+1) 与 K 都进 `D₁`，再 +1 得 `E`
    have hA1D : A + 1 ≤ (A + 1) * (K + 1) + (K + 1) := by
      calc A + 1 = (A + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (A + 1) * (K + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (A + 1) * (K + 1) + (K + 1) := Nat.le_add_right _ _
    have hA1KD : (A + 1) * K ≤ (A + 1) * (K + 1) + (K + 1) :=
      le_trans (Nat.mul_le_mul_left (A + 1) (Nat.le_succ K)) (Nat.le_add_right _ _)
    have hbE : q.eval n ≤ n ^ ((A + 1) * (K + 1) + (K + 1) + 1) :=
      le_trans hb1 (Nat.pow_le_pow_right (by omega) (by omega))
    have huE : q.eval n ^ K + K ≤ n ^ ((A + 1) * (K + 1) + (K + 1) + 1) := by
      have hbK : q.eval n ^ K ≤ n ^ ((A + 1) * K) := Growth.pow_of_budget hn hb1
      have h1 : q.eval n ^ K ≤ n ^ ((A + 1) * (K + 1) + (K + 1)) :=
        le_trans hbK (Nat.pow_le_pow_right (by omega) hA1KD)
      have hKd : K ≤ n ^ ((A + 1) * (K + 1) + (K + 1)) :=
        le_trans (Growth.le_pow_self K n hn) (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : q.eval n ^ K + K ≤ n ^ ((A + 1) * (K + 1) + (K + 1))
          + n ^ ((A + 1) * (K + 1) + (K + 1)) := by omega
      calc q.eval n ^ K + K
          ≤ n ^ ((A + 1) * (K + 1) + (K + 1)) + n ^ ((A + 1) * (K + 1) + (K + 1)) := h2
        _ = n ^ ((A + 1) * (K + 1) + (K + 1)) * 2 := by ring
        _ ≤ n ^ ((A + 1) * (K + 1) + (K + 1)) * n :=
            Nat.mul_le_mul_left _ hn
        _ = n ^ ((A + 1) * (K + 1) + (K + 1) + 1) := (pow_succ n _).symm
    have hWE : (q.eval n ^ K + K) + 1 ≤ n ^ ((A + 1) * (K + 1) + (K + 1) + 1 + 1) :=
      add_one_le_pow_succ hn huE
    have hpeak : certPeak q K n ≤ n ^ (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8) := by
      simp only [certPeak]
      exact peakSum_le_pow hn hbE huE hWE
    have hmono : 2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8
        ≤ P₀ + (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8) := Nat.le_add_left _ _
    calc certPeak q K n ≤ n ^ (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8) := hpeak
      _ ≤ n ^ (P₀ + (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8)) :=
          Nat.pow_le_pow_right (by omega) hmono
      _ ≤ n ^ (P₀ + (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8))
          + (P₀ + (2 * ((A + 1) * (K + 1) + (K + 1) + 1) + 8)) := Nat.le_add_right _ _

/-! ## §4 机器规格与装配（TM 层，无 oracle 字段） -/

/-- **内联证书搜索机的规格**：一台普通 `TM`（`SpaceDecider` 的裸机器部分），
空间 `|x|^d + d`，接受 ⟺ 切片成员。这就是 `SliceGapFor` 在每个 `(j,q)` 上的全部要求。 -/
structure InlineCertSearch (j : ℕ) (q : ℕ[X]) where
  k : ℕ
  m : ℕ
  M : TM (Fin k) (Fin m)
  d : ℕ
  /-- 峰值空间在额度内（`SliceGapFor` 的 `SpaceDecider` 只吃 `acceptsInSpace`，
  这条是把「真的没超额度」显式记账，供 §3 的账对接）。 -/
  space_le : ∀ x : List Bool, ∀ t ≤ configCount k m (x.length ^ d + d),
    (M.run t (M.init x)).space ≤ x.length ^ d + d
  /-- 判定正确：接受 ⟺ 属于切片。 -/
  correct : ∀ x : List Bool,
    acceptsInSpace M x (x.length ^ d + d) = true ↔ x ∈ oracleSliceLang codeOracle2 j q

/-- 规格 ⇒ 逐点 `SliceGapFor` 形状（`SpaceDecider` 只是把 `k m M d` 打包）。 -/
theorem sliceGapAt_of_inlineCertSearch (j : ℕ) (q : ℕ[X]) (h : InlineCertSearch j q) :
    ∃ s : SpaceDecider, ∀ x : List Bool,
      acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang codeOracle2 j q :=
  ⟨⟨h.k, h.m, h.M, h.d⟩, h.correct⟩

/-- **全档参数化**：每个 `(j,q)` 都有规格机 ⇒ `SliceGapFor codeOracle2`。 -/
theorem sliceGapFor_codeOracle2_of_inlineCertSearch
    (h : ∀ (j : ℕ) (q : ℕ[X]), InlineCertSearch j q) : SliceGapFor codeOracle2 :=
  fun j q => sliceGapAt_of_inlineCertSearch j q (h j q)

/-- **费用单对接**：若某台机的每步空间被 `certPeak q K |x|` 压住，
§3 的 `D` 就是 `SliceGapFor` 要的那个 `s.d`（额度自动成立）。 -/
theorem spaceBound_of_peak (q : ℕ[X]) (K : ℕ) :
    ∃ D : ℕ, ∀ (k m : ℕ) (M : TM (Fin k) (Fin m)) (x : List Bool),
      (∀ t, (M.run t (M.init x)).space ≤ certPeak q K x.length) →
        ∀ t ≤ configCount k m (x.length ^ D + D),
          (M.run t (M.init x)).space ≤ x.length ^ D + D := by
  obtain ⟨D, hD⟩ := certPeak_le_pow q K
  exact ⟨D, fun k m M x hpeak t _ => le_trans (hpeak t) (hD x.length)⟩

/-! ## §5 非空实例：常多项式切片无条件成立

`q = C c` 时 `q.eval n = c` 与 `x` 无关，切片是**常数集**（要么全 space、要么空），
所以一台**立即停机**的机器就判得动它。这条是 `SliceGapFor` 在
`{q = C c}` 这一整档上的**无条件**实例（`c = 0` 给出 `q = 0`）。 -/

/-- 立即停机的判定器：`ok = true` 时 `start = accept`，`false` 时 `start = reject`。
次数 `d = 1`（初始带子 = 输入本身，`|x| + 1` 格正好装下）。 -/
def haltDecider (ok : Bool) : SpaceDecider where
  k := 2
  m := 2
  M :=
    { start := if ok then 0 else 1
      accept := 0
      reject := 1
      blank := 0
      inp := fun b => if b then 1 else 0
      δ := fun _ _ => (0, 0, Dir.stay) }
  d := 1

/-- 初始配置的空间：`|x|` 或 `1`，总 ≤ `|x| + 1`。 -/
theorem haltDecider_init_space_aux (ok : Bool) (x : List Bool) :
    ((haltDecider ok).M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [haltDecider, TM.init, Cfg.space]
  | cons b bs =>
      simp [haltDecider, TM.init, Cfg.space, List.length_map]
      omega

/-- 初始配置的空间 ≤ `|x|^d + d`（`d = 1`）。 -/
theorem haltDecider_init_space (ok : Bool) (x : List Bool) :
    ((haltDecider ok).M.init x).space
      ≤ x.length ^ (haltDecider ok).d + (haltDecider ok).d := by
  have h := haltDecider_init_space_aux ok x
  have hd : (haltDecider ok).d = 1 := rfl
  rw [hd, pow_one]
  omega

/-- `init` 的状态就是 `start`（定义展开）。 -/
theorem haltDecider_init_state (ok : Bool) (x : List Bool) :
    ((haltDecider ok).M.init x).state = (haltDecider ok).M.start := by
  cases x <;> rfl

/-- 初始配置已停机（`start` 直接就是接受态或拒绝态）。 -/
theorem haltDecider_halted (ok : Bool) (x : List Bool) :
    (haltDecider ok).M.halted ((haltDecider ok).M.init x) := by
  cases ok with
  | true => exact Or.inl (by rw [haltDecider_init_state]; simp [haltDecider])
  | false => exact Or.inr (by rw [haltDecider_init_state]; simp [haltDecider])

/-- 立即停机的机器跑任意步数都停在初始配置。 -/
theorem haltDecider_runInSpace (ok : Bool) (x : List Bool) (t : ℕ) :
    (haltDecider ok).M.runInSpace
        (x.length ^ (haltDecider ok).d + (haltDecider ok).d) t
        ((haltDecider ok).M.init x) = some ((haltDecider ok).M.init x) := by
  induction t with
  | zero => simp [TM.runInSpace, haltDecider_init_space]
  | succ t ih => simp [TM.runInSpace, haltDecider_init_space, haltDecider_halted]

/-- `haltDecider ok` 在任意输入上就是常数 `ok`。 -/
theorem haltDecider_acceptsInSpace (ok : Bool) (x : List Bool) :
    acceptsInSpace (haltDecider ok).M x
        (x.length ^ (haltDecider ok).d + (haltDecider ok).d) = true ↔ ok = true := by
  simp only [acceptsInSpace, TM.acceptsInSpaceBound, haltDecider_runInSpace]
  cases ok with
  | true =>
      have h : ((haltDecider true).M.init x).state = (haltDecider true).M.accept := by
        rw [haltDecider_init_state]; simp [haltDecider]
      rw [h]; simp
  | false =>
      have h : ¬ ((haltDecider false).M.init x).state = (haltDecider false).M.accept := by
        rw [haltDecider_init_state]; simp [haltDecider]
      simp [h]

/-- **常数切片无条件可判**：`q = C c` 时 `SliceGapFor` 的逐点形状成立（`s.d = 1`）。 -/
theorem sliceGapAt_const (j c : ℕ) :
    ∃ s : SpaceDecider, ∀ x : List Bool,
      acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang codeOracle2 j (Polynomial.C c) := by
  classical
  have hmem : ∀ x : List Bool,
      (x ∈ oracleSliceLang codeOracle2 j (Polynomial.C c)) ↔
        ∃ y : List Bool, y.length = c ∧ y ∈ oracleRelativeLang codeOracle2 j := by
    intro x
    simpa using mem_slice_iff_cert codeOracle2 j (Polynomial.C c) x
  by_cases h : ∃ y : List Bool, y.length = c ∧ y ∈ oracleRelativeLang codeOracle2 j
  · refine ⟨haltDecider true, fun x => ?_⟩
    rw [haltDecider_acceptsInSpace]
    exact ⟨fun _ => (hmem x).2 h, fun _ => rfl⟩
  · refine ⟨haltDecider false, fun x => ?_⟩
    rw [haltDecider_acceptsInSpace]
    exact ⟨fun hff => absurd hff (by simp), fun hx => absurd ((hmem x).1 hx) h⟩

/-- **`q = 0` 档的无条件实例**。 -/
theorem sliceGapAt_zero (j : ℕ) :
    ∃ s : SpaceDecider, ∀ x : List Bool,
      acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔
        x ∈ oracleSliceLang codeOracle2 j (0 : ℕ[X]) := by
  simpa using sliceGapAt_const j 0

/-! ## §6 剩余义务（卡点说明，不是空注释）

§4 的规格 `InlineCertSearch j q` **不能被本文件凭空填出** —— 它的 `M` 必须是一台
真正的 `TM`，做下面四件事（每一件仓库里都有零件，但没有拼装起来）：

1. 算 `m = q.eval |x|`（`m` 是证书长度）—— 缺「把一元块 materialize 成系数份」的
   备料机（`NOTES_L286` 阶段 A；`EvalPolyTM.lean:27` 自评缺件）。
2. 枚举 `{0,1}^m` 并复用空间 —— 零件齐（`EnumChainTM.chainTM_space_le`、
   `CertEnum.bitCounter_space ≤ m+2`）。
3. 在 `codeOracle2` 下跑 `(enumDecider j).M` 至 `p.eval m` 步；每次 `ask` 就地解码
   `codeQuery` 并内联模拟。**空间账本文件已算完**：§1 的三字段 + `S < |w|`
   ⇒ §2 的 `8(|w|+1)²` ⇒ §3 的 `n^D + D`。**这一步不再是障碍**。
4. 把 3 的模拟器实现成**有限状态** `TM` —— 这是唯一的真缺口，与
   `SpaceInterp.§8 的 hSim` / `DeciderExists.UniversalSpaceSim` 是同一台机器，
   仓库自评 1500–3000 行。

也就是说：**本文件的 §3 证明了「空间不会挡住 `SliceGapFor codeOracle2`」**，
挡住它的是「通用有限状态模拟机」这件工程，而不是指数记账。—— 这正是与
`upspaceOracle` 的本质区别：那边 `NOTES_L286` 的 `exists_tag_budget_exceeds`
证明了**连账都记不平**（任何 `D` 都被无界的 `d_i` 撑爆）。
-/

end PvsNP

#print axioms PvsNP.codeQuery_fields_le
#print axioms PvsNP.codeQuery_answer_cells_le
#print axioms PvsNP.certPeak_le_pow
#print axioms PvsNP.spaceBound_of_peak
#print axioms PvsNP.sliceGapAt_const
#print axioms PvsNP.sliceGapAt_zero
#print axioms PvsNP.sliceGapFor_codeOracle2_of_inlineCertSearch
