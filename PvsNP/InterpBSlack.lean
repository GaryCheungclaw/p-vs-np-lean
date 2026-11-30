import PvsNP.PSPACEWithB

/-!
# L170 · 把 `InlineSimSpecB` 的接口形状锁死（常数松量 + `s.d` 约束）

详见 `NOTES_L170_SLACK.md`。本文件**不改任何已存在的 `.lean`**，只交付：

1. **§1** `exists_pow_add_bound_slack`：`ℕ[X]` 的 `n^D + D` 上界**可以加任意常数 `C`**
   （对 `q + C` 重跑 `Growth.exists_pow_add_bound`）。
2. **§2** `peak_space_poly_slack`：`(n^d + d) + askCells + C ≤ n^e + e`。
   这是段 2 真正要用的形状——布局天然是「外层用量 + askCells + 块间 O(1)」，
   原先无松量的 `peak_space_poly` 盖不住那块常数。
   **且它蕴含原版**（`peak_space_poly_of_slack`），所以是严格加强，不动上游。
3. **§3** `InlineSimSpecB` 的 `s.d = e` 能不能放宽：证了
   * `InlineSimSpecB ⇒ InlineSimSpecB_le`（`s.d ≤ e`，`le_of_eq`）
   * `InlineSimSpecB_le ⇒ InlineSimSpecB_weak`（连 `s.d` 都不约束）
   * **反方向需要一个「空间垫高」引理 `pad`（把 `s.d ≤ e` 的机器抬成 `s.d = e`），
     仓库没有 ⇒ 只给出条件版 `inlineSimSpecB_le_imp_eq_of_pad`，不假装证得。**
4. **§4** 关键事实：**下游根本不吃 `s.d = e`**——`SpaceInterpB` 的定义里就没有这个约束，
   `spaceInterpB_of_memPSPACE` 拿到 `_hsd` 直接丢掉。所以段 2 只证**弱形**就够
   （`spaceInterpB_of_memPSPACE_weak` 是完整的、零 sorry 的复核）。
-/

namespace PvsNP

open Polynomial

/-! ## §1 `ℕ[X]` 上界 + 任意常数 -/

/-- **松量版多项式界**：`q.eval n + C ≤ n ^ D + D`（`D` 依赖 `q` 和 `C`）。
做法：对 `q + C` 跑 `Growth.exists_pow_add_bound`。 -/
theorem exists_pow_add_bound_slack (q : ℕ[X]) (C : ℕ) :
    ∃ D : ℕ, ∀ n : ℕ, q.eval n + C ≤ n ^ D + D := by
  obtain ⟨D, hD⟩ := Growth.exists_pow_add_bound (q + Polynomial.C C)
  refine ⟨D, fun n => ?_⟩
  have h : (q + Polynomial.C C).eval n = q.eval n + C := by
    simp only [Polynomial.eval_add, Polynomial.eval_C]
  rw [← h]
  exact hD n

/-! ## §2 峰值空间：带常数松量 -/

/-- **峰值空间的多项式界（带常数松量）**：存在 `e`，使

  `(n^d + d) + askCells sA (n^d + d) + C ≤ n^e + e`

对所有 `n` 成立。`e` 依赖 `sA`、`d`、`C`。
证明与 `peak_space_poly` 同形，只是把内层账换成 `q + C`。 -/
theorem peak_space_poly_slack (sA : SpaceDecider) (d c : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + c ≤ n ^ e + e := by
  classical
  set q : ℕ[X] :=
    C 8 * (C (sA.k + sA.m) + (X ^ d + C d) ^ sA.d + C sA.d + C 1) ^ 2 + (X ^ d + C d)
    with hq
  obtain ⟨D, hD⟩ := exists_pow_add_bound_slack q c
  have hqeval : ∀ n : ℕ, q.eval n
      = 8 * ((sA.k + sA.m + ((n ^ d + d) ^ sA.d + sA.d)) + 1) ^ 2 + (n ^ d + d) := by
    intro n
    rw [hq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  set Z : ℕ := (0 ^ d + d) + askCells sA (0 ^ d + d) with hZ
  refine ⟨(2 * D + 1) + Z + c + 1, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · -- `n = 0`：两侧都是常数，`e` 直接把 `askCells 0` 和 `c` 都塞进去了
    subst h0
    have hz : (0 : ℕ) ^ ((2 * D + 1) + Z + c + 1) = 0 := Nat.zero_pow (Nat.succ_pos _)
    rw [hz, Nat.zero_add, ← hZ]
    omega
  · -- `n ≥ 1`：`askCells + c ≤ q.eval n + c ≤ n^D + D`，两块预算用 `Growth.add_budget` 合并
    have hqev := hqeval n
    have ha : askCells sA (n ^ d + d)
        ≤ 8 * ((sA.k + sA.m + ((n ^ d + d) ^ sA.d + sA.d)) + 1) ^ 2 :=
      askCells_poly sA (n ^ d + d)
    have hDn : q.eval n + c ≤ n ^ D + D := hD n
    rw [hqev] at hDn
    have h1 : (n ^ d + d) + askCells sA (n ^ d + d) + c ≤ (n ^ D + D) + (n ^ D + D) := by
      nlinarith
    have h2 : (n ^ D + D) + (n ^ D + D) ≤ n ^ (2 * D + 1) + (2 * D + 1) := by
      have hab := Growth.add_budget (n := n) (D := D) (E := D) (by omega)
      have hDD : D + D + 1 = 2 * D + 1 := by omega
      rw [hDD] at hab
      omega
    have hexp : 2 * D + 1 ≤ (2 * D + 1) + Z + c + 1 :=
      le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have h3 : n ^ (2 * D + 1) ≤ n ^ ((2 * D + 1) + Z + c + 1) :=
      Nat.pow_le_pow_right hpos hexp
    exact le_trans (le_trans h1 h2) (Nat.add_le_add h3 hexp)

/-- **一致性检查**：松量版 `C = 0` 直接给出原版 `peak_space_poly`。
⇒ 松量版是**严格加强**（可替换原版使用），上游 `SpaceInterp.lean` 不必改。 -/
theorem peak_space_poly_of_slack (sA : SpaceDecider) (d : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e := by
  obtain ⟨e, he⟩ := peak_space_poly_slack sA d 0
  exact ⟨e, fun n => by simpa using he n⟩

/-! ## §3 `s.d = e` 的三种形状与它们之间的蕴含

`InlineSimSpecB` 要求 `s.d = e`。下面给出两个放宽版本，并证明蕴含链
`eq ⇒ le ⇒ weak`。反方向 `le ⇒ eq` 需要「空间垫高」引理 `pad`（把空间预算抬到
恰好 `n^e + e`），**本仓库没有**，所以只证条件版，不假装证得。 -/

/-- 放宽一：`s.d ≤ e`。 -/
def InlineSimSpecB_le : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
    (∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e) →
    ∃ s : SpaceDecider, s.d ≤ e ∧ ∀ x : List Bool,
      OAcceptsInSpaceB M (oracleAsDecider sA) x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- 放宽二（最弱）：`s.d` 完全不约束。**注意 `SpaceInterpB` 本身就是这个形状。** -/
def InlineSimSpecB_weak : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
    (∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e) →
    ∃ s : SpaceDecider, ∀ x : List Bool,
      OAcceptsInSpaceB M (oracleAsDecider sA) x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true

/-- `s.d = e` ⇒ `s.d ≤ e`。 -/
theorem InlineSimSpecB_imp_le (h : InlineSimSpecB) : InlineSimSpecB_le := by
  intro k m M sA d e hpeak
  obtain ⟨s, hsd, hs⟩ := h k m M sA d e hpeak
  exact ⟨s, le_of_eq hsd, hs⟩

/-- `s.d ≤ e` ⇒ 不约束 `s.d`。 -/
theorem InlineSimSpecB_le_imp_weak (h : InlineSimSpecB_le) : InlineSimSpecB_weak := by
  intro k m M sA d e hpeak
  obtain ⟨s, _hsd, hs⟩ := h k m M sA d e hpeak
  exact ⟨s, hs⟩

/-- `s.d = e` ⇒ 不约束 `s.d`（合成，便于段 2 直接用）。 -/
theorem InlineSimSpecB_imp_weak (h : InlineSimSpecB) : InlineSimSpecB_weak :=
  InlineSimSpecB_le_imp_weak (InlineSimSpecB_imp_le h)

/-- **`le ⇒ eq` 的精确刻画（条件版）**：只差一台「空间垫高」机。
`pad s e hsd` 要给出 `s'`，其 `s'.d = e`，且**双判定等价**（行为不变）。
这类构造（`s'` 在空间 `n^{s.d}+s.d` 里跑的同一台机，声明参数抬到 `e`）
本仓库没有；段 2 若需要 `eq` 形，缺口就是这一条。
**但见 §4：下游根本不需要 `eq`。** -/
theorem inlineSimSpecB_le_imp_eq_of_pad
    (pad : ∀ (s : SpaceDecider) (e : ℕ), s.d ≤ e →
      ∃ s' : SpaceDecider, s'.d = e ∧ ∀ x : List Bool,
        acceptsInSpace s'.M x (x.length ^ s'.d + s'.d)
          = acceptsInSpace s.M x (x.length ^ s.d + s.d))
    (h : InlineSimSpecB_le) : InlineSimSpecB := by
  intro k m M sA d e hpeak
  obtain ⟨s, hsd, hs⟩ := h k m M sA d e hpeak
  obtain ⟨s', hsd', hagree⟩ := pad s e hsd
  refine ⟨s', hsd', fun x => ?_⟩
  rw [hs x, hagree x]

/-! ## §4 下游只吃弱形：`s.d = e` 在证明里被丢掉 -/

/-- **复核**：`A ∈ PSPACE` + **弱形**机器义务 ⇒ `SpaceInterpB A`。
证明与 `spaceInterpB_of_memPSPACE` 逐字相同，只是 `hSim` 用弱形
（`spaceInterpB_of_memPSPACE` 里 `obtain ⟨s, _hsd, hs⟩` 已经把 `s.d = e` 扔了）。
⇒ 段 2 只需造「空间 `≤ n^e + e` 的模拟机」，**不必把声明参数凑成恰好 `e`**。 -/
theorem spaceInterpB_of_memPSPACE_weak {A : List Bool → Bool}
    (hA : oracleLang A ∈ PSPACE) (hSim : InlineSimSpecB_weak) : SpaceInterpB A := by
  obtain ⟨sA, hAs⟩ := oracle_eq_asDecider hA
  subst hAs
  intro k m M d
  obtain ⟨e, he⟩ := peak_space_poly sA d
  obtain ⟨s, hs⟩ := hSim k m M sA d e he
  exact ⟨s, fun x => hs x⟩

/-- 同一条路线，但峰值界改吃**松量版** `C = 0`（等价，仅作接口对照）。 -/
theorem spaceInterpB_of_memPSPACE_weak' {A : List Bool → Bool}
    (hA : oracleLang A ∈ PSPACE) (hSim : InlineSimSpecB_weak) : SpaceInterpB A := by
  obtain ⟨sA, hAs⟩ := oracle_eq_asDecider hA
  subst hAs
  intro k m M d
  obtain ⟨e, he⟩ := peak_space_poly_of_slack sA d
  obtain ⟨s, hs⟩ := hSim k m M sA d e he
  exact ⟨s, fun x => hs x⟩

end PvsNP

#print axioms PvsNP.exists_pow_add_bound_slack
#print axioms PvsNP.peak_space_poly_slack
#print axioms PvsNP.peak_space_poly_of_slack
#print axioms PvsNP.InlineSimSpecB_imp_le
#print axioms PvsNP.InlineSimSpecB_le_imp_weak
#print axioms PvsNP.InlineSimSpecB_imp_weak
#print axioms PvsNP.inlineSimSpecB_le_imp_eq_of_pad
#print axioms PvsNP.spaceInterpB_of_memPSPACE_weak
#print axioms PvsNP.spaceInterpB_of_memPSPACE_weak'
