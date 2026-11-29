/-
# L7 · 证书搜索（`CertSearch`）：可达性的正面装配 + 障碍的算术钉子

## 一句话结论

**框架里没有非确定性机**（全仓库只有 `TM` / `OTM`，`orun` 是确定性函数），
所以「非确定猜证书 → Savitch 转确定」这条路**在这套形式化里没有对象可谈**。
本文件因此交付两件**能证的事**，并把第三件事**写死成障碍**：

1. **候选计数**：长度 `m` 的证书恰有 `2^m` 个（`Fin m → Bool` 单射入候选集）。
2. **预算 vs 候选数（算术钉子）**：`configCount k m (n^d+d) < 2^(q.eval n)`
   当 `deg q ≥ d+2` 且证书长度下界 `n^e ≤ q.eval n` —— 即**任何**固定空间档 `d`
   的配置预算都**小于**候选数。这条只否掉「一格一步扫过去」的枚举策略，
   **不**是任何算法的下界（聪明算法不被排除，见 NOTES）。
3. **装配（无条件）**：`CertSearchable A j q`（存在一台确定性 OTM：空间
   `|x|^d+d`、时间 `configCount`、接受 ⟺ 证书存在）⇒ `SliceGapStrictForO A`。
   这条**不需要** Savitch，也不需要非确定性 —— 只需 L5 的语义桥。
4. **等价性（白吃的午餐不存在）**：`CertSearchable A j q` ⟺ 「`(j,q)` 上有一台
   切片空间判定器」。也就是说：**造 `certSearchTM` 与 L2b 的 G1 是同一件事**，
   不是更容易的中间站。
5. **障碍（写死）**：多项式时间版 `CertSearchablePT` ⇒ 每个切片 `∈ P^A`
   （`oracleP_of_witness`），于是经 `SliceOAssemble.bgs_collapse_of_sliceP`
   直接给出 `∃ A, P^A = NP^A`。所以 PT 版证书搜索**和整个 BGS 坍缩一样硬**，
   它不可能作为「顺手的技术引理」被证掉。

## 校正交接卡的一条前提（重要）

交接卡说「`2^{|x|^k}` 个候选，确定性多项式空间扫不完 ⇒ 缺 Savitch」。
**空间侧不需要 Savitch**：带 `m` 位计数器的穷举只需空间 `O(m + S)`
（候选逐个重算、不存表），故 `SliceGapStrictForO`（只卡空间 `|x|^d+d`、
时间给到 `configCount` 指数档）在数学上**可达**（取 `d ≥ deg q` 即可）。
真正的缺口是两件事：
* **工程**：在 Lean 里把「枚举 `2^m` 个位串 + 每次跑 `enumDecider j`」拼成 OTM
  （仓库里同类构造动辄数千行，非本卡预算）；
* **PT 版真的不行**：`|x|^e+e` 步装不下 `2^{|x|^k}` 次判定（第 2 条的算术钉子），
  除非切片退化 —— 这就是 L2b 的 G3。

零 sorry / 零 admit；公理只用 `propext / Quot.sound / Classical.choice`。
-/
import PvsNP.AnsMachine
import PvsNP.SliceSemBridge

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## 1. 候选证书：集合形状与计数 -/

/-- 切片成员 ⟺ 存在长度 `q.eval |x|` 的证书落在 `oracleRelativeLang A j`。
（L5 `SliceSemBridge.mem_oracleSliceLang_iff_exists_relative` 的本地别名。） -/
theorem mem_slice_iff_cert (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) (x : List Bool) :
    x ∈ oracleSliceLang A j q ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ oracleRelativeLang A j :=
  mem_oracleSliceLang_iff_exists_relative A j q x

/-- **候选集的基数下界（单射形）**：`Fin m → Bool` 单射进「长度 `m` 的位串」。
故候选集合至少有 `2^m` 个元素 —— 这是「枚举」这个词的全部内容基础。
（不引入 `Fintype` 实例，只要这条单射，够用且不惹实例冲突。） -/
theorem certInj (m : ℕ) :
    Function.Injective
      (fun f : Fin m → Bool => (⟨List.ofFn f, List.length_ofFn⟩ : {y : List Bool // y.length = m})) := by
  intro f g h
  have hv : List.ofFn f = List.ofFn g := congrArg Subtype.val h
  exact List.ofFn_inj.mp hv

/-! ## 2. 算术钉子：`configCount` 预算 vs 候选数 `2^(q.eval n)` -/

/-- `a^b ≤ 2^(a*b)`。 -/
theorem pow_le_two_pow_mul (a b : ℕ) : a ^ b ≤ 2 ^ (a * b) := by
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left (le_of_lt (Nat.lt_two_pow_self)) b
    _ = 2 ^ (a * b) := by rw [Nat.pow_mul]

/-- `configCount k m S = k*(S+1)*(m+1)^S + 1` 的粗略上界：`2^(k*(S+1) + (m+1)*S + 1)`。 -/
theorem certConfigCount_le_two_pow (k m S : ℕ) :
    configCount k m S ≤ 2 ^ (k * (S + 1) + (m + 1) * S + 1) := by
  unfold configCount
  have h1 : k * (S + 1) ≤ 2 ^ (k * (S + 1)) := le_of_lt Nat.lt_two_pow_self
  have h2 : (m + 1) ^ S ≤ 2 ^ ((m + 1) * S) := pow_le_two_pow_mul (m + 1) S
  have h3 : k * (S + 1) * (m + 1) ^ S ≤ 2 ^ (k * (S + 1) + (m + 1) * S) := by
    calc k * (S + 1) * (m + 1) ^ S ≤ 2 ^ (k * (S + 1)) * 2 ^ ((m + 1) * S) :=
          Nat.mul_le_mul h1 h2
      _ = 2 ^ (k * (S + 1) + (m + 1) * S) := (Nat.pow_add _ _ _).symm
  have hpos : 1 ≤ 2 ^ (k * (S + 1) + (m + 1) * S) := Nat.one_le_two_pow
  calc k * (S + 1) * (m + 1) ^ S + 1
      ≤ 2 ^ (k * (S + 1) + (m + 1) * S) + 2 ^ (k * (S + 1) + (m + 1) * S) := by omega
    _ = 2 ^ (k * (S + 1) + (m + 1) * S) * 2 := by ring
    _ = 2 ^ (k * (S + 1) + (m + 1) * S + 1) := by rw [Nat.pow_succ]

/-- `d ≤ n^d`（`n ≥ 2`）。 -/
theorem le_pow_self_exp (n : ℕ) (hn : 2 ≤ n) : ∀ d : ℕ, d ≤ n ^ d
  | 0 => Nat.zero_le _
  | d + 1 => by
    have ih : d ≤ n ^ d := le_pow_self_exp n hn d
    have hpos : 0 < n ^ d := Nat.pos_of_ne_zero (pow_ne_zero d (by omega))
    calc d + 1 ≤ n ^ d + 1 := by omega
      _ ≤ n ^ d + n ^ d := by omega
      _ = 2 * n ^ d := by ring
      _ ≤ n * n ^ d := by
          have : 2 * n ^ d ≤ n * n ^ d := Nat.mul_le_mul_right _ hn
          exact this
      _ = n ^ (d + 1) := by rw [Nat.pow_succ']

/-- **算术钉子（第 2 条）**：若 `deg q` 至少 `d+2`（即 `n^e ≤ q.eval n`，`e ≥ d+2`），
则**任何**空间档 `d` 的配置预算 `configCount k m (n^d+d)` 最终都**小于**候选数 `2^(q.eval n)`。

读法：固定 `k m d`（任何机器、任何空间档），证书长度一旦到 `n^e`（`e ≥ d+2`），
「一格一步枚举候选」的预算表就装不下所有候选 —— 缺的不是 Savitch，是**时间/配置数**。
（它**不是**算法下界：只排除「每步前进一个候选」这一族策略。） -/
theorem configCount_lt_certCount (q : ℕ[X]) (k m d e : ℕ) (hde : d + 2 ≤ e)
    (hlen : ∀ n : ℕ, n ^ e ≤ q.eval n) :
    ∃ N : ℕ, ∀ n ≥ N, configCount k m (n ^ d + d) < 2 ^ (q.eval n) := by
  refine ⟨3 * k + 2 * m + 2 + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnd1 : 1 ≤ n ^ d := Nat.one_le_pow d n (by omega)
  have hd : d ≤ n ^ d := le_pow_self_exp n hn2 d
  -- `S = n^d + d ≤ 2 * n^d`，从而 `S + 1 ≤ 3 * n^d`
  have hS1 : n ^ d + d + 1 ≤ 3 * n ^ d := by omega
  have hS2 : n ^ d + d ≤ 2 * n ^ d := by omega
  -- 预算的指数 `A = k*(S+1) + (m+1)*S` 被 `(3k+2m+2) * n^d` 压住
  have hA : k * (n ^ d + d + 1) + (m + 1) * (n ^ d + d) ≤ (3 * k + 2 * m + 2) * n ^ d := by
    nlinarith [hS1, hS2]
  -- 再加 1 仍严格小于 `n^e`
  have hsmall : k * (n ^ d + d + 1) + (m + 1) * (n ^ d + d) + 1 < n ^ e := by
    have hndpos : 0 < n ^ d := by positivity
    have hC : (3 * k + 2 * m + 2) * n ^ d + 1 ≤ (3 * k + 2 * m + 2 + 1) * n ^ d := by
      nlinarith
    have hnC : 3 * k + 2 * m + 2 + 1 < n := by omega
    have hup : (3 * k + 2 * m + 2 + 1) * n ^ d < n * n ^ d :=
      Nat.mul_lt_mul_of_pos_right hnC hndpos
    have hpow : n * n ^ d = n ^ (d + 1) := by rw [Nat.pow_succ', Nat.mul_comm]
    have hmono : n ^ (d + 1) ≤ n ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    calc k * (n ^ d + d + 1) + (m + 1) * (n ^ d + d) + 1
        ≤ (3 * k + 2 * m + 2) * n ^ d + 1 := Nat.add_le_add_right hA 1
      _ ≤ (3 * k + 2 * m + 2 + 1) * n ^ d := hC
      _ < n * n ^ d := hup
      _ = n ^ (d + 1) := hpow
      _ ≤ n ^ e := hmono
  calc configCount k m (n ^ d + d) ≤ 2 ^ (k * (n ^ d + d + 1) + (m + 1) * (n ^ d + d) + 1) :=
        certConfigCount_le_two_pow k m (n ^ d + d)
    _ < 2 ^ (n ^ e) := Nat.pow_lt_pow_right (by norm_num) hsmall
    _ ≤ 2 ^ (q.eval n) := Nat.pow_le_pow_right (by norm_num) (hlen n)

/-! ## 3. `CertSearchable`（确定性、`configCount` 时间、多项式空间）与无条件装配 -/

/-- **`CertSearchable A j q`**：存在一台**确定性** OTM，空间 `|x|^d+d`、时间到
`configCount k m (|x|^d+d)` 已停机，接受 ⟺ 「存在长度 `q.eval |x|` 的证书」。

这就是第 1 条要造的那台 `certSearchTM` 的**规格**（不造机，只写死口径：
若有一天造出来，它必须满足这一条才能接进链子）。 -/
def CertSearchable (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : Prop :=
  ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∀ x : List Bool,
    (∀ t ≤ configCount k m (x.length ^ d + d),
        (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
    M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg ∧
    ((M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg.state = M.accept ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ oracleRelativeLang A j)

/-- **第 3 条（无条件）**：每个 `(j,q)` 的证书搜索机 ⇒ `SliceGapStrictForO A`。

唯一用到的「语义」是 L5 的桥（`mem_slice_iff_cert`）：把「证书存在」换成
「`x` 属于切片」。**没有** Savitch、没有非确定性、没有新机器。 -/
theorem sliceGapStrictForO_of_certSearch (A : List Bool → Bool)
    (h : ∀ (j : ℕ) (q : ℕ[X]), CertSearchable A j q) : SliceGapStrictForO A := by
  intro j q
  obtain ⟨k, m, M, d, hx⟩ := h j q
  refine ⟨k, m, M, d, fun x => ?_⟩
  obtain ⟨hsp, hhalt, hacc⟩ := hx x
  simp only [OAcceptsInSpace]
  constructor
  · rintro ⟨hst, -⟩
    exact (mem_slice_iff_cert A j q x).mpr (hacc.mp hst)
  · intro hmem
    exact ⟨hacc.mpr ((mem_slice_iff_cert A j q x).mp hmem), hsp⟩

/-- **`codeOracle2` 上的实例**：`CertSearchable` 全档成立 ⇒ `SliceGapStrictForO codeOracle2`，
也就是 `CodeOracleObligations` 的第二条（`SliceGapFor codeOracle2` 的空间版）。 -/
theorem codeOracle2_sliceGap_of_certSearch
    (h : ∀ (j : ℕ) (q : ℕ[X]), CertSearchable codeOracle2 j q) :
    SliceGapStrictForO codeOracle2 :=
  sliceGapStrictForO_of_certSearch codeOracle2 h

/-- **换装（第 4 条的前半）**：`CertSearchable` 与「带空间界的切片判定器」同义。

只换语义（L5 桥：证书存在 ⟺ 属于切片），机器与预算一字不动。
结论：**造 `certSearchTM` 不比 L2b 的 G1 容易**——它是同一件事的换装，
且比裸判定器**多要**一条「每步空间 ≤ `|x|^d+d`」（`SliceGapStrictForO` 也正好要这条）。 -/
theorem certSearchable_iff_spacedDecider (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) :
    CertSearchable A j q ↔
      ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∀ x : List Bool,
        (∀ t ≤ configCount k m (x.length ^ d + d),
            (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
        M.toTM.halted (M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg ∧
        ((M.orun A (configCount k m (x.length ^ d + d)) (M.oinit x)).cfg.state = M.accept ↔
          x ∈ oracleSliceLang A j q) := by
  constructor
  · rintro ⟨k, m, M, d, hx⟩
    exact ⟨k, m, M, d, fun x =>
      ⟨(hx x).1, (hx x).2.1, ((hx x).2.2).trans (mem_slice_iff_cert A j q x).symm⟩⟩
  · rintro ⟨k, m, M, d, hx⟩
    exact ⟨k, m, M, d, fun x =>
      ⟨(hx x).1, (hx x).2.1, ((hx x).2.2).trans (mem_slice_iff_cert A j q x)⟩⟩

/-- **单实例接口（第 1 条的最小交付形状）**：只要有人为某个 `(j,q)` 交出一台满足
`CertSearchable` 规格的确定性机，这里立刻把它换成「空间判定器」形状，
可直接喂 `SliceGapStrictForO` 的逐点定义（不需要「全档」假设）。 -/
theorem sliceOAt_of_certSearchable (A : List Bool → Bool) (j : ℕ) (q : ℕ[X])
    (h : CertSearchable A j q) :
    ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∀ x : List Bool,
      OAcceptsInSpace M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d)) ↔
        x ∈ oracleSliceLang A j q := by
  obtain ⟨k, m, M, d, hx⟩ := h
  refine ⟨k, m, M, d, fun x => ?_⟩
  obtain ⟨hsp, -, hacc⟩ := hx x
  simp only [OAcceptsInSpace]
  exact ⟨fun p => (mem_slice_iff_cert A j q x).mpr (hacc.mp p.1),
    fun hmem => ⟨hacc.mpr ((mem_slice_iff_cert A j q x).mp hmem), hsp⟩⟩

/-! ## 4. 多项式时间版 `CertSearchablePT`：障碍就在这里 -/

/-- **`CertSearchablePT`**：同 `CertSearchable`，但时间预算换成**多项式** `|x|^e+e`。
这就是 `SliceGapStrictForOP` 要的那一台；G3 说它对非退化 `q` 不可满足。 -/
def CertSearchablePT (A : List Bool → Bool) (j : ℕ) (q : ℕ[X]) : Prop :=
  ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d e : ℕ), ∀ x : List Bool,
    (∀ t ≤ x.length ^ e + e, (M.orun A t (M.oinit x)).cfg.space ≤ x.length ^ d + d) ∧
    M.toTM.halted (M.orun A (x.length ^ e + e) (M.oinit x)).cfg ∧
    ((M.orun A (x.length ^ e + e) (M.oinit x)).cfg.state = M.accept ↔
      ∃ y : List Bool, y.length = q.eval x.length ∧ y ∈ oracleRelativeLang A j)

/-- **PT 装配**：`CertSearchablePT` 全档 ⇒ `SliceGapStrictForOP A`（与 AnsMachine 同口径）。 -/
theorem sliceGapStrictForOP_of_certSearchPT (A : List Bool → Bool)
    (h : ∀ (j : ℕ) (q : ℕ[X]), CertSearchablePT A j q) : SliceGapStrictForOP A := by
  intro j q
  obtain ⟨k, m, M, d, e, hx⟩ := h j q
  refine ⟨k, m, M, d, e, fun x => ?_⟩
  obtain ⟨hsp, hhalt, hacc⟩ := hx x
  exact ⟨hsp, hhalt, hacc.trans (mem_slice_iff_cert A j q x).symm⟩

/-- **障碍（写死）**：PT 版证书搜索 ⇒ 每个切片 `∈ P^A`。

于是（按 `SliceOAssemble.bgs_collapse_of_sliceP`，本文件不 import 以免
`SliceGapStrictForOP` 重名冲突）「每片 ∈ `P^A`」⇒ `∃ A', P^A' = NP^A'`。
所以本定理把「PT 证书搜索」与**整个 BGS 坍缩**接在同一条线上：
它比 L2b 的 G1 更硬，不是可以顺手证掉的技术引理。 -/
theorem oracleP_of_certSearchPT (A : List Bool → Bool)
    (h : ∀ (j : ℕ) (q : ℕ[X]), CertSearchablePT A j q) :
    ∀ (j : ℕ) (q : ℕ[X]), oracleSliceLang A j q ∈ OracleP A := by
  intro j q
  obtain ⟨k, m, M, d, e, hx⟩ := h j q
  refine oracleP_of_witness A M (oracleSliceLang A j q) d e
    (fun x => (hx x).1) (fun x => (hx x).2.1) (fun x => ?_)
  exact ((hx x).2.2).trans (mem_slice_iff_cert A j q x).symm

end PvsNP

#print axioms PvsNP.certInj
#print axioms PvsNP.certConfigCount_le_two_pow
#print axioms PvsNP.configCount_lt_certCount
#print axioms PvsNP.sliceOAt_of_certSearchable
#print axioms PvsNP.sliceGapStrictForO_of_certSearch
#print axioms PvsNP.codeOracle2_sliceGap_of_certSearch
#print axioms PvsNP.certSearchable_iff_spacedDecider
#print axioms PvsNP.sliceGapStrictForOP_of_certSearchPT
#print axioms PvsNP.oracleP_of_certSearchPT
