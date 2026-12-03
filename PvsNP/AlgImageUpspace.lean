/-
  PvsNP/AlgImageUpspace.lean  （CARD A2 · 块③）

  **结论：`upspaceOracle` 不在 `algOracleBit` 的像里（本文件机检，无条件）。**
  即 `alg_collapse_world_exists` 按现定义**不能**用 `bgs_collapse` 的见证
  `upspaceOracle` 来实例化——块②（落在像里）对它是假的。要接上，必须扩定义：
  扩「代数 oracle 的像」（允许无界 `nbits`/非常值缺省答，或允许 `upspaceOracle`
  这类 tag 型 oracle），而不是扩 `AlgCollapseWitness` 的打包。

  ## 先把「像够不够」算清楚

  * `algOracleBit p nbits m f` 的输入是一条位串 `w`；`decQuery p nbits m` 只在
    `|w| = (m+1)·nbits` 且每个元素解码 `< p` 时才成功，**其余一律答 `false`**
    （`algOracleBit_eq_false_of_length_ne`）。所以它的 **true 点全部落在
    「长度恰为 `N := (m+1)·nbits`」这一层**（`algOracle_true_imp_length`）。
  * 这一层的串一共 `2^N` 条，故该 oracle 的答案被至多 `2^N` 个 Bool 决定；
    固定 `(p,nbits,m)` 时 `f : (Fin m → Bool) → Bool` 只有 `2^(2^m)` 种，
    因此**像的基数 ≤ 2^(2^m)**（对每个参数三元组；三元组本身可数 ⇒ 总像可数）。
  * `upspaceOracle` 是 tag 型判定：`upspaceOracle (tagEncode i x) = true` 当且仅当
    第 `i` 台 space 机在 `x` 上接受（`upspaceOracle_tag_iff`），**tag 长度
    `i + 2 + |x|` 无上界**（`upspace_true_unbounded`）。它要在**无穷多个长度**上
    取 `true`，而像里每个 oracle 的 true 点被**锁死在一个长度 N 上** —— 不够。

  ## 数字（`≠`）

  对任何参数 `(p,nbits,m,f)`：取全接受机（`d = 1`）的编号 `i` 与
  `z = replicate (N+1) false`，则
  `|tagEncode i z| = i + 2 + N + 1 ≥ N + 3 ≠ N = (m+1)·nbits`：
  在该点 `upspaceOracle = true` 而 `algOracleBit … = false`。
  即像里每个 oracle 至少在这类「超长 tag」上与 `upspaceOracle` 不同。

  零 `sorry` / `admit` / 新 `axiom`。
-/
import PvsNP.AlgCollapseInstance

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP

/-! ## §1 像的硬支撑：长度不等于 `(m+1)·nbits` 一律答 `false` -/

/-- 解码失败即 `false`：长度不对的输入，`algOracleBit` 一定答 `false`。 -/
theorem algOracleBit_eq_false_of_length_ne (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {w : List Bool}
    (h : w.length ≠ (m + 1) * nbits) :
    algOracleBit p nbits m f w = false := by
  unfold algOracleBit
  have hd : decQuery p nbits m w = none := by
    unfold decQuery
    simp [h]
  rw [hd]

/-- **像的支撑上界**：true 点只可能出现在长度恰为 `(m+1)·nbits` 的串上。
    换句话说，像里每个 oracle 的 true 集被锁死在**一个长度层**。 -/
theorem algOracle_true_imp_length (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {w : List Bool}
    (h : algOracleBit p nbits m f w = true) : w.length = (m + 1) * nbits := by
  by_contra hne
  rw [algOracleBit_eq_false_of_length_ne p nbits m f hne] at h
  exact Bool.noConfusion h

/-- 推论：长度层之外的每个点，`algOracleBit` 与任何「该点答 true」的 oracle 都不同。 -/
theorem algOracle_ne_of_length_ne (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) {A : List Bool → Bool} {w : List Bool}
    (hlen : w.length ≠ (m + 1) * nbits) (hA : A w = true) :
    algOracleBit p nbits m f w ≠ A w := by
  rw [algOracleBit_eq_false_of_length_ne p nbits m f hlen, hA]
  exact Bool.false_ne_true

/-! ## §2 `upspaceOracle` 的 true 点在长度上无界

取一台「一开始就接受」的 space 机、指数 `d = 1`：任何输入在预算 `|z|+1` 内
立刻停在接受态。 -/

/-- 全接受机的裸机数据（`start = accept`，一步就停在接受态）。 -/
def acceptAllTM : TM (Fin 1) (Fin 1) :=
  TM.ofData (0, 0, 0, 0, fun _ => 0, fun _ _ => (0, 0, Dir.stay))

/-- 全接受机：指数 `1`（预算 `|z| + 1` 恰好容纳输入）。 -/
def acceptAllD1 : SpaceDecider where
  k := 1
  m := 1
  M := acceptAllTM
  d := 1

/-- 初始格局的空间：`|z| + 1`（头占一格，其余是输入）。 -/
theorem acceptAllTM_init_space (z : List Bool) :
    Cfg.space (acceptAllTM.init z) ≤ z.length + 1 := by
  cases z with
  | nil => simp [Cfg.space, acceptAllTM, TM.init, TM.ofData]
  | cons b bs =>
    simp [Cfg.space, acceptAllTM, TM.init, TM.ofData]
    omega

/-- 初始格局的状态就是接受态（`start = accept = 0`）。 -/
theorem acceptAllTM_init_state (z : List Bool) :
    (acceptAllTM.init z).state = acceptAllTM.accept := by
  cases z <;> simp [acceptAllTM, TM.init, TM.ofData]

/-- 已在停机格局的机器：`runInSpace` 一步就返回原格局。 -/
theorem runInSpace_halted {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S t : ℕ)
    (c : Cfg Q Γ) (hspace : c.space ≤ S)
    (hh : c.state = M.accept ∨ c.state = M.reject) :
    M.runInSpace S (t + 1) c = some c := by
  simp [TM.runInSpace, hspace, TM.halted, hh]

/-- 全接受机在预算 `|z| + 1` 内接受任何输入。 -/
theorem acceptAllTM_accepts (z : List Bool) :
    acceptsInSpace acceptAllTM z (z.length + 1) = true := by
  have hcfg : configCount 1 1 (z.length + 1) ≠ 0 := by
    unfold configCount; omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcfg
  have hspace : (acceptAllTM.init z).space ≤ z.length + 1 :=
    acceptAllTM_init_space z
  have hst : (acceptAllTM.init z).state = acceptAllTM.accept :=
    acceptAllTM_init_state z
  rw [acceptsInSpace, TM.acceptsInSpaceBound]
  rw [hn]
  rw [runInSpace_halted acceptAllTM (z.length + 1) n (acceptAllTM.init z)
    hspace (Or.inl hst)]
  simp [hst]

/-- 换成 `acceptAllD1` 的说法：`|z|^1 + 1` 预算内接受一切。 -/
theorem acceptAllD1_accepts (z : List Bool) :
    acceptsInSpace acceptAllD1.M z
      (z.length ^ acceptAllD1.d + acceptAllD1.d) = true := by
  have hd : acceptAllD1.d = 1 := rfl
  have hM : acceptAllD1.M = acceptAllTM := rfl
  rw [hd, pow_one, hM]
  exact acceptAllTM_accepts z

/-- **`upspaceOracle` 在任意长 tag 上答 `true`**：给定任何 `N`，有更长的串被接受。 -/
theorem upspace_true_unbounded (N : ℕ) :
    ∃ w : List Bool, N < w.length ∧ upspaceOracle w = true := by
  classical
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective acceptAllD1
  refine ⟨tagEncode i (List.replicate (N + 1) false), ?_, ?_⟩
  · simp [tagEncode]
    omega
  · exact (upspaceOracle_tag_iff i _).2 (by rw [hi]; exact acceptAllD1_accepts _)

/-! ## §3 主结论：`upspaceOracle` 不在像里 -/

/-- **具体差异点**：对任何参数 `(p,nbits,m,f)`，都有一个点使二者不同。
    该点长度 `= i + 2 + ((m+1)·nbits + 1) ≥ (m+1)·nbits + 3`。 -/
theorem exists_diff_point (p nbits m : ℕ) [Fact p.Prime]
    (f : (Fin m → Bool) → Bool) :
    ∃ w : List Bool, algOracleBit p nbits m f w ≠ upspaceOracle w := by
  classical
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective acceptAllD1
  set z : List Bool := List.replicate ((m + 1) * nbits + 1) false with hz
  refine ⟨tagEncode i z, ?_⟩
  have hlen : (tagEncode i z).length = i + 2 + ((m + 1) * nbits + 1) := by
    simp [tagEncode, z]
    omega
  have hne : (tagEncode i z).length ≠ (m + 1) * nbits := by
    rw [hlen]; omega
  have hA : upspaceOracle (tagEncode i z) = true :=
    (upspaceOracle_tag_iff i z).2 (by rw [hi]; exact acceptAllD1_accepts z)
  exact algOracle_ne_of_length_ne p nbits m f hne hA

/-- **块③ 的答案（B）**：`upspaceOracle` **不是**任何 `algOracleBit p nbits m f`。
    因此 `bgs_collapse` 的见证不能直接拿来当代数坍缩见证——按现定义证实不了，
    需要扩「代数 oracle 的像」（如允许 tag 型/非常值缺省 oracle）。 -/
theorem upspace_not_in_image :
    ¬ ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
        @algOracleBit p nbits m inst f = upspaceOracle := by
  rintro ⟨p, nbits, m, inst, f, h⟩
  obtain ⟨w, hw⟩ := @exists_diff_point p nbits m inst f
  exact hw (congrFun h w)

/-- 对偶写法（等价包装）：不存在把 `upspaceOracle` 写进像里的见证。 -/
theorem upspace_not_witness :
    ¬ AlgCollapseWitness upspaceOracle := by
  rintro ⟨p, nbits, m, inst, f, -, h⟩
  exact upspace_not_in_image ⟨p, nbits, m, inst, f, h.symm⟩

/-! ## §4 具体数字（`p = 2, nbits = 2, m = 2`，即 `N = 6`） -/

/-- 具体实例：`N = (2+1)·2 = 6`，true 点被锁在长度 `6` 层。 -/
theorem concrete_true_length (f : (Fin 2 → Bool) → Bool) {w : List Bool}
    (h : algOracleBit 2 2 2 f w = true) : w.length = 6 :=
  algOracle_true_imp_length (p := 2) (nbits := 2) (m := 2) f h

/-- 支撑层（长度 `6` 的位串）共 `2^6 = 64` 条。 -/
theorem concrete_layer_card : Fintype.card (Fin 6 → Bool) = 64 := by
  simp

/-- `p = 2, nbits = 2, m = 2` 版的具体 `≠`：存在一点上二者不同。 -/
theorem concrete_diff (f : (Fin 2 → Bool) → Bool) :
    ∃ w : List Bool, algOracleBit 2 2 2 f w ≠ upspaceOracle w :=
  exists_diff_point (p := 2) (nbits := 2) (m := 2) f

/-! ## §5 公理自检 -/

#print axioms algOracleBit_eq_false_of_length_ne
#print axioms algOracle_true_imp_length
#print axioms algOracle_ne_of_length_ne
#print axioms acceptAllTM_init_space
#print axioms acceptAllTM_accepts
#print axioms runInSpace_halted
#print axioms acceptAllD1_accepts
#print axioms upspace_true_unbounded
#print axioms exists_diff_point
#print axioms upspace_not_in_image
#print axioms upspace_not_witness
#print axioms concrete_true_length
#print axioms concrete_layer_card
#print axioms concrete_diff

end PvsNP
