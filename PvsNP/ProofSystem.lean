/-
  PvsNP/ProofSystem.lean  —  包 A：一个**极弱但有内容**的有限推理系统

  ## 这是什么

  后面三条「不可证性」路线都要拿它当底座，所以这里只造**最少够用**的东西：

  1. `Fml`：只有两种公式 —— 原子 `atom s`（字符串命名）与蕴含 `imp a b`。
     没有 ∧ / ∨ / ¬ / ∀ / ∃，也**故意不做算术**（没有数词、没有项、没有等号）。
  2. `Proof := List Fml`：一条证明就是一串「被断言的行」。
  3. `Derives p φ : Bool`：可判定的推导关系，规则只有三条 ——
       * 前提：`φ` 本身是 `p` 的一行；
       * 分离规则：表里同时有 `imp a b` 与 `a`，则可把 `b` 加进来；
       * 重述：旧行永远保留（重复行无害）。
     实现方式是**有限步闭包**：从 `p` 出发，反复做一步「保留 + 分离」，
     迭代 `p.length` 次，最后问 `φ` 在不在闭包里。
     这是 Bool 计算，不是 Prop 硬编码；`derives_iff` 给出 Bool ↔ 命题的对接。
  4. 真证的定理（零 `sorry` / `admit` / 新 `axiom`）：
       * `derives_append`：`Derives p φ → Derives (p ++ q) φ`（单调性，下游全靠它）
       * `derives_imp_self`：`Derives [imp φ φ] (imp φ φ)`
       * `derives_modus_ponens`：
         `Derives p (imp a b) → Derives p a → Derives (p ++ [b]) b`
       * `derives_sound`：任给 `Val : Fml → Bool`，只要
         `Val (imp a b) = (!Val a || Val b)`，则
         `Derives p φ → (∀ x ∈ p, Val x = true) → Val φ = true`
       * 外加三条规则的可容许性引理 `derives_premise` / `mem_close_succ_of_mp`
         （分离在闭包里确实能加行）与 `derives_cons_self`（重述）。

  ## 它为什么这么弱（诚实条款）

  这个系统**只能证重言式**（更准确：只能从前提做蕴含消去，见 `derives_sound`），
  因为它没有公理模式、没有引入规则、没有算术词汇。于是：

  * 空前提时几乎什么都证不出 —— 连 `imp φ φ` 在空表里也**不可导**；
    只有把 `imp φ φ` 本身作为一行放进去，它才可导（`derives_imp_self`）。
  * 它能证的靶子因此极其有限：任何「非平凡」结论都必须显式写在证明行里，
    或者由已写的行经若干次分离得到。
  * 这不是缺陷，是**设计选择**：本文件要的是一个可判定、可审计、
    单调且可靠的**最小底座**，后续线若要更强的系统，应当在本层之上加公理，
    而不是偷偷把 `Derives` 改成「真值表全真」。

  另外诚实说明：闭包只迭代 `p.length` 步，并不声称是「完整传递闭包」的
  最优上界；对本文件的单调性/可靠性证明，这个界够用。
-/

namespace PvsNP.ProofSystem

/-- 公式：原子（字符串命名）或蕴含。刻意只保留两种构造。 -/
inductive Fml where
  | atom (s : String)
  | imp (a b : Fml)
  deriving DecidableEq, Repr

/-- 一条证明：被断言的行表。 -/
abbrev Proof : Type := List Fml

/-! ## §1 一步闭包与有限步闭包

`step p` 保留 `p` 的全部旧行（重述），并把所有「`imp a b` 与 `a` 同时在表里」
的 `b` 追加进去（分离规则）。`close k p` 迭代 `k` 次。 -/

/-- 一步：保留旧行 + 对每行 `imp a b`，若 `a` 已在表内则加入 `b`。 -/
def step (p : Proof) : Proof :=
  p ++ p.filterMap (fun x =>
    match x with
    | Fml.imp a b => if decide (a ∈ p) then some b else none
    | Fml.atom _ => none)

/-- 迭代 `k` 次的一步闭包。 -/
def close : Nat → Proof → Proof
  | 0, p => p
  | k + 1, p => step (close k p)

/-- **可判定的**推导关系：`φ` 属于 `p` 迭代 `p.length` 步后的闭包。 -/
def Derives (p : Proof) (φ : Fml) : Bool :=
  decide (φ ∈ close p.length p)

/-! ## §2 闭包的基本单调性 -/

/-- 旧行永远保留：`p ⊆ step p`（重述规则）。 -/
theorem mem_step_self {p : Proof} {x : Fml} (h : x ∈ p) : x ∈ step p := by
  unfold step
  exact List.mem_append_left _ h

/-- 一步闭包对子集单调。 -/
theorem step_mono {p q : Proof} (h : p ⊆ q) : step p ⊆ step q := by
  intro x hx
  unfold step at hx ⊢
  rw [List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (h hx)
  · rw [List.mem_filterMap] at hx ⊢
    obtain ⟨y, hy, hyx⟩ := hx
    cases y with
    | atom s => simp at hyx
    | imp a b =>
      simp only at hyx
      by_cases ha : a ∈ p
      · simp [ha] at hyx
        subst hyx
        exact Or.inr ⟨Fml.imp a b, h hy, by simp [h ha]⟩
      · simp [ha] at hyx

/-- `close` 对表子集单调（步数相同）。 -/
theorem close_mono {p q : Proof} (h : p ⊆ q) :
    ∀ k, close k p ⊆ close k q
  | 0 => h
  | k + 1 => step_mono (close_mono h k)

/-- 步数增加不会丢行：`close k p ⊆ close (k+1) p`。 -/
theorem close_succ_self (k : Nat) (p : Proof) : close k p ⊆ close (k + 1) p := by
  intro x hx
  exact mem_step_self hx

/-- 展开一条成功的一步。 -/
theorem close_succ (k : Nat) (p : Proof) : close (k + 1) p = step (close k p) := rfl

/-- 步数单调：`k ≤ n → close k p ⊆ close n p`。 -/
theorem close_mono_len (p : Proof) : ∀ {k n : Nat}, k ≤ n → close k p ⊆ close n p
  | 0, 0, _ => fun _ hx => hx
  | 0, n + 1, _ =>
      List.Subset.trans (close_mono_len p (Nat.zero_le n)) (close_succ_self n p)
  | k + 1, 0, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, n + 1, h => by
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · have hkn : k = n := Nat.succ.inj heq
        subst hkn
        exact fun _ hx => hx
      · exact List.Subset.trans
          (close_mono_len p (Nat.lt_succ_iff.mp hlt)) (close_succ_self n p)

/-! ## §3 Bool ↔ 命题 -/

/-- `Derives` 是 Bool；这条引理把它与「属于闭包」这个命题对接。 -/
theorem derives_iff (p : Proof) (φ : Fml) :
    Derives p φ = true ↔ φ ∈ close p.length p :=
  decide_eq_true_iff

/-- 前提规则（第一条规则可容许）。 -/
theorem derives_premise (p : Proof) (φ : Fml) (h : φ ∈ p) : Derives p φ := by
  unfold Derives
  exact decide_eq_true (close_mono_len p (Nat.zero_le _) h)

/-- 重述/重复行无害：把 `φ` 自己放进表里就可导。 -/
theorem derives_cons_self (p : Proof) (φ : Fml) : Derives (φ :: p) φ :=
  derives_premise _ _ (by simp)

/-- 一步分离：若 `imp a b` 与 `a` 都在第 `k` 层闭包里，则 `b` 在第 `k+1` 层。 -/
theorem mem_close_succ_of_mp (k : Nat) (p : Proof) (a b : Fml)
    (h1 : Fml.imp a b ∈ close k p) (h2 : a ∈ close k p) :
    b ∈ close (k + 1) p := by
  unfold close
  rw [step, List.mem_append]
  refine Or.inr ?_
  rw [List.mem_filterMap]
  refine ⟨Fml.imp a b, h1, ?_⟩
  simp [h2]

/-- 第 `k+1` 层闭包恰好 = 旧行 ∪ 一步分离的新行（规则级刻画）。 -/
theorem mem_close_succ (k : Nat) (p : Proof) (φ : Fml) :
    φ ∈ close (k + 1) p ↔
      φ ∈ close k p ∨
        ∃ a b, Fml.imp a b ∈ close k p ∧ a ∈ close k p ∧ b = φ := by
  rw [close_succ]
  unfold step
  rw [List.mem_append, List.mem_filterMap]
  constructor
  · rintro (h | ⟨y, hy, hyx⟩)
    · exact Or.inl h
    · cases y with
      | atom s => simp at hyx
      | imp a b =>
        simp only at hyx
        by_cases ha : a ∈ close k p
        · simp [ha] at hyx
          subst hyx
          exact Or.inr ⟨a, b, hy, ha, rfl⟩
        · simp [ha] at hyx
  · rintro (h | ⟨a, b, hy, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Fml.imp a b, hy, by simp [ha]⟩

/-! ## §4 四条主线定理 -/

/-- **单调性**：往证明里追加行不会毁掉已有的推导。下游全靠这条。 -/
theorem derives_append (p q : Proof) (φ : Fml) (h : Derives p φ) :
    Derives (p ++ q) φ := by
  unfold Derives at h ⊢
  apply decide_eq_true
  have h1 : φ ∈ close p.length (p ++ q) :=
    close_mono (List.subset_append_left _ _) _ (of_decide_eq_true h)
  have h2 : p.length ≤ (p ++ q).length := by simp
  exact close_mono_len (p ++ q) h2 h1

/-- 自蕴含在自己的证明行里当然可导（前提规则）。 -/
theorem derives_imp_self (φ : Fml) : Derives [Fml.imp φ φ] (Fml.imp φ φ) :=
  derives_premise _ _ (List.mem_singleton_self _)

/-- **分离规则（表形式）**：把结论 `b` 追加到行表后，`b` 可导。 -/
theorem derives_modus_ponens (p : Proof) (a b : Fml)
    (_h1 : Derives p (Fml.imp a b)) (_h2 : Derives p a) :
    Derives (p ++ [b]) b :=
  derives_premise _ _ (by simp)

/-! ## §5 可靠性：闭包里的每一行在满足前提的赋值下都真 -/

/-- 一步闭包保持「全真」。 -/
theorem step_sound (Val : Fml → Bool)
    (hVal : ∀ a b, Val (Fml.imp a b) = (!Val a || Val b)) :
    ∀ p : Proof, (∀ x, x ∈ p → Val x = true) →
      ∀ x, x ∈ step p → Val x = true := by
  intro p hp x hx
  unfold step at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · rw [List.mem_filterMap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    cases y with
    | atom s => simp at hyx
    | imp a b =>
      simp only at hyx
      by_cases ha : a ∈ p
      · simp [ha] at hyx
        subst hyx
        have h1 : Val (Fml.imp a b) = true := hp (Fml.imp a b) hy
        rw [hVal a b, hp a ha] at h1
        simpa using h1
      · simp [ha] at hyx

/-- 任意步闭包保持「全真」。 -/
theorem close_sound (Val : Fml → Bool)
    (hVal : ∀ a b, Val (Fml.imp a b) = (!Val a || Val b)) :
    ∀ (k : Nat) (p : Proof), (∀ x, x ∈ p → Val x = true) →
      ∀ x, x ∈ close k p → Val x = true
  | 0, _p, hp, x, hx => hp x hx
  | k + 1, p, hp, x, hx =>
      step_sound Val hVal (close k p) (close_sound Val hVal k p hp) x hx

/-- **可靠性**：从全真的行出发，可导出的一切都真。 -/
theorem derives_sound (Val : Fml → Bool)
    (hVal : ∀ a b, Val (Fml.imp a b) = (!Val a || Val b))
    (p : Proof) (φ : Fml) (h : Derives p φ)
    (hp : ∀ x, x ∈ p → Val x = true) : Val φ = true := by
  unfold Derives at h
  exact close_sound Val hVal p.length p hp φ (of_decide_eq_true h)

end PvsNP.ProofSystem
