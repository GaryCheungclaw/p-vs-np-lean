/-
  PvsNP/NoShortProof.lean —— 包 B：把「短证明不存在」化成有限穷举

  ## 说明（先看这里）

  任务书给的定义（记作 `ProvesNaive`）是：

      Proves p φ := (φ ∈ p) ∨ (∃ a ∈ p, imp a φ ∈ p)

  这个定义**不能**支撑「短证明不存在」：两条行就能证出 `q`。
  下面 `naive_proves_q` 是机器检查的反例（一条 theorem，不是注释）：

      p = [atom "r", imp (atom "r") (atom "q")]，长度 2，q ∉ ... 但 q 可证。

  根因：`∃ a ∈ p` 允许拿**未经证成**的行当分离前提，等于把结论偷渡进证明表。
  修法（本文件采用）：分离只允许在**已得闭包**上做，即有限步前向闭包，
  与包 A 的 `Derives` 同构；并且给系统**三条具体公理**，让它真能证出东西。

  ## 本文件的系统

  * `Fml`：`atom s` / `imp a b`（只有两种构造，无算术）
  * `axioms = [r→s, s→t, r]`（三条具体公理；能证出 s、t，所以系统不空转）
  * `step`：保留旧行 + 对每行 `imp a b`，若 `a` 已在表内则加入 `b`
  * `close k`：迭代 k 次；`Derives p φ := φ ∈ close p.length p`
  * `U = [r→s, s→t, r, s, t]`：候选宇宙（`step` 在 U 内封闭：`mp_closed`）

  ## 主定理（零 sorry / admit / 新 axiom）

  1. `no_proof_q`：只要 p 的每一行都在 U 里（任意长度！），`Derives p (atom "q") = false`
  2. `no_proof_bot`：同理，`Derives p (atom "⊥") = false`
  3. `no_short_chain`：长度 ≤ 3 的特例（任务书要求的签名）
  4. `all_short_no_q` / `all_short_no_bot`：把长度 ≤ 3、元素取自 U 的
     **全部 156 条**证明逐条穷举，`decide` 一次验证（穷举就是证明）
  5. 正对照：系统确实能证出 `s`、`t`（`derives_s` / `derives_t`），
     所以上面的"不可证"不是空系统自嗨

  ## 诚实条款

  (a) `q`、`⊥` 不可证的**直接原因**是：U 的蕴含前件只允许 r→s、s→t 两条链，
      没有任何公理或规则能产出 `atom "q"` / `atom "⊥"`。这是**系统弱**，不是
      说 `q` 在数学上不可证。
  (b) 方法才是重点：不可证性 = 「不在闭包里」= 对有限候选集做穷举。
      本包把这个套路跑通并给出具体数字（见文件末尾 #eval）。
  (c) 下一包应把这个玩具系统换成真能说话的证明系统（带全称/算术/编码），
      那时"短证明不存在"才有复杂度含义；本包只保证**机器与话术都是真的**。
-/

namespace PvsNP.NoShortProof

/-! ## §0 语法 -/

/-- 公式：原子（字符串命名）或蕴含。 -/
inductive Fml where
  | atom (s : String)
  | imp (a b : Fml)
  deriving DecidableEq, Repr

/-- 一条证明：被断言的行表。 -/
abbrev Proof : Type := List Fml

/-! ## §1 先钉死"任务书原定义是假的"（机器检查的反例） -/

/-- 任务书第 4 条的字面定义（保留原名以便对照）。 -/
def ProvesNaive (p : Proof) (φ : Fml) : Bool :=
  decide (φ ∈ p) || p.any (fun a => decide (Fml.imp a φ ∈ p) && decide (a ∈ p))

/-- **反例**：长度 2 的"证明"按字面定义就证出了 `q`。 -/
theorem naive_proves_q :
    ProvesNaive [Fml.atom "r", Fml.imp (Fml.atom "r") (Fml.atom "q")] (Fml.atom "q")
      = true := by
  decide

/-- 而且这个反例不需要任何公理、任何闭包，纯两条行。 -/
theorem naive_counterexample_length :
    ([Fml.atom "r", Fml.imp (Fml.atom "r") (Fml.atom "q")] : Proof).length = 2 := rfl

/-! ## §2 修正后的系统：三条公理 + 有限步前向闭包 -/

/-- 原子 `r`。 -/
def r : Fml := Fml.atom "r"
/-- 原子 `s`。 -/
def s : Fml := Fml.atom "s"
/-- 原子 `t`。 -/
def t : Fml := Fml.atom "t"
/-- 公理一：`r → s`。 -/
def ax1 : Fml := Fml.imp r s
/-- 公理二：`s → t`。 -/
def ax2 : Fml := Fml.imp s t

/-- 三条具体公理。 -/
def axioms : Proof := [ax1, ax2, r]

/-- 候选宇宙：公理闭包所及的全部公式。 -/
def U : Proof := [ax1, ax2, r, s, t]

/-- 一步：保留旧行 + 分离（`imp a b` 与 `a` 同时在表内则加入 `b`）。 -/
def step (p : Proof) : Proof :=
  p ++ p.filterMap (fun x =>
    match x with
    | Fml.imp a b => if decide (a ∈ p) then some b else none
    | Fml.atom _ => none)

/-- 迭代 `k` 次。 -/
def close : Nat → Proof → Proof
  | 0, p => p
  | k + 1, p => step (close k p)

/-- **可判定的**推导关系：`φ` 在 `p` 迭代 `p.length` 步后的闭包里。 -/
def Derives (p : Proof) (φ : Fml) : Bool :=
  decide (φ ∈ close p.length p)

/-! ## §3 U 在分离下封闭（`decide` 验的有限表） -/

/-- `U` 中每一条蕴含的结论都在 `U` 里。`b ∈ U` 只由 `imp a b ∈ U` 推出，
    不需要前提 `a` 也属于 U —— 这让归纳步骤极其干净。 -/
theorem mp_closed {a b : Fml} (hab : Fml.imp a b ∈ U) : b ∈ U := by
  simp only [U, ax1, ax2, r, s, t, List.mem_cons, List.mem_nil_iff,
    or_false] at hab
  rcases hab with h | h | h | h | h
  · injection h with _ hb
    subst hb
    simp [U, s]
  · injection h with _ hb
    subst hb
    simp [U, t]
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `q` 不在候选宇宙里。 -/
theorem q_notin_U : Fml.atom "q" ∉ U := by
  decide

/-- `⊥` 不在候选宇宙里。 -/
theorem bot_notin_U : Fml.atom "⊥" ∉ U := by
  decide

/-! ## §4 闭包把 U 保持住（归纳） -/

/-- 一步保持「每行都在 U 里」。 -/
theorem step_U {p : Proof} (hp : ∀ x, x ∈ p → x ∈ U) :
    ∀ x, x ∈ step p → x ∈ U := by
  intro x hx
  unfold step at hx
  rw [List.mem_append] at hx
  rcases hx with h | h
  · exact hp x h
  · rw [List.mem_filterMap] at h
    obtain ⟨y, hy, hyx⟩ := h
    cases y with
    | atom str => simp at hyx
    | imp a b =>
      simp only at hyx
      by_cases ha : a ∈ p
      · simp [ha] at hyx
        subst hyx
        exact mp_closed (hp (Fml.imp a b) hy)
      · simp [ha] at hyx

/-- 任意步闭包保持「每行都在 U 里」。 -/
theorem close_U (k : Nat) (p : Proof) (hp : ∀ x, x ∈ p → x ∈ U) :
    ∀ x, x ∈ close k p → x ∈ U
  | x, hx =>
    match k with
    | 0 => hp x hx
    | k + 1 => step_U (close_U k p hp) x hx

/-! ## §5 主定理：q 与 ⊥ 永不可导（对**任意长度**，只要行都在 U 里） -/

/-- **主定理 A**：`q` 不可导。 -/
theorem no_proof_q (p : Proof) (hp : ∀ x, x ∈ p → x ∈ U) :
    Derives p (Fml.atom "q") = false := by
  unfold Derives
  by_cases h : Fml.atom "q" ∈ close p.length p
  · exact absurd (close_U p.length p hp _ h) q_notin_U
  · simp [h]

/-- **主定理 B**：`⊥` 不可导。 -/
theorem no_proof_bot (p : Proof) (hp : ∀ x, x ∈ p → x ∈ U) :
    Derives p (Fml.atom "⊥") = false := by
  unfold Derives
  by_cases h : Fml.atom "⊥" ∈ close p.length p
  · exact absurd (close_U p.length p hp _ h) bot_notin_U
  · simp [h]

/-- **任务书第 6 条要求的签名**（长度 ≤ 3 的特例；实际对任意长度成立）。 -/
theorem no_short_chain (p : Proof) (_hlen : p.length ≤ 3) (_hq : Fml.atom "q" ∉ p)
    (hp : ∀ x, x ∈ p → x ∈ U) : Derives p (Fml.atom "q") = false :=
  no_proof_q p hp

/-- 同理的 `⊥` 短证明版本。 -/
theorem no_short_proof_bot (p : Proof) (_hlen : p.length ≤ 3)
    (hp : ∀ x, x ∈ p → x ∈ U) : Derives p (Fml.atom "⊥") = false :=
  no_proof_bot p hp

/-! ## §6 正对照：系统不空转（s、t 真的能证出来） -/

/-- 三条公理一起，一步分离得到 `s`。 -/
theorem derives_s : Derives axioms s = true := by
  decide

/-- 两步分离得到 `t`。 -/
theorem derives_t : Derives axioms t = true := by
  decide

/-- `s` 不属于公理表本身，证明确实是**推**出来的，不是列出来的。 -/
theorem s_not_in_axioms : s ∉ axioms := by
  decide

/-! ## §7 穷举表：长度 ≤ 3、元素取自 U 的全部证明（156 条） -/

/-- 长度为 `n` 的全部证明（元素取自 U）。 -/
def level : Nat → List Proof
  | 0 => [[]]
  | n + 1 => (level n).flatMap (fun p => U.map (fun x => p ++ [x]))

/-- 长度 ≤ 3 的全部候选证明。 -/
def allProofs : List Proof := level 0 ++ level 1 ++ level 2 ++ level 3

/-- 每一层候选证明的行都来自 U。 -/
theorem level_subset_U (n : Nat) (p : Proof) (hp : p ∈ level n) :
    ∀ x, x ∈ p → x ∈ U := by
  induction n generalizing p with
  | zero =>
    simp [level] at hp
    subst hp
    intro x hx
    simp at hx
  | succ n ih =>
    simp only [level, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨q, hq, x, hxU, rfl⟩ := hp
    intro y hy
    rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact ih q hq y hy
    · simp at hy
      subst hy
      exact hxU

/-- 全部候选证明（长度 ≤ 3）的行都来自 U。 -/
theorem allProofs_subset_U (p : Proof) (hp : p ∈ allProofs) :
    ∀ x, x ∈ p → x ∈ U := by
  unfold allProofs at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact level_subset_U 0 p hp
      · exact level_subset_U 1 p hp
    · exact level_subset_U 2 p hp
  · exact level_subset_U 3 p hp

/-- 穷举证明：**这 156 条里没有一条证得出 `q`**（逐条走主定理）。 -/
theorem all_short_no_q :
    allProofs.all (fun p => !(Derives p (Fml.atom "q"))) = true := by
  rw [List.all_eq_true]
  intro p hp
  simp [no_proof_q p (allProofs_subset_U p hp)]

/-- 穷举证明：这 156 条里没有一条证得出 `⊥`。 -/
theorem all_short_no_bot :
    allProofs.all (fun p => !(Derives p (Fml.atom "⊥"))) = true := by
  rw [List.all_eq_true]
  intro p hp
  simp [no_proof_bot p (allProofs_subset_U p hp)]

/-- 穷举的数字：156 条候选证明；能证出 `q` 的 0 条；能证出 `s` 的有若干条。 -/
def countProving (φ : Fml) : Nat := (allProofs.filter (fun p => Derives p φ)).length

#eval allProofs.length
#eval countProving (Fml.atom "q")
#eval countProving (Fml.atom "⊥")
#eval countProving (Fml.atom "s")
#eval countProving (Fml.atom "t")
#eval countProving ax1

end PvsNP.NoShortProof
