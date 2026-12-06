/-
  PvsNP/HakenSurvivalImpact.lean

  审计：假接口 `HakenSurvivalEstimate` 的下游影响（2026-12-06）

  姊妹文件 `HakenSurvivalProof.lean` 已机检 `¬ HakenSurvivalEstimate`（反例
  `v = 3, w = 2, c = [(0,true)]`：存活 18 > 界 12）。本文件只回答审计的三问。

  ## 问一：谁把它当假设？
  全库（`grep -rn HakenSurvivalEstimate --include=*.lean`）只有 5 处提到它：
    * `ResolutionWidth.lean:311` —— **定义**（`def ... : Prop`）；
    * `HakenMeasure.lean:362` —— 注释（G1 路线描述）；
    * `ResolutionSizeWidth.lean:36,43,239` —— 注释（「不当定理引用」）；
    * `ResolutionRestrictionLemma.lean:5,372` —— 注释（缺口清单）；
    * `HakenSurvivalProof.lean` —— 证伪 + 给修正版。
  没有任何 `theorem` 的**语句**含它。故下游**没有一条定理因它而空真**：0 条。
  §1 另把「假设即爆炸」的机制机检成定理，供以后核对「有没有人偷偷假设它」。

  ⚠️ 公理口径：姊妹文件的 `hakenSurvivalEstimate_false` 经 `#print axioms` 显示依赖
  `cex_count._native.native_decide.ax_1_1`（`native_decide` 的编译器公理）。本文件用
  内核 `decide` 重证同一事实（`old_estimate_false_restated`），所以本文件**零新增公理**
  （只剩 `propext / Classical.choice / Quot.sound` 三条标准公理）。

  ## 问二：修正版能替代几条？
  旧接口唯一为真的实例是 `w = clauseWidth c`（按精确宽度实例化；`w < clauseWidth c`
  的实例本身假，任何修正都救不了，§2）。修正版在该实例上**无条件**给出同样结论，
  所以「按精确宽度实例化」的消费点全部可替代（§3，`corrected_at_exact_width`）。

  ## 问三：能不能直接喂 `HakenMeasure` 的 `hB`？
  **不能**，而且不是「没证」，是**事件不同**：`HakenMeasure.wideSet` 数的是
  「限制后子句仍宽 ≥ W」（`restrictClause` 删去所有已赋值文字后还剩 ≥ W 个变元），
  而 `survCount` 数的是「c 里没有任何文字被满足」。两者互不包含（§4 两条 `decide`
  反例）；决定性数值在 §4 末：v=3、宽 3 全正子句、W=1 时
  `|wideSet| = 19 > 2^1·3^2 = 18 ≥ survCount = 8`——修正版给的上界严格小于真正
  要数的量。这个方向要的是二项尾计数（按「子句里被赋值的变元数 j」分层），不是
  生存估计；仓库里加权版在 `BinomialTail`，无权三值版还没写成引理。

  ## 结论（三行，与 `paper/AUDIT_SURVIVAL_IMPACT.md` 一致）
  * 空真定理：**0 条**（该接口从未作为假设进入任何定理语句）；
  * 修正版可替代：**1 类**（按精确宽度实例化的全部消费点，§3）；
  * 接不上的：`HakenMeasure` 的宽事件（§4 机检 19 > 18），缺的是二项尾，不是这条接口。

  ## 口径
  只 import `HakenSurvivalProof`（转出 `survCount` / 修正版 / 证伪）与
  `ResolutionRestriction`（`restrictClause`）。零 `sorry` / 零 `admit` / 零新增
  `axiom`；只写本文件。
-/

import PvsNP.HakenSurvivalProof
import PvsNP.ResolutionRestriction

namespace PvsNP.ResolutionWidth

open PvsNP.ProofAnalysis

/-! ## §1 旧接口的证伪与「假设即空真」机制 -/

/-- 反例子句：单文字，宽 1（§2 也用它报数字）。 -/
def cex1 : Clause := [(0, true)]

/-- **旧接口字面为假，本文件重证**：`v=3, w=2, c=[(0,true)]` 时旧接口要求
    `18 ≤ 12`。这里用内核 `decide`（不引 `native_decide`），因此不继承姊妹文件
    `cex_count` 的 `native_decide` 公理（见报告「公理口径」一节）。 -/
theorem old_estimate_false_restated : ¬ HakenSurvivalEstimate := by
  intro h
  have h18 : survCount 3 cex1 = 18 := by decide
  have hle : survCount 3 cex1 ≤ 2 ^ 2 * 3 ^ (3 - 2) :=
    h 3 2 cex1 (by decide) (by decide) (by decide)
  rw [h18] at hle
  exact absurd hle (by decide)

/-- **空真机制的机检**：任何把 `HakenSurvivalEstimate` 当假设的定理，结论自动成立
    （`False` 爆炸）。本仓库 0 条定理走到这一步——全库没有这样的假设（文件头清单）；
    这条定理是以后复查用的哨兵。 -/
theorem anything_of_old_estimate (h : HakenSurvivalEstimate) (P : Prop) : P :=
  absurd h old_estimate_false_restated

/-! ## §2 反例数字：`w < clauseWidth c` 的实例无救 -/

/-- 全正子句，宽 2（§4 事件错配反例 B 用）。 -/
def c2 : Clause := [(0, true), (1, true)]

/-- 全正子句，宽 3（§4 反例 A 与数值 19 vs 18 用）。 -/
def c3 : Clause := [(0, true), (1, true), (2, true)]

/-- 旧界在 `w = 2` 时只有 12，实际存活 18（复述姊妹文件的数字）。 -/
example : survCount 3 cex1 = 18 ∧ 2 ^ 2 * 3 ^ (3 - 2) = 12 := by decide

/-- **旧界在小 `w` 上直接失败**：`survCount 3 cex1 = 18 > 12`。
    这说明「把假设方向改回去」的修正只对 `w = clauseWidth c` 有效，对 `w < cw`
    无解——不是证明缺失，是命题为假。 -/
theorem old_bound_fails_at_small_w : ¬ (survCount 3 cex1 ≤ 2 ^ 2 * 3 ^ (3 - 2)) := by
  decide

/-! ## §3 修正版能替代的唯一形态：按精确宽度实例化 -/

/-- 修正版成立（转述，无条件）。 -/
theorem corrected_holds_restated : HakenSurvivalEstimateCorrected :=
  hakenSurvivalEstimateCorrected_holds

/-- 修正版的直接消费形式：宽 ≥ `w` 的子句，存活限制数 `≤ 2^w·3^(v-w)`。 -/
theorem corrected_surv_le {v w : ℕ} {c : Clause} (hv : ∀ l ∈ c, l.1 < v)
    (hw : w ≤ clauseWidth c) : survCount v c ≤ 2 ^ w * 3 ^ (v - w) :=
  hakenSurvivalEstimateCorrected_holds v w c hv hw

/-- **替代定理（核心）**：旧接口唯一为真的实例是 `w = clauseWidth c`；修正版无条件
    给出它。因此凡是「按精确宽度实例化」的旧消费点，都可改吃这条定理，且不再带假设。 -/
theorem corrected_at_exact_width {v : ℕ} {c : Clause} (hv : ∀ l ∈ c, l.1 < v) :
    survCount v c ≤ 2 ^ (clauseWidth c) * 3 ^ (v - clauseWidth c) :=
  survCount_le_cw c hv

/-- 反过来：旧假设确实蕴含这个精确宽度实例（所以「旧接口能证明的合法片段」
    恰是修正版证明的全部）。两者在合法片段上等价，在非法片段上旧接口是假的。 -/
theorem old_imp_exact_width (h : HakenSurvivalEstimate) {v : ℕ} {c : Clause}
    (hv : ∀ l ∈ c, l.1 < v) :
    survCount v c ≤ 2 ^ (clauseWidth c) * 3 ^ (v - clauseWidth c) := by
  have hcv : clauseWidth c ≤ v := clauseWidth_le_of_lt c hv
  exact h v (clauseWidth c) c hcv hv le_rfl

/-! ## §4 与 `HakenMeasure.wideSet` 的事件错配（机检） -/

/-- 把 `Fin v → Option Bool` 看成 `ℕ → Option Bool`（范围外为 `none`）。 -/
def embeds {v : ℕ} (ρ : Fin v → Option Bool) : ℕ → Option Bool :=
  fun n => if h : n < v then ρ ⟨n, h⟩ else none

/-- `HakenMeasure.wideSurvivesB` 的本地复刻：`W ≤ clauseWidth (restrictClause ρ c)`。 -/
def wideOn (W : ℕ) (ρ : ℕ → Option Bool) (c : Clause) : Bool :=
  decide (W ≤ clauseWidth (PvsNP.ResolutionRestriction.restrictClause ρ c))

/-- `v` 个变元上的 `wideOn` 计数集（与 `wideSet` 同型，只是把 `ι` 固定成整个三值空间）。 -/
def wideSetOn {v : ℕ} (W : ℕ) (c : Clause) : Finset (Fin v → Option Bool) :=
  (restrictionsOn v).filter (fun ρ => wideOn W (embeds ρ) c = true)

/-- 反例 A：`wideOn` 成立、但「没被满足」不成立——一条文字被**满足**，另两条留空。 -/
theorem wide_not_imp_surv :
    wideOn 2 (embeds (v := 3) (fun i : Fin 3 => if i = 0 then some true else none)) c3 = true
      ∧ c3.any (satisfiedOn (v := 3) (fun i : Fin 3 => if i = 0 then some true else none)) = true := by
  decide

/-- 反例 B：「没被满足」成立、但 `wideOn` 不成立——一条文字被**证伪**，宽度从 2 掉到 1。 -/
theorem surv_not_imp_wide :
    c2.any (satisfiedOn (v := 2) (fun i : Fin 2 => if i = 0 then some false else none)) = false
      ∧ wideOn 2 (embeds (v := 2) (fun i : Fin 2 => if i = 0 then some false else none)) c2 = false := by
  decide

/-- **决定性数值**：v=3、宽 3 全正子句、W=1。`|wideSet| = 19`；修正版在 `w=1` 的上界是
    `2^1·3^2 = 18`，而 `survCount = 8`。`19 > 18`：修正版**不能**上界 `wideSet`，
    这与「证没证」无关，是事件大小关系反了。 -/
theorem wide_exceeds_corrected_bound :
    (wideSetOn (v := 3) 1 c3).card = 19
      ∧ ¬ ((wideSetOn (v := 3) 1 c3).card ≤ 2 ^ 1 * 3 ^ (3 - 1)) := by
  decide

/-- 同一实例的 `survCount` 读数（8），与 19 对照。 -/
example : survCount 3 c3 = 8 := by decide

/-! ## §4b 两个 `restrictClause` 并存的口径风险（机检）

`ResolutionWidth.restrictClause` 在「某文字被满足」时返回 `none`（整句消失）；
`ResolutionRestriction.restrictClause` 只删掉所有已赋值的文字（句子还在）。
`HakenMeasure.wideSurvivesB` 用的是**后者**；换成前者事件会再变一次。 -/

/-- 同一个 `ρ`、同一条子句，两个 `restrictClause` 给出不同答案：前者 `none`，
    后者 `[(1,true),(2,true)]`。引用 `wideSet` 时必须点名是哪一个。 -/
theorem two_restrictClause_differ :
    restrictClause (embeds (v := 3) (fun i : Fin 3 => if i = 0 then some true else none)) c3 = none
      ∧ PvsNP.ResolutionRestriction.restrictClause
          (embeds (v := 3) (fun i : Fin 3 => if i = 0 then some true else none)) c3
            = [(1, true), (2, true)] := by
  decide

/-- 修正版在 `w = 2` 上对宽 1 子句**不可用**（前提 `2 ≤ clauseWidth c` 假）——
    这正是「旧接口在这类实例上本来就假」的另一面。 -/
example : ¬ (2 ≤ clauseWidth cex1) := by decide

/-! ## §5 修正版的正当消费点：生存事件并集界（可替代的接口形态） -/

/-- 存活集：`c` 在这条限制下没有任何文字被满足。 -/
def survSet {v : ℕ} (c : Clause) : Finset (Fin v → Option Bool) :=
  (restrictionsOn v).filter (fun ρ => c.any (satisfiedOn (v := v) ρ) = false)

/-- `survSet` 的基数就是 `survCount`（定义上一致）。 -/
theorem card_survSet (v : ℕ) (c : Clause) : (survSet (v := v) c).card = survCount v c :=
  rfl

/-- 一族子句的存活集并。 -/
def survUnion {v : ℕ} : List Clause → Finset (Fin v → Option Bool)
  | [] => ∅
  | c :: t => survSet c ∪ survUnion t

/-- 并集基数 ≤ 各集基数之和。 -/
theorem survUnion_card_le_sum {v : ℕ} (l : List Clause) :
    (survUnion (v := v) l).card ≤ (l.map (fun c => (survSet (v := v) c).card)).sum := by
  induction l with
  | nil => simp [survUnion]
  | cons c t ih =>
      change (survSet (v := v) c ∪ survUnion (v := v) t).card ≤ _
      simp only [List.map_cons, List.sum_cons]
      have h := Finset.card_union_le (survSet (v := v) c) (survUnion (v := v) t)
      omega

/-- 逐项 ≤ B ⇒ 和 ≤ 长度 × B。 -/
theorem sum_map_le_mul_length {l : List Clause} {f : Clause → ℕ} {B : ℕ}
    (h : ∀ c ∈ l, f c ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons c t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h c (by simp)
      have h2 := ih (fun d hd => h d (by simp [hd]))
      rw [Nat.succ_mul]; omega

/-- **修正版接口桥（主结果）**：若证明的每条子句宽度 ≥ W、变量都 < v，则「某条子句
    完全不被满足」的限制数 `≤ 子句数 × 2^W·3^(v-W)`。这是 Haken 式 union bound 的计数
    半边，也是修正版能喂的真实消费形态（旧接口在 `w = W` 上要求 `clauseWidth c ≤ W`，
    方向相反，喂不进来）。 -/
theorem surv_union_bound {v W : ℕ} {l : List Clause}
    (hW : ∀ c ∈ l, W ≤ clauseWidth c) (hv : ∀ c ∈ l, ∀ x ∈ c, x.1 < v) :
    (survUnion (v := v) l).card ≤ l.length * (2 ^ W * 3 ^ (v - W)) := by
  refine le_trans (survUnion_card_le_sum l) ?_
  refine le_trans (sum_map_le_mul_length
    (f := fun c => (survSet (v := v) c).card) (B := 2 ^ W * 3 ^ (v - W)) ?_) le_rfl
  intro c hc
  rw [card_survSet]
  exact corrected_surv_le (hv c hc) (hW c hc)

/-- **example 级接线**：v=3、W=2、两条宽 3 全正子句。每条存活 8，并集 ≤ 2·12 = 24。
    这里 `decide` 只负责证前提（宽度与变元范围），结论由 `surv_union_bound` 给出。 -/
example : (survUnion (v := 3) [c3, c3]).card ≤ 2 * (2 ^ 2 * 3 ^ (3 - 2)) :=
  surv_union_bound (W := 2) (by decide) (by decide)

/-- 同一接线的读数：两条子句相同，存活集相同，并集 = 8（界 24 宽松一截）。 -/
example : (survUnion (v := 3) [c3, c3]).card = 8 := by decide

/-- `W = 3` 时界 `= 2^3·3^0 = 8`，与 `survCount` 相等（此实例上界 sharp）。 -/
example : (survUnion (v := 3) [c3]).card ≤ 1 * (2 ^ 3 * 3 ^ (3 - 3)) :=
  surv_union_bound (W := 3) (by decide) (by decide)

/-! ## §6 接不上的地方（写明缺什么）

  1. **事件不匹配**（§4 机检）：`HakenMeasure.wideSet` 数「限制后宽度仍 ≥ W」，
     不是「没被满足」。前者严格更大（19 > 18），所以用修正版给 `haken_bad_event_bound`
     的 `hB` 是**原理上不可能**，不是缺一条证明。
  2. **缺的正确工具是二项尾**：`|wideSet| = Σ_{j=0}^{cw−W} C(cw,j)·2^j·3^(v−cw)`
     （j = 子句里被赋值的变元数；读数 v=cw=3, W=1 时 1+6+12 = 19，W=2 时 1+6 = 7）。
     仓库里 `BinomialTail.sum_weight_resid_wide` 是加权版；无权三值版还没写成引理。
  3. `HakenMeasure.haken_good_restriction` 的 `hsmall` 仍是假设；`HakenConditionalSize`
     已另行机检该路线一批条件式前提互相矛盾（那批空真与本接口无关，另行登记）。
-/

/-! ## §7 审计读数汇总（`#eval`，与报告表格逐行对应） -/

-- 旧接口反例：18 vs 12
#eval (survCount 3 cex1, 2 ^ 2 * 3 ^ (3 - 2))
-- 修正版在精确宽度上的读数（宽 3 子句，w = cw = 3）：8 vs 2^3·3^0 = 8（精确）
#eval (survCount 3 c3, 2 ^ 3 * 3 ^ (3 - 3))
-- 事件错配：wideSet(19/7) vs survCount(8)，W = 1 时 19 > 18
#eval ((wideSetOn (v := 3) 1 c3).card, (wideSetOn (v := 3) 2 c3).card, survCount 3 c3)

end PvsNP.ResolutionWidth
