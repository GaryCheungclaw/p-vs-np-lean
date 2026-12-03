/-
A29 · 自然证明三条件：constructive + useful 给证人，large 必须失败

1. 描述空间 `Desc n = Fin n → GateTy`（A22 每门 2 比特类型场）；属性「快」`isFast := 2n ≤ 324`
   （324 = A22 的 `descBits 1`）。三条：`Constructive`（存在与描述无关的判定清单，长 ≤ `1·(n+1)`）、
   `Useful P s`（规模 ≥ s 全不满足）、`Large P`（每规模随机描述满足比例 ≥ 1/2，计数口径）。
2. 证人：`our_constructive`（清单 = 单条比较 `2n ≤ 324`，`c = 1`，`1 ≤ n+1`，与 A21 求值步数同阶）；
   `our_useful`（`s = 325 = 324+1`：规模 ≥ 325 ⇒ `2n ≥ 650 > 324`）。
3. `our_not_large : ¬ Large Fast`：退成**组合计数版**——`n = 200` 满足数 0（`400 > 324`），
   故 `0 < 1/2`。
4. 数字：`#eval descBits 1 = 324`、`2·3+1 = 7`、`typeFieldBits 200 = 400`；
   证 `324 ≠ 0`、`7 ≠ 3`、`400 ≠ 324`、`326 ≠ 324`。

## large 为什么失败（诚实说明）
A19：`t` 步只看得到头附近 `2t+1` 格，窗口外门位在随机 DAG 里随便取；但 A22 描述按全部 n 门
付比特。窗口省下的抵不上窗口外照样要付的预算 ⇒ 「塞得进 324 比特」在大规模上对所有描述都
假（比随机失败更强），比例 0 < 1/2。

## 诚实边界
「快」只做类型位预算这一粗筛（不是门功能精细刻画）；`checksOf` 被约束成与 `w` 无关（防读答案
作弊）；large 用组合计数口径，未证概率不等式本身。零 `sorry`/`admit`/新 `axiom`，
公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/
import PvsNP.GateAlphabet
import PvsNP.DagEval
import PvsNP.SpaceTimeTruncate

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PvsNP.NaturalProofsA29

open PvsNP
open PvsNP.GateAlphabet
open PvsNP.SpaceTimeTruncate

/-! ## §1 描述空间与「快」属性 -/

/-- `n` 门 DAG 的类型场：每门一个 `GateTy`（A22：每门恰 2 比特）。 -/
abbrev Desc (n : ℕ) : Type := Fin n → GateTy

/-- 类型位比特数：`2 比特 × 门数`（A22 描述里那 `2n` 位）。 -/
def typeFieldBits (n : ℕ) : ℕ := 2 * n

/-- 比特预算：A22 的 `descBits 1 = 324`（`t = 1` 时空图 27 门的全描述长度）。 -/
def budget : ℕ := 324

/-- 属性「快」：类型位场塞得进 324 比特预算（只看规模，不看门功能）。 -/
def isFast (n : ℕ) (_w : Desc n) : Prop := typeFieldBits n ≤ budget

/-- 属性打包：谓词 + 逐规模可判定性（计数/判定都要）。 -/
structure Property where
  holds : (n : ℕ) → Desc n → Prop
  decidable : ∀ n, DecidablePred (holds n)

/-- 本卡的属性实例：`Fast`。 -/
def Fast : Property where
  holds := isFast
  decidable := fun n => fun _w => by unfold isFast; infer_instance

theorem Fast_holds (n : ℕ) (w : Desc n) : Fast.holds n w ↔ isFast n w := Iff.rfl

/-! ## §2 三条定义（按能证的形态） -/

/-- **constructive**：存在一条**与描述无关**的判定清单 `checksOf n`（全是 Bool 比较），
长度 ≤ `c·(n+1)`（`c = 1`，与 A21 求值机 `n+1` 步同口径），且清单全真 ↔ 属性成立。
清单不许依赖 `w`——堵死「读答案」。 -/
def Constructive (P : Property) : Prop :=
  ∃ (checksOf : ℕ → List Bool) (c : ℕ), c = 1 ∧
    (∀ n, (checksOf n).length ≤ c * (n + 1)) ∧
    (∀ n (w : Desc n), (checksOf n).all id = true ↔ P.holds n w)

/-- **useful**：规模 `≥ s` 的**所有**描述都不满足它。 -/
def Useful (P : Property) (s : ℕ) : Prop :=
  ∀ n, s ≤ n → ∀ w : Desc n, ¬ P.holds n w

/-- 规模 `n` 上满足 `P` 的描述个数（组合计数口径）。 -/
def satCard (P : Property) (n : ℕ) : ℕ :=
  (@Finset.filter (Desc n) (fun w => P.holds n w) (P.decidable n) Finset.univ).card

/-- **large（在规模 `n` 上）**：满足数占一半以上，`2·满足数 ≥ 总数`。 -/
def LargeAt (P : Property) (n : ℕ) : Prop :=
  2 * satCard P n ≥ Fintype.card (Desc n)

/-- **large**：在**每个**规模上都占一半以上。 -/
def Large (P : Property) : Prop := ∀ n, LargeAt P n

/-! ## §3 前两条给证人，第三条失败 -/

/-- 描述总数：`4^n`（每门 4 种类型，`GateTy` 大小 4）。 -/
theorem card_desc (n : ℕ) : Fintype.card (Desc n) = 4 ^ n := by
  rw [show Fintype.card (Desc n) = Fintype.card GateTy ^ Fintype.card (Fin n)
      from Fintype.card_fun]
  rw [card_GateTy, Fintype.card_fin]

/-- **验收 2（constructive）**：单条比较 `2n ≤ 324`，`c = 1`，长度 `1 ≤ n+1`。 -/
theorem our_constructive : Constructive Fast := by
  refine ⟨fun n => [decide (typeFieldBits n ≤ budget)], 1, rfl, ?_, ?_⟩
  · intro n
    simp
  · intro n w
    dsimp only
    rw [List.all_cons, List.all_nil, Bool.and_true]
    change decide (typeFieldBits n ≤ budget) = true ↔ Fast.holds n w
    rw [decide_eq_true_eq, Fast_holds]
    rfl

/-- 预算加一：`325 = 324 + 1`。 -/
theorem budget_succ : budget + 1 = 325 := rfl

/-- **验收 2（useful）**：`s = 325`，规模 ≥ 325 ⇒ `2n ≥ 650 > 324` ⇒ 不满足。 -/
theorem our_useful : Useful Fast 325 := by
  intro n hn w h
  rw [Fast_holds, isFast, typeFieldBits, budget] at h
  omega

/-- 在 `n = 200` 上，属性对**所有**描述都为假：`2·200 = 400 > 324`。 -/
theorem fast_false_at_200 (w : Desc 200) : ¬ Fast.holds 200 w := by
  rw [Fast_holds]
  unfold isFast typeFieldBits budget
  norm_num

/-- **组合计数（验收 3 的核心数字）**：`n = 200` 上满足数为 0。 -/
theorem satCard_fast_200 : satCard Fast 200 = 0 := by
  unfold satCard
  have hnil : (@Finset.filter (Desc 200) (fun w => Fast.holds 200 w)
      (Fast.decidable 200) Finset.univ) = ∅ :=
    @Finset.filter_false_of_mem (Desc 200) (fun w => Fast.holds 200 w)
      (Fast.decidable 200) Finset.univ (fun w _ => fast_false_at_200 w)
  rw [hnil]
  simp

/-- `n = 200` 上 large 失败：`2·0 = 0 < 4^200`。 -/
theorem not_large_at_200 : ¬ LargeAt Fast 200 := by
  intro h
  unfold LargeAt at h
  rw [satCard_fast_200, card_desc 200] at h
  have hpos : (0 : ℕ) < 4 ^ 200 := by positivity
  omega

/-- **验收 3：large 必须失败（不得成立）。** -/
theorem our_not_large : ¬ Large Fast := by
  intro h
  exact not_large_at_200 (h 200)

/-! ## §4 数字 -/

-- A22：t=1 描述 324 位；A19：t=3 窗口 7 格；200 门类型场 400 位
#eval (descBits 1, windowCount 3, typeFieldBits 200)

/-- `descBits 1 = 324`（引用 A22，换个名字避免与本名字空间同名）。 -/
theorem budget_from_descBits : descBits 1 = 324 := descBits_one

/-- `2·3+1 = 7`（A19 的窗口）。 -/
theorem window_three : windowCount 3 = 7 := windowCount_three

/-- `324 ≠ 0`。 -/
theorem three24_ne_zero : (324 : ℕ) ≠ 0 := by decide

/-- `7 ≠ 3`（窗口 7 格不是 3）。 -/
theorem seven_ne_three : (7 : ℕ) ≠ 3 := by decide

/-- `200` 门的类型场 = 400 位（`2·200`）。 -/
theorem typeFieldBits_200 : typeFieldBits 200 = 400 := by decide

/-- `400 ≠ 324`：200 门已经超预算。 -/
theorem four100_ne_324 : (400 : ℕ) ≠ 324 := by decide

/-- A21 求值步数口径：`n = 325` 时 `n+1 = 326`。 -/
theorem eval_steps_325 : 325 + 1 = 326 := rfl

/-- `326 ≠ 324`：求值步数也不是预算数，各是各的。 -/
theorem three26_ne_324 : (326 : ℕ) ≠ 324 := by decide

end PvsNP.NaturalProofsA29

#print axioms PvsNP.NaturalProofsA29.our_constructive
#print axioms PvsNP.NaturalProofsA29.our_useful
#print axioms PvsNP.NaturalProofsA29.our_not_large
#print axioms PvsNP.NaturalProofsA29.satCard_fast_200
#print axioms PvsNP.NaturalProofsA29.card_desc
