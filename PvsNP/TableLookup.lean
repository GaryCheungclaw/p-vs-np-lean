import PvsNP.SplitTable

/-!
# L5a · 表驱动模拟机 ①：转移表查找（纯函数层）

交接卡：`CARD_L5a_表查找.md`。**本文件只做纯函数层**：表项、匹配、首个匹配项查找，
以及三条规格定理。**不建机器**（带 / 状态 / 移动留给下一段）。

## 0. 表项的真类型（已 grep 核实）

* 证书层（`InlineCertCompiler.Cert.flat`）：平铺的 `List ℕ`，`chunk3` 切成
  `List (ℕ × ℕ × ℕ)`，三元组 = `(目标状态, 目标符号, 方向码)`（`CodeCodec.δNat` 的写法）；
* 机器层（`SplitTable.Ent5`）：`ℕ × ℕ × ℕ × ℕ × ℕ`，
  `(当前状态, 读到符号, 目标状态, 目标符号, 方向码)`。

查找需要**键**（当前状态、读到符号）与**目标**（后三段）。机器层表项天然带键，
故本文件用 `TableEntry := SplitTable.Ent5`：
键 = `(e.1, e.2.1)`，目标 = `(e.2.2.1, e.2.2.2.1, e.2.2.2.2)`——正好是证书层三元组的形状。

## 1. 内容

| 定义 / 定理 | 内容 |
|---|---|
| `matchB` / `hit` | 键匹配（`Bool` 版与 `Prop` 版，`↔` 互转） |
| `target` | 表项的三段目标 |
| `lookup` | 返回**第一个**键匹配项的目标（`none` = 无匹配） |
| `lookup_none_iff` | `none` ⟺ 表里没有任何匹配项 |
| `lookup_some_iff` | `some r` ⟺ 表可拆成 `l₁ ++ e :: l₂`，`e` 匹配、目标为 `r`、`l₁` 全不匹配（「第一项」） |
| `lookup_det` | `NoDupKeys T`（表内无重复键）⇒ 任意两个匹配项目标相同 |
| `lookup_det_result` | `NoDupKeys T` 且 `lookup = some r` ⇒ 每个匹配项的目标都等于 `r`（结果唯一，与顺序无关） |

判据：零 `sorry` / 零 `admit` / 零新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace TableLookup

open PvsNP.SplitTable

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. 表项、匹配与目标 -/

/-- 表项：`(当前状态, 读到符号, 目标状态, 目标符号, 方向码)`。 -/
abbrev TableEntry := Ent5

/-- 键匹配（可计算版）。 -/
def matchB (e : TableEntry) (st sym : ℕ) : Bool :=
  e.1 == st && e.2.1 == sym

/-- 键匹配（命题版）。 -/
def hit (e : TableEntry) (st sym : ℕ) : Prop :=
  e.1 = st ∧ e.2.1 = sym

/-- 两个版本的匹配一致。 -/
theorem matchB_iff (e : TableEntry) (st sym : ℕ) :
    matchB e st sym = true ↔ hit e st sym := by
  simp [matchB, hit]

/-- 表项的三段目标：`(目标状态, 目标符号, 方向码)`（证书层 `chunk3` 三元组的形状）。 -/
def target (e : TableEntry) : ℕ × ℕ × ℕ :=
  (e.2.2.1, e.2.2.2.1, e.2.2.2.2)

theorem target_eq (e : TableEntry) :
    target e = (e.2.2.1, e.2.2.2.1, e.2.2.2.2) := rfl

/-- 目标三元组同证书层平铺表的三项编码逐字一致。 -/
theorem target_fst (e : TableEntry) : (target e).1 = e.2.2.1 := rfl

theorem target_snd (e : TableEntry) : (target e).2.1 = e.2.2.2.1 := rfl

theorem target_thd (e : TableEntry) : (target e).2.2 = e.2.2.2.2 := rfl

/-! ## 2. 查找：返回第一个匹配项的目标 -/

/-- **查表**：从左到右扫描，返回第一个键匹配的项的**目标**；无匹配给 `none`。 -/
def lookup : List TableEntry → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | [], _, _ => none
  | e :: l, st, sym =>
    match matchB e st sym with
    | true => some (target e)
    | false => lookup l st sym

theorem lookup_nil (st sym : ℕ) : lookup [] st sym = none := rfl

theorem lookup_cons (e : TableEntry) (l : List TableEntry) (st sym : ℕ) :
    lookup (e :: l) st sym =
      (match matchB e st sym with
       | true => some (target e)
       | false => lookup l st sym) := rfl

/-- 头项命中时直接取头项的目标。 -/
theorem lookup_cons_of_match {a : TableEntry} {l : List TableEntry} {st sym : ℕ}
    (h : matchB a st sym = true) :
    lookup (a :: l) st sym = some (target a) := by
  rw [lookup_cons]
  simp [h]

/-- 头项不命中时跳过。 -/
theorem lookup_cons_of_not {a : TableEntry} {l : List TableEntry} {st sym : ℕ}
    (h : ¬ matchB a st sym = true) :
    lookup (a :: l) st sym = lookup l st sym := by
  rw [lookup_cons]
  cases hm : matchB a st sym with
  | true => exact absurd hm h
  | false => rfl

/-! ## 3. 规格定理 -/

/-- **`none` 刻画**：查不到 ⟺ 表里没有任何键匹配项。 -/
theorem lookup_none_iff (T : List TableEntry) (st sym : ℕ) :
    lookup T st sym = none ↔ ∀ e ∈ T, ¬ hit e st sym := by
  induction T with
  | nil => simp [lookup_nil]
  | cons a l ih =>
    by_cases h : matchB a st sym = true
    · rw [lookup_cons_of_match h]
      have hma : hit a st sym := (matchB_iff a st sym).mp h
      constructor
      · intro hnone
        exact absurd hnone (by simp)
      · intro hall
        exact absurd hma (hall a (by simp))
    · rw [lookup_cons_of_not h]
      have hna : ¬ hit a st sym := fun hm => h ((matchB_iff a st sym).mpr hm)
      rw [ih]
      constructor
      · intro hl e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hna
        · exact hl e he'
      · intro hall e he
        exact hall e (List.mem_cons_of_mem a he)

/-- **`some` 刻画（「第一项」）**：结果 `r` ⟺ 表可拆成 `l₁ ++ e :: l₂`，
其中 `e` 键匹配且目标为 `r`，而 `l₁` 里没有任何匹配项。 -/
theorem lookup_some_iff {T : List TableEntry} {st sym : ℕ} {r : ℕ × ℕ × ℕ} :
    lookup T st sym = some r ↔
      ∃ (l₁ l₂ : List TableEntry) (e : TableEntry),
        T = l₁ ++ e :: l₂ ∧ hit e st sym ∧ target e = r ∧
          ∀ e' ∈ l₁, ¬ hit e' st sym := by
  induction T with
  | nil =>
    constructor
    · intro h
      rw [lookup_nil] at h
      exact absurd h (by simp)
    · rintro ⟨l₁, l₂, e, hT, -⟩
      cases l₁ with
      | nil => simp only [List.nil_append] at hT; cases hT
      | cons a l₁' => simp only [List.cons_append] at hT; cases hT
  | cons a l ih =>
    by_cases h : matchB a st sym = true
    · rw [lookup_cons_of_match h]
      have hma : hit a st sym := (matchB_iff a st sym).mp h
      constructor
      · intro hsome
        have hr : target a = r := Option.some.inj hsome
        exact ⟨[], l, a, by simp, hma, hr, by simp⟩
      · rintro ⟨l₁, l₂, e, hT, hme, htr, hno⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hT
          obtain ⟨rfl, -⟩ := hT
          rw [htr]
        | cons a' l₁' =>
          simp only [List.cons_append, List.cons.injEq] at hT
          obtain ⟨rfl, -⟩ := hT
          exact absurd hma (hno a (by simp))
    · rw [lookup_cons_of_not h]
      have hna : ¬ hit a st sym := fun hm => h ((matchB_iff a st sym).mpr hm)
      rw [ih]
      constructor
      · rintro ⟨l₁, l₂, e, hT, hme, htr, hno⟩
        exact ⟨a :: l₁, l₂, e, by simp [hT], hme, htr, fun e' he' => by
          rcases List.mem_cons.mp he' with rfl | he''
          · exact hna
          · exact hno e' he''⟩
      · rintro ⟨l₁, l₂, e, hT, hme, htr, hno⟩
        cases l₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hT
          obtain ⟨rfl, -⟩ := hT
          exact absurd hme hna
        | cons a' l₁' =>
          simp only [List.cons_append, List.cons.injEq] at hT
          obtain ⟨rfl, hT'⟩ := hT
          exact ⟨l₁', l₂, e, hT', hme, htr, fun e' he' => hno e' (by simp [he'])⟩

/-- `some` 结果的来源：表里确实有一项键匹配且目标就是它。 -/
theorem lookup_some_mem {T : List TableEntry} {st sym : ℕ} {r : ℕ × ℕ × ℕ}
    (h : lookup T st sym = some r) :
    ∃ e ∈ T, hit e st sym ∧ target e = r := by
  obtain ⟨l₁, l₂, e, hT, hme, htr, -⟩ := lookup_some_iff.mp h
  exact ⟨e, by rw [hT]; exact List.mem_append_right l₁ (by simp), hme, htr⟩

/-- 查得到 ⟺ 表里存在键匹配项。 -/
theorem lookup_isSome_iff (T : List TableEntry) (st sym : ℕ) :
    (lookup T st sym).isSome ↔ ∃ e ∈ T, hit e st sym := by
  constructor
  · intro h
    cases hl : lookup T st sym with
    | none => rw [hl] at h; exact absurd h (by simp)
    | some r =>
      obtain ⟨e, he, hme, -⟩ := lookup_some_mem hl
      exact ⟨e, he, hme⟩
  · rintro ⟨e, he, hme⟩
    cases hl : lookup T st sym with
    | none => exact absurd hme ((lookup_none_iff T st sym).mp hl e he)
    | some r => rfl

/-! ## 4. 唯一性：无重复键 ⇒ 结果与顺序无关 -/

/-- 表内**无重复键**：任意两项的 `(当前状态, 读到符号)` 不同。 -/
def NoDupKeys (T : List TableEntry) : Prop :=
  T.Pairwise (fun a b => ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1))

theorem noDupKeys_nil : NoDupKeys ([] : List TableEntry) := List.Pairwise.nil

theorem noDupKeys_cons {a : TableEntry} {l : List TableEntry} :
    NoDupKeys (a :: l) ↔
      (∀ b ∈ l, ¬ (a.1 = b.1 ∧ a.2.1 = b.2.1)) ∧ NoDupKeys l :=
  List.pairwise_cons

/-- **确定性**：无重复键时，表里任意两个匹配项的目标相同
（因此查找结果不依赖表项顺序，也不依赖扫描方向）。 -/
theorem lookup_det (T : List TableEntry) (hnd : NoDupKeys T) {st sym : ℕ}
    {e₁ e₂ : TableEntry} (h₁ : e₁ ∈ T) (h₂ : e₂ ∈ T)
    (m₁ : hit e₁ st sym) (m₂ : hit e₂ st sym) :
    target e₁ = target e₂ := by
  induction T with
  | nil => simp at h₁
  | cons a l ih =>
    obtain ⟨hhead, htail⟩ := noDupKeys_cons.mp hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd ⟨m₁.1.trans m₂.1.symm, m₁.2.trans m₂.2.symm⟩ (hhead e₂ h₂')
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd ⟨m₂.1.trans m₁.1.symm, m₂.2.trans m₁.2.symm⟩ (hhead e₁ h₁')
      · exact ih htail h₁' h₂'

/-- **结果唯一**：无重复键时，`lookup` 给出的目标就是每个匹配项的目标。 -/
theorem lookup_det_result {T : List TableEntry} {st sym : ℕ} {r : ℕ × ℕ × ℕ}
    (hnd : NoDupKeys T) (h : lookup T st sym = some r) :
    ∀ e ∈ T, hit e st sym → target e = r := by
  obtain ⟨l₁, l₂, e₀, hT, hm₀, ht₀, -⟩ := lookup_some_iff.mp h
  have he₀ : e₀ ∈ T := by
    rw [hT]
    exact List.mem_append_right l₁ (by simp)
  intro e he hme
  exact (lookup_det T hnd he he₀ hme hm₀).trans ht₀

/-- `lookup` 的结果函数唯一：同一张无重复键的表不可能查出两个不同目标。 -/
theorem lookup_det_unique {T : List TableEntry} {st sym : ℕ} {r r' : ℕ × ℕ × ℕ}
    (hnd : NoDupKeys T) (h : lookup T st sym = some r) (h' : lookup T st sym = some r') :
    r = r' := by
  rw [h] at h'
  exact Option.some.inj h'

/-! ## 5. 小例子（可计算检查） -/

/-- 例：两张表项，第一项键 `(0,0)`、第二项键 `(0,1)`。 -/
example : lookup [(0, 0, 1, 1, 0), (0, 1, 2, 1, 1)] 0 1 = some (2, 1, 1) := by decide

/-- 例：只命中第一项时取第一项目标。 -/
example : lookup [(0, 0, 1, 1, 0)] 0 0 = some (1, 1, 0) := by decide

/-- 例：键不存在给 `none`。 -/
example : lookup [(0, 0, 1, 1, 0)] 0 1 = none := by decide

/-- 例：表为空给 `none`。 -/
example : lookup ([] : List TableEntry) 0 0 = none := by decide

end TableLookup
end PvsNP

#print axioms PvsNP.TableLookup.matchB_iff
#print axioms PvsNP.TableLookup.lookup_none_iff
#print axioms PvsNP.TableLookup.lookup_some_iff
#print axioms PvsNP.TableLookup.lookup_some_mem
#print axioms PvsNP.TableLookup.lookup_isSome_iff
#print axioms PvsNP.TableLookup.lookup_det
#print axioms PvsNP.TableLookup.lookup_det_result
#print axioms PvsNP.TableLookup.lookup_det_unique
