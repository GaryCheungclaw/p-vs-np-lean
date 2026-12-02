/-
# S2-L3f · 给 `SliceNTM` 立界限

**界限声明（读完再引用 `SliceNTM`）**

1. `SliceNTM` **不是**切片语言的判定机，只是「猜测阶段 + 语义挂钩」的壳：
   `NAccepts` 定义上就是 `guessTM` 的接受，**不看 `dAccepts`，也不看 `x` 的内容**。
2. `link` 不是免费的：`dAccepts` 在长度 `q.eval n` 上为空时，`SliceNTM` 根本装不出来。
3. 真判定机缺的是 OTM→TM 的**确定性**模拟（Savitch 式栈机器），见 `PvsNP/SliceNTM.lean` §0。

本文件只新建，只 `import PvsNP.SliceNTM`；零 `sorry` / `admit` / 新 `axiom` /
`native_decide`；公理只 `propext` / `Classical.choice` / `Quot.sound`（文末自证）。
-/
import PvsNP.SliceNTM

set_option linter.unusedVariables false

namespace PvsNP

open Polynomial

/-! ## §1 · 输入无关性：只认长度 -/

/-- **猜测机接受只看长度**：同长的两个词，接受与否相同。
（连 `h` 都不需要——两边都等价于 `N+1 ≤ t`；保留它是为了让调用方看清「凭什么是长度」。） -/
theorem guess_accepts_indep_of_content (N : ℕ) (x x' : List Bool)
    (h : x.length = x'.length) (t : ℕ) :
    (guessTM N).NAccepts x t ↔ (guessTM N).NAccepts x' t := by
  simp only [guessTM_accepts_iff]

/-- `SliceNTM` 层的同一事实：判决与输入内容无关。 -/
theorem sliceNTM_accepts_indep_of_content (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n)
    (x x' : List Bool) (h : x.length = x'.length) (t : ℕ) :
    S.NAccepts x t ↔ S.NAccepts x' t :=
  guess_accepts_indep_of_content (q.eval n) x x' h t

/-- **更强**：`SliceNTM` 在 `t ≥ q.eval n + 1` 时对**任何**输入都接受，
与 `dAccepts` 无关（`NAccepts` 的定义里根本没有它）。 -/
theorem sliceNTM_NAccepts_unconditional (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n)
    (x : List Bool) : S.NAccepts x (q.eval n + 1) :=
  (guessTM_accepts_iff (N := q.eval n) x (q.eval n + 1)).2 le_rfl

/-- **判定不了内容敏感语言**：若 `L` 在同长的两个词上真假不同，
则没有任何 `SliceNTM` 能在「∃ t 接受」的意义上判定 `L`。
（前提 `L x` / `¬ L x'` 就是卡里说的「同长、真假不同」，不假装证明它。） -/
theorem no_sliceNTM_decides_content_sensitive (q : ℕ[X]) (n : ℕ)
    (L : List Bool → Prop) (x x' : List Bool) (h : x.length = x'.length)
    (hx : L x) (hx' : ¬ L x') :
    ¬ ∃ S : SliceNTM q n, ∀ z : List Bool, (∃ t, S.NAccepts z t) ↔ L z := by
  rintro ⟨S, hS⟩
  obtain ⟨t, ht⟩ := (hS x).2 hx
  have ht' : S.NAccepts x' t :=
    (sliceNTM_accepts_indep_of_content q n S x x' h t).1 ht
  exact hx' ((hS x').1 ⟨t, ht'⟩)

/-- **`dAccepts` 的分歧传不到判决上**：即使 `dAccepts` 在同长的两个猜测词上
一真一假，`SliceNTM` 对所有同长输入给出同一个（且恒真的）判决。 -/
theorem dAccepts_gap_not_detectable (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n)
    (w w' : List Bool) (hw : w.length = q.eval n) (hw' : w'.length = q.eval n)
    (hd : S.dAccepts w) (hd' : ¬ S.dAccepts w') :
    ∀ x x' : List Bool, x.length = x'.length →
      (S.NAccepts x (q.eval n + 1) ↔ S.NAccepts x' (q.eval n + 1)) ∧
        S.NAccepts x (q.eval n + 1) :=
  fun x x' h => ⟨sliceNTM_accepts_indep_of_content q n S x x' h _, sliceNTM_NAccepts_unconditional q n S x⟩

/-! ## §2 · `link` 的强度：不是免费的 -/

/-- **`link` 蕴含 `dAccepts` 在该长度上非空**（取任一被接受的输入即可）。 -/
theorem link_implies_nonempty (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n)
    (h : ∀ x : List Bool, S.NAccepts x (q.eval n + 1)) :
    ∀ x : List Bool, ∃ y : List Bool, y.length = q.eval n ∧ S.dAccepts y :=
  fun x => S.link x (q.eval n + 1) (h x)

/-- 其实单个被接受的输入就够（比卡里的 `∀ x` 前提弱）。 -/
theorem link_of_any_accept (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n) (x : List Bool) :
    ∃ y : List Bool, y.length = q.eval n ∧ S.dAccepts y :=
  S.link x (q.eval n + 1) (sliceNTM_NAccepts_unconditional q n S x)

/-- **反方向：`dAccepts` 为空则 `link` 不可满足**——`SliceNTM` 装不出来。

    （注：`link` 的类型落在 `Prop` 里但它是函数，`¬ S.link` 不是合法写法；
    这里用 `¬ Nonempty`，强度一致。） -/
theorem link_inconsistent_of_empty (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n)
    (h : ∀ y : List Bool, y.length = q.eval n → ¬ S.dAccepts y) :
    ¬ Nonempty (∀ (x : List Bool) (t : ℕ), (guessTM (q.eval n)).NAccepts x t →
      ∃ y : List Bool, y.length = q.eval n ∧ RunOracleUnderTM S.dAccepts y) := by
  rintro ⟨hl⟩
  obtain ⟨y, hy, hd⟩ := hl [] (q.eval n + 1) (sliceNTM_NAccepts_unconditional q n S [])
  exact h y hy hd

/-- 落到结构存在性上：`dAccepts` 在该长度上全假时，**不存在**这样的 `SliceNTM`。 -/
theorem no_sliceNTM_of_empty (q : ℕ[X]) (n : ℕ) (d : List Bool → Prop)
    (h : ∀ y : List Bool, y.length = q.eval n → ¬ d y) :
    ¬ ∃ S : SliceNTM q n, S.dAccepts = d := by
  rintro ⟨S, rfl⟩
  exact link_inconsistent_of_empty q n S h ⟨S.link⟩

/-! ## §3 · 非空性见证：结构本身可居住（不是空壳定义） -/

/-- `dAccepts := 「长度对」` 时 `link` 有真见证（取 `replicate`）。 -/
def fullSlice (q : ℕ[X]) (n : ℕ) : SliceNTM q n where
  dAccepts := fun y => y.length = q.eval n
  link := fun _ _ _ => ⟨List.replicate (q.eval n) false, by simp,
    by simp [RunOracleUnderTM]⟩

theorem fullSlice_dAccepts (q : ℕ[X]) (n : ℕ) (y : List Bool) :
    (fullSlice q n).dAccepts y ↔ y.length = q.eval n := Iff.rfl

/-- **两部分合起来的界限**：一个 `SliceNTM` 的「判决」是恒真的长度函数，
    而它真正的语义内容全部压在 `link` 上（`link` 又强制 `dAccepts` 非空）。 -/
theorem sliceNTM_boundary_summary (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n) :
    (∀ x : List Bool, S.NAccepts x (q.eval n + 1)) ∧
      (∀ x : List Bool, ∃ y : List Bool, y.length = q.eval n ∧ S.dAccepts y) ∧
      (∀ x x' : List Bool, x.length = x'.length → ∀ t : ℕ, S.NAccepts x t ↔ S.NAccepts x' t) :=
  ⟨sliceNTM_NAccepts_unconditional q n S,
   link_of_any_accept q n S,
   fun _ _ h t => sliceNTM_accepts_indep_of_content q n S _ _ h t⟩

/-! ## §4 · 具体钉住 -/

-- 同长不同内容：判决一致。
example (t : ℕ) : (guessTM 2).NAccepts [true, false] t ↔ (guessTM 2).NAccepts [false, true] t :=
  guess_accepts_indep_of_content 2 [true, false] [false, true] rfl t

-- 内容完全无关：单元素词与不同内容的单元素词同判。
example (b b' : Bool) : (guessTM 3).NAccepts [b] 4 ↔ (guessTM 3).NAccepts [b'] 4 :=
  guess_accepts_indep_of_content 3 [b] [b'] rfl 4

-- `SliceNTM` 对任意输入恒接受（`t = q.eval n + 1`）。
example (q : ℕ[X]) (n : ℕ) (S : SliceNTM q n) : S.NAccepts [true] (q.eval n + 1) :=
  sliceNTM_NAccepts_unconditional q n S _

-- 但**不是**恒接受机：`N = 3` 时 3 步不够，换什么内容都一样。
example (b b' : Bool) : ¬ (guessTM 3).NAccepts [b] 3 ∧ ¬ (guessTM 3).NAccepts [b', b'] 3 := by
  constructor <;> intro h <;> have := (guessTM_accepts_iff (N := 3) _ 3).1 h <;> omega

-- `fullSlice` 可居住，且 `dAccepts` 就是「长度对」。
example : (fullSlice 3 2).dAccepts [true, false, true] := by
  rw [fullSlice_dAccepts]; simp
example : ¬ (fullSlice 3 2).dAccepts [true] := by
  rw [fullSlice_dAccepts]; simp

-- 全假 `dAccepts` ⇒ 不存在 `SliceNTM`（`link` 装不出来）。
example (q : ℕ[X]) (n : ℕ) : ¬ ∃ S : SliceNTM q n, S.dAccepts = fun _ => False :=
  no_sliceNTM_of_empty q n (fun _ => False) (fun _ _ h => h)

/-! ## §5 · 公理自证 -/

#print axioms guess_accepts_indep_of_content
#print axioms sliceNTM_NAccepts_unconditional
#print axioms no_sliceNTM_decides_content_sensitive
#print axioms dAccepts_gap_not_detectable
#print axioms link_implies_nonempty
#print axioms link_of_any_accept
#print axioms link_inconsistent_of_empty
#print axioms no_sliceNTM_of_empty
#print axioms sliceNTM_boundary_summary

end PvsNP
