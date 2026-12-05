/-
  PvsNP/HakenEncodeProof.lean — G-enc 的第二半：把**反驳 π 的子句**编码进 Haken 计数

  `HakenEncode.lean` 只编码了 `php n` 的 `n+1` 条宽子句；本文件补另一侧：任意反驳 `π` 的
  子句表 `clausesOf π`，使 `HakenStep.haken_counting_kills` 能直接作用在**证明**上。

  * §1 `maxVar π`（`clausesOf π` 里最大变元编号，自证上界），`proofVar π = maxVar π + 1`。
  * §2 `canon c`：按变元去重（每变元只留最靠后一次出现）。精确关系
    `(canon c).length = clauseWidth c`（**编码宽度 = 不同变元数**），且 `≤ c.length`；
    变元本不重复时相等（宽度保持），有重复/重言式时严格变小（`x ∨ ¬x` 编成宽 1，见 §6）。
  * §3 `encProofClause π c hc`：经 `HakenEncode.encClause` 编成
    `HakenSurvival.Clause (proofVar π)`，`w = clauseWidth c`；编码文字全是 `c` 的文字
    （只挑选不新增——noDrop 侧要的方向）。
  * §4 `proofClauseSet π`：编码集，`card ≤ (clausesOf π).length = 3·|π|`。
  * §5 `haken_kills_proof`：`W ≤ 每条子句 clauseWidth` 且 `card·(2/3)^W < 1` ⇒ 存在
    `ρ` 杀死编码集每一条；`haken_kills_proof_size` 用 `3·|π|` 收口。
  * §6 非空实例（三条宽 3 子句的玩具证明真跑一遍）+ 重复变元/重言式的具体 `≠` + `#eval`。

  ## 诚实条款
  编码保持的是 `clauseWidth`（不同变元数），**不是**字面量个数：`HakenSurvival.Clause`
  要求变元互异，重言式/重复变元必被去重。仍未做：G-trans、G-iter。
  零 `sorry` / 零 `admit` / 零新 `axiom`；只 import，不改既有文件。
-/

import PvsNP.HakenEncode
import PvsNP.HakenStep
import PvsNP.ResolutionWidth

set_option linter.unusedVariables false

namespace PvsNP.HakenEncodeProof

open PvsNP.ProofAnalysis PvsNP.PHP
open PvsNP.HakenMeasure (clausesOf clausesOf_length)
open PvsNP.HakenSurvival (Clause RV survives)
open PvsNP.ResolutionWidth (clauseWidth clauseVars clauseWidth_le_length le_foldr_max)

/-! ## §1 变元上界：`maxVar π` 与 `proofVar π = maxVar π + 1` -/

/-- 一条子句里出现过的最大变元编号（空句为 `0`）。 -/
def maxVarClause (c : Clause) : ℕ := (c.map (fun l => l.1)).foldr max 0

/-- 整个证明的子句表里的最大变元编号。 -/
def maxVar (π : ResProof) : ℕ := ((clausesOf π).map maxVarClause).foldr max 0

/-- 编码使用的变量总数：`maxVar π + 1`（`Fin` 的上界，故所有变元 `< proofVar π`）。 -/
def proofVar (π : ResProof) : ℕ := maxVar π + 1

/-- **越界引理（编码的合法性来源）**：`clausesOf π` 中任一子句的任一文字变元 `< proofVar π`。 -/
theorem lit_lt_proofVar {π : ResProof} {c : Clause} (hc : c ∈ clausesOf π) {l : Lit}
    (hl : l ∈ c) : l.1 < proofVar π := by
  have h1 : l.1 ≤ maxVarClause c := le_foldr_max (List.mem_map.mpr ⟨l, hl, rfl⟩)
  have h2 : maxVarClause c ≤ maxVar π := le_foldr_max (List.mem_map.mpr ⟨c, hc, rfl⟩)
  unfold proofVar
  omega

/-! ## §2 按变元去重：`canon c`，以及它和 `clauseWidth` 的精确关系 -/

/-- 按变元去重：每个变元只保留最靠后的一次出现（同变元的对偶文字只剩一个）。 -/
def canon (c : Clause) : Clause :=
  c.foldr (fun l acc => if l.1 ∈ acc.map (fun x => x.1) then acc else l :: acc) []

/-- 去重后的文字都还在原子句里。 -/
theorem canon_mem {c : Clause} {l : Lit} (h : l ∈ canon c) : l ∈ c := by
  induction c with
  | nil => simp [canon] at h
  | cons l0 t ih =>
      rw [show canon (l0 :: t) =
        (if l0.1 ∈ (canon t).map (fun x => x.1) then canon t else l0 :: canon t) from rfl] at h
      split_ifs at h with hc
      · exact List.mem_cons_of_mem _ (ih h)
      · rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih h')

/-- 去重后变元列表无重复（`HakenSurvival.Clause` 的单射要求）。 -/
theorem vars_canon_nodup (c : Clause) : ((canon c).map (fun l => l.1)).Nodup := by
  induction c with
  | nil => simp [canon]
  | cons l0 t ih =>
      rw [show canon (l0 :: t) =
        (if l0.1 ∈ (canon t).map (fun x => x.1) then canon t else l0 :: canon t) from rfl]
      split_ifs with hc
      · exact ih
      · rw [List.map_cons, List.nodup_cons]
        exact ⟨hc, ih⟩

/-- 原子句的每个变元在去重后仍出现（变元集合不变）。 -/
theorem var_mem_canon {c : Clause} {l : Lit} (hl : l ∈ c) :
    ∃ l' ∈ canon c, l'.1 = l.1 := by
  induction c with
  | nil => simp at hl
  | cons l0 t ih =>
      rw [show canon (l0 :: t) =
        (if l0.1 ∈ (canon t).map (fun x => x.1) then canon t else l0 :: canon t) from rfl]
      rcases List.mem_cons.mp hl with heq | hl'
      · rw [heq]
        split_ifs with hc
        · obtain ⟨l', hl', he⟩ := List.mem_map.mp hc
          exact ⟨l', hl', he⟩
        · exact ⟨l0, List.mem_cons_self .., rfl⟩
      · obtain ⟨l', hl', he⟩ := ih hl'
        split_ifs with hc
        · exact ⟨l', hl', he⟩
        · exact ⟨l', List.mem_cons_of_mem _ hl', he⟩

/-- 变元集合在 `canon` 下不变（双向）。 -/
theorem mem_vars_canon_iff (c : Clause) (x : ℕ) :
    x ∈ (canon c).map (fun l => l.1) ↔ x ∈ c.map (fun l => l.1) := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨l, canon_mem hl, rfl⟩
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨l', hl', he⟩ := var_mem_canon hl
    exact he ▸ List.mem_map.mpr ⟨l', hl', rfl⟩

/-- `clauseVars` 在去重下不变。 -/
theorem clauseVars_canon (c : Clause) : clauseVars c = clauseVars (canon c) := by
  ext x
  simp only [clauseVars, List.mem_toFinset]
  exact (mem_vars_canon_iff c x).symm

/-- **精确宽度关系**：去重后的长度 = 原子句的不同变元数（`clauseWidth`）。 -/
theorem length_canon (c : Clause) : (canon c).length = clauseWidth c := by
  have hv := clauseVars_canon c
  unfold clauseWidth
  rw [hv]
  unfold clauseVars
  rw [List.toFinset_card_of_nodup (vars_canon_nodup c), List.length_map]

/-- 变元无重复时 `clauseWidth` 就等于字面量个数。 -/
theorem clauseWidth_eq_length_of_nodup {c : Clause}
    (h : (c.map (fun l => l.1)).Nodup) : clauseWidth c = c.length := by
  unfold clauseWidth clauseVars
  rw [List.toFinset_card_of_nodup h, List.length_map]


/-! ## §3 单个子句的编码 `encProofClause` -/

/-- 把 `clausesOf π` 的成员 `c` 编码成 `HakenSurvival.Clause (proofVar π)`：
    `w = clauseWidth c`（去重后的长度），变元互异，极性照抄。 -/
def encProofClause (π : ResProof) (c : Clause) (hc : c ∈ clausesOf π) :
    HakenSurvival.Clause (proofVar π) :=
  PvsNP.HakenEncode.encClause (proofVar π) (canon c)
    (fun x hx => lit_lt_proofVar hc (canon_mem hx)) (vars_canon_nodup c)

/-- **编码宽度 = `clauseWidth c`**（精确，不是估计）。 -/
theorem encProofClause_w (π : ResProof) (c : Clause) (hc : c ∈ clausesOf π) :
    (encProofClause π c hc).w = clauseWidth c := by
  rw [encProofClause, PvsNP.HakenEncode.encClause_w, length_canon]

/-- 编码宽度：按定义精确等于 `clauseWidth c`（故 ≤ 字面量个数）；
    变元无重复时进一步 = `c.length`（宽度真正保持）。 -/
theorem encProofClause_w_eq_length (π : ResProof) (c : Clause) (hc : c ∈ clausesOf π)
    (h : (c.map (fun l => l.1)).Nodup) :
    (encProofClause π c hc).w = c.length := by
  rw [encProofClause_w, clauseWidth_eq_length_of_nodup h]

/-- **编码的每个文字都是原子句的文字**（只挑选、不新增；noDrop 侧要的方向）。 -/
theorem encProofClause_lit_mem (π : ResProof) (c : Clause) (hc : c ∈ clausesOf π)
    (i : Fin (encProofClause π c hc).w) :
    (((encProofClause π c hc).vars i).val, (encProofClause π c hc).pol i) ∈ c := by
  have hv : ((encProofClause π c hc).vars i).val = ((canon c).get i).1 := rfl
  have hp : (encProofClause π c hc).pol i = ((canon c).get i).2 := rfl
  rw [hv, hp]
  exact canon_mem (List.get_mem (canon c) i)

/-! ## §4 编码集 `proofClauseSet π` 与 card 界 -/

/-- 编码列表（`clausesOf π` 逐条编码，保留重复）。 -/
def proofClauseList (π : ResProof) : List (HakenSurvival.Clause (proofVar π)) :=
  (clausesOf π).attach.map (fun x => encProofClause π x.1 x.2)

/-- 编码集（去重后的 `Finset`，正是 `haken_counting_kills` 吃的东西）。 -/
noncomputable def proofClauseSet (π : ResProof) : Finset (HakenSurvival.Clause (proofVar π)) := by
  classical
  exact (proofClauseList π).toFinset

/-- 编码列表的成员刻画。 -/
theorem mem_proofClauseList {π : ResProof} {d : HakenSurvival.Clause (proofVar π)} :
    d ∈ proofClauseList π ↔ ∃ (c : Clause) (hc : c ∈ clausesOf π), encProofClause π c hc = d := by
  unfold proofClauseList
  rw [List.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩

/-- 编码集成员 ⇔ 编码列表成员。 -/
theorem mem_proofClauseSet {π : ResProof} {d : HakenSurvival.Clause (proofVar π)} :
    d ∈ proofClauseSet π ↔ d ∈ proofClauseList π := by
  classical
  unfold proofClauseSet
  exact List.mem_toFinset

/-- **card 关系**：编码集基数 ≤ `clausesOf π` 的长度（去重只会减少）。 -/
theorem card_proofClauseSet_le (π : ResProof) :
    (proofClauseSet π).card ≤ (clausesOf π).length := by
  classical
  have h1 : (proofClauseSet π).card ≤ (proofClauseList π).length := by
    unfold proofClauseSet
    exact List.toFinset_card_le (proofClauseList π)
  have h2 : (proofClauseList π).length = (clausesOf π).length := by
    rw [proofClauseList, List.length_map, List.length_attach]
  omega

/-- 常数版：编码集基数 ≤ `3·|π|`。 -/
theorem card_proofClauseSet_le_three (π : ResProof) :
    (proofClauseSet π).card ≤ 3 * π.length := by
  have h := card_proofClauseSet_le π
  rwa [clausesOf_length] at h

/-- **宽度下界传到编码集**：若每条子句宽 ≥ `W`，编码集每条也宽 ≥ `W`。 -/
theorem width_proofClauseSet {π : ResProof} {W : ℕ}
    (hW : ∀ c ∈ clausesOf π, W ≤ clauseWidth c) :
    ∀ d ∈ proofClauseSet π, W ≤ d.w := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := mem_proofClauseList.mp ((mem_proofClauseSet).mp hd)
  rw [encProofClause_w]
  exact hW c hc

/-! ## §5 主结果：把 `haken_counting_kills` 喂给反驳 π 的编码集 -/

/-- **`haken_counting_kills` 的反驳版**：`W ≤ 每条子句宽度` 且
    `|编码集|·(2/3)^W < 1` ⇒ 存在 `ρ : Fin (proofVar π) → RV` 杀死编码集每一条。 -/
theorem haken_kills_proof {π : ResProof} {W : ℕ}
    (hW : ∀ c ∈ clausesOf π, W ≤ clauseWidth c)
    (hsmall : ((proofClauseSet π).card : ℚ) * (2 / 3) ^ W < 1) :
    ∃ ρ : Fin (proofVar π) → RV, ∀ d ∈ proofClauseSet π, ¬ survives ρ d :=
  PvsNP.HakenStep.haken_counting_kills (proofClauseSet π) (width_proofClauseSet hW) hsmall

/-- 常数版：用 `|编码集| ≤ 3·|π|` 收口，阈值只需 `3·|π|·(2/3)^W < 1`。 -/
theorem haken_kills_proof_size {π : ResProof} {W : ℕ}
    (hW : ∀ c ∈ clausesOf π, W ≤ clauseWidth c)
    (hsmall : ((3 * π.length : ℕ) : ℚ) * (2 / 3) ^ W < 1) :
    ∃ ρ : Fin (proofVar π) → RV, ∀ d ∈ proofClauseSet π, ¬ survives ρ d := by
  apply haken_kills_proof hW
  have hcard : ((proofClauseSet π).card : ℚ) ≤ ((3 * π.length : ℕ) : ℚ) := by
    exact_mod_cast card_proofClauseSet_le_three π
  have hpos : (0 : ℚ) ≤ (2 / 3) ^ W := by positivity
  calc ((proofClauseSet π).card : ℚ) * (2 / 3) ^ W
      ≤ ((3 * π.length : ℕ) : ℚ) * (2 / 3) ^ W := mul_le_mul_of_nonneg_right hcard hpos
    _ < 1 := hsmall

/-! ## §6 非空实例与具体数字（防空真） -/

/-- 玩具证明：一步，三个子句都是宽 3 的互异变元子句。 -/
def toyProof : ResProof :=
  [{ pivot := 0
     left := [(0, true), (1, true), (2, true)]
     right := [(0, false), (3, true), (4, true)]
     out := [(1, true), (3, true), (5, true)] }]

/-- 玩具证明的三个子句宽度都是 3（逐条代入）。 -/
theorem toyProof_widths : ∀ c ∈ clausesOf toyProof, 3 ≤ clauseWidth c := by
  intro c hc
  simp only [toyProof, clausesOf, List.mem_cons, List.mem_nil_iff] at hc
  rcases hc with rfl | rfl | rfl | hf
  · decide
  · decide
  · decide
  · exact hf.elim

/-- 编码集非空（防空真）：玩具证明的第一条鸽子句真的编出了一条。 -/
example : (proofClauseSet toyProof).Nonempty :=
  ⟨_, (mem_proofClauseSet).mpr (mem_proofClauseList.mpr
    ⟨[(0, true), (1, true), (2, true)], by decide, rfl⟩)⟩

/-- **真跑一遍**：`3·1·(2/3)^3 = 8/9 < 1`，计数件真的给出一个限制 `ρ`。 -/
example : ∃ ρ : Fin (proofVar toyProof) → RV,
    ∀ d ∈ proofClauseSet toyProof, ¬ survives ρ d := by
  refine haken_kills_proof_size (W := 3) toyProof_widths ?_
  norm_num [toyProof]

/-- **重复变元的具体 `≠`**：长度 3，宽（不同变元数）只有 2。 -/
example : ([(0, true), (0, true), (1, false)] : Clause).length = 3 ∧
    clauseWidth [(0, true), (0, true), (1, false)] = 2 := by decide

/-- **重言式的具体 `≠`**：`x ∨ ¬x` 长 2、宽 1（编码丢对偶文字，不保长度）。 -/
example : ([(0, true), (0, false)] : Clause).length = 2 ∧
    clauseWidth [(0, true), (0, false)] = 1 := by decide

/-! ## §7 `#eval` 实测 -/

-- 玩具证明：最大变元 5、编码变量数 6；三条子句宽 [3,3,3]。二值侧的两组 `≠`。
#eval (maxVar toyProof, proofVar toyProof)
#eval (clausesOf toyProof).map clauseWidth
#eval (([(0, true), (0, true), (1, false)] : Clause).length,
       clauseWidth [(0, true), (0, true), (1, false)])
#eval (([(0, true), (0, false)] : Clause).length, clauseWidth [(0, true), (0, false)])
-- `php 1` 的反驳：六条子句宽度与变元上界。
#eval (maxVar phpOneProof, proofVar phpOneProof)

end PvsNP.HakenEncodeProof
