/-
# L103 · `hbrW` 与 `hnotRejB` 的**联合不可满足**，以及 v5 的第三条修法

## 0. 冲突（逐字）

`SliceFamilyV4.sliceFamilyCorrect_v4` 的前提包里同时有

* `hbrW : ∀ W ∈ OracleP A, ∀ m y, y.length = m → (RejB (Bof W) y ↔ y ∈ W)`
* `hnotRejB : ∀ W ∈ OracleP A, ¬ RejB (Bof W) []`

取 `W := Set.univ`（`SliceFamilyHbr.univ_mem_oracleP`：`⊤ ∈ OracleP A` 真），
`y := []`, `m := 0`：`hbrW` 给出 `RejB (Bof ⊤) []`（因为 `[] ∈ ⊤`），
`hnotRejB` 给出 `¬ RejB (Bof ⊤) []`。**直接矛盾** ⇒ 前提集对任何 `A` 空满足。
本文件 §1 把它机检成 `v4_slots_unsat`。

## 1. 两条候选修法都**不行**（这是本文件的核心判断）

* **(A) 把 `hbrW` 收到 `m ≥ 1`**：`hbrW` 不再谈 `y = []`，于是 `hnil : [] ∉ W`
  必须**另立前提**并且要对**每个** `W ∈ OracleP A` 成立（结论是 ∀`W` 的，
  见 `SliceFamilyFinal` §0 的提醒）。可 `⊤ ∈ OracleP A` 且 `[] ∈ ⊤`，
  故 `hnil_all_unsat`：这条残余前提**照样空满足**。(A) 只是把矛盾从 `hbrW`
  挪到 `hnil`，**没修**。
* **(B) 把 `W` 的量化域收到「空切片安全」子族 `{W | [] ∉ W}`**：`⊤` 不属于该子族
  （`univ_not_nil_free`），于是 `SliceFamilyCorrect` / `NPSliceSearchWith` / BGS
  对角化所需的 **`∀ W ∈ OracleP A`（含 `⊤`）拿不到**。BGS 结论会掉一个 oracle ⇒ **破坏 BGS**。

**结论：都不安全。** 真相是这个「零切片」根本不是 `hnotRejB` 说的「永不接受」，
而是 **`x ∈ sliceOf W q ↔ RejB (Bof W) []`**（`q.eval |x| = 0` 时）。
这条**由 `hbrW` 白送**（`zeroSlot_of_hbrW`），不是新前提：

## 2. 第三条修法（C）——v5 形状

* 保留 `hbrW`（原样，`m ≥ 0`）；
* **删掉 `hnotRejB`**；
* 把 v4 的 `hchain0`（`q.eval |x| = 0 → 链永不接受`，这条对 `⊤` 是**假**的：
  `sliceOf ⊤ q` 在零处是全语言，`sliceOf_univ_zero`）换成语言半的**真**槽
  `SliceZeroSlot Bof W : ∀ q x, q.eval |x| = 0 → (x ∈ sliceOf W q ↔ RejB (Bof W) [])`。

于是 `⊤` 处两边都真、`∅` 处两边都假 —— **无矛盾**，且 `∀ W` 全保留（不伤 BGS）。

## 3. 非真空（显式模型）

* `W = ⊤`、`Bof ≡ rejAllTM`（起手即停在 reject ⇒ `RejB` 恒真）：`v5_sat_univ`；
* `W = ∅`、`Bof ≡ accAllTM`（永不进 reject ⇒ `RejB` 恒假）：`v5_sat_empty`。

两处都同时满足 `hbrW` + `SliceZeroSlot` —— **恰好是 v4 死掉的那个点**（`⊤`）现在活着。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.SliceFamilyHbr
import PvsNP.SliceFamilyZero

namespace PvsNP
namespace SliceFamilyV5

open Polynomial

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §1 冲突机检：v4 的 `hbrW` ∧ `hnotRejB` 在 `W = ⊤` 处不可满足 -/

/-- `hbrW` 在 `W = ⊤` 处**力推** `RejB B []`（取 `m = 0`, `y = []`）。 -/
theorem hbrW_univ_forces_rejB {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (h : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ (Set.univ : Language))) :
    SliceFamilyLang.RejB B [] :=
  (h 0 [] rfl).mpr (Set.mem_univ [])

/-- **单点版冲突**：同一台 `B` 不可能既 `hbrW`（在 `⊤`）又不拒绝 `[]`。 -/
theorem pair_unsat_univ {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool)) :
    ¬ ((∀ (m : ℕ) (y : List Bool), y.length = m →
          (SliceFamilyLang.RejB B y ↔ y ∈ (Set.univ : Language)))
        ∧ ¬ SliceFamilyLang.RejB B []) :=
  fun ⟨h, hn⟩ => hn (hbrW_univ_forces_rejB B h)

/-- **v4 前提包不可满足**（逐字：`hbrW` 与 `hnotRejB` 的 `∀ W ∈ OracleP A` 形状）。 -/
theorem v4_slots_unsat {Qb : Type} [DecidableEq Qb]
    (Bof : Language → TM Qb (Option Bool)) (A : List Bool → Bool) :
    ¬ ((∀ W : Language, W ∈ OracleP A →
          ∀ (m : ℕ) (y : List Bool), y.length = m →
            (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W))
        ∧ (∀ W : Language, W ∈ OracleP A → ¬ SliceFamilyLang.RejB (Bof W) [])) := by
  rintro ⟨hbr, hn⟩
  have hU : (Set.univ : Language) ∈ OracleP A := SliceFamilyHbr.univ_mem_oracleP A
  exact hn Set.univ hU ((hbr Set.univ hU 0 [] rfl).mpr (Set.mem_univ []))

/-! ## §2 两条候选修法各自的死因（机检） -/

/-- **(A) 的死因**：要让「`[] ∉ W`」对**每个** `W ∈ OracleP A` 成立是不可能的（`⊤` 反例）。 -/
theorem hnil_all_unsat (A : List Bool → Bool) :
    ¬ (∀ W : Language, W ∈ OracleP A → ([] : List Bool) ∉ W) :=
  fun h => h Set.univ (SliceFamilyHbr.univ_mem_oracleP A) (Set.mem_univ [])

/-- **(B) 的死因**：`⊤` 不属于「空切片安全」子族 `{W | [] ∉ W}`，
故用它收窄量化域就拿不到含 `⊤` 的 `∀ W ∈ OracleP A` 结论。 -/
theorem univ_not_nil_free : ¬ (([] : List Bool) ∉ (Set.univ : Language)) :=
  fun h => h (Set.mem_univ [])

/-! ## §3 零切片槽：由 `hbrW` 白送的真命题（不是新前提） -/

/-- `q.eval |x| = 0` 时，`x ∈ sliceOf W q` 等价于 `[] ∈ W`（唯一的零长候选就是 `[]`）。 -/
theorem mem_sliceOf_eval_zero {W : Language} {q : ℕ[X]} {x : List Bool}
    (h0 : q.eval x.length = 0) :
    (x ∈ sliceOf W q ↔ ([] : List Bool) ∈ W) := by
  rw [mem_sliceOf]
  constructor
  · rintro ⟨y, hy, hyW⟩
    rw [h0] at hy
    obtain rfl := List.length_eq_zero_iff.mp hy
    exact hyW
  · intro h
    exact ⟨[], by simp [h0], h⟩

/-- `⊤` 的零切片是全语言（v4 `hchain0` 的「永不接受」在 `⊤` 处为假的根源）。 -/
theorem sliceOf_univ_zero (q : ℕ[X]) (x : List Bool) (h0 : q.eval x.length = 0) :
    x ∈ sliceOf (Set.univ : Language) q :=
  (mem_sliceOf_eval_zero h0).mpr (Set.mem_univ [])

/-- **v5 零切片槽（语言半）**：链在零候选处的正确行为是「接受 ⟺ oracle 机器拒 `[]`」。 -/
def SliceZeroSlot {Qb : Type} [DecidableEq Qb]
    (Bof : Language → TM Qb (Option Bool)) (W : Language) : Prop :=
  ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
    (x ∈ sliceOf W q ↔ SliceFamilyLang.RejB (Bof W) [])

/-- **零切片槽免费**：`hbrW` ⇒ `SliceZeroSlot`（`hnotRejB` 从未需要）。 -/
theorem zeroSlot_of_hbrW {Qb : Type} [DecidableEq Qb]
    (Bof : Language → TM Qb (Option Bool)) (W : Language)
    (hbrW : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)) :
    SliceZeroSlot Bof W :=
  fun q x h0 =>
    (mem_sliceOf_eval_zero h0).trans
      (PvsNP.SliceFamilyZero.rejB_nil_iff (Bof W) hbrW).symm

/-! ## §4 非真空模型：v4 死掉的 `⊤` 点在 v5 下活着 -/

/-- 起手即停在 `reject` 的机器（`start = reject`）：`RejB` **恒真**。 -/
def rejAllTM : TM (Fin 2) (Option Bool) where
  start := 1
  accept := 0
  reject := 1
  blank := none
  inp := fun b => some b
  δ := fun _ a => (1, a, Dir.stay)

/-- `rejAllTM` 拒绝一切（零步即在家 `reject`）。 -/
theorem rejAllTM_rej (y : List Bool) : SliceFamilyLang.RejB rejAllTM y :=
  ⟨0, by
    show rejAllTM.run 0 (EnumLoop.homeBlanks rejAllTM.start y 1)
      = EnumLoop.homeBlanks rejAllTM.reject y 1
    rfl⟩

/-- **模型 1（`W = ⊤`）**：`hbrW` + `SliceZeroSlot` 同时成立，`⊤ ∈ OracleP A`。
    这正是 v4 的矛盾点——删掉 `hnotRejB` 后此处**非真空**。 -/
theorem v5_sat_univ (A : List Bool → Bool) :
    ∃ (Qb : Type) (_ : DecidableEq Qb) (Bof : Language → TM Qb (Option Bool)) (W : Language),
      W ∈ OracleP A ∧
      (∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)) ∧
      SliceZeroSlot Bof W := by
  refine ⟨Fin 2, inferInstance, fun _ => rejAllTM, Set.univ,
    SliceFamilyHbr.univ_mem_oracleP A, ?_, ?_⟩
  · intro m y _
    exact ⟨fun _ => Set.mem_univ y, fun _ => rejAllTM_rej y⟩
  · exact zeroSlot_of_hbrW _ _ (fun m y _ => ⟨fun _ => Set.mem_univ y, fun _ => rejAllTM_rej y⟩)

/-- **模型 2（`W = ∅`）**：`hbrW` + `SliceZeroSlot` 同时成立，`∅ ∈ OracleP A`。 -/
theorem v5_sat_empty (A : List Bool → Bool) :
    ∃ (Qb : Type) (_ : DecidableEq Qb) (Bof : Language → TM Qb (Option Bool)) (W : Language),
      W ∈ OracleP A ∧
      (∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)) ∧
      SliceZeroSlot Bof W := by
  refine ⟨Fin 2, inferInstance, fun _ => SliceFamilyHbr.accAllTM, ∅,
    SliceFamilyHbr.empty_mem_oracleP A, ?_, ?_⟩
  · intro m y _
    exact ⟨fun h => absurd h (SliceFamilyHbr.accAllTM_not_rej y), fun h => h.elim⟩
  · exact zeroSlot_of_hbrW _ _ (fun m y _ =>
      ⟨fun h => absurd h (SliceFamilyHbr.accAllTM_not_rej y), fun h => h.elim⟩)

/-- **v5 语言半非真空**（两个极端 `W` 同时见证；`⊤` 是 v4 的致命点）。 -/
theorem v5_language_half_sat (A : List Bool → Bool) :
    (∃ (Qb : Type) (_ : DecidableEq Qb) (Bof : Language → TM Qb (Option Bool)),
        let W : Language := Set.univ
        W ∈ OracleP A ∧
        (∀ (m : ℕ) (y : List Bool), y.length = m →
          (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)) ∧
        SliceZeroSlot Bof W) ∧
    (∃ (Qb : Type) (_ : DecidableEq Qb) (Bof : Language → TM Qb (Option Bool)),
        let W : Language := (∅ : Language)
        W ∈ OracleP A ∧
        (∀ (m : ℕ) (y : List Bool), y.length = m →
          (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)) ∧
        SliceZeroSlot Bof W) :=
  ⟨⟨Fin 2, inferInstance, fun _ => rejAllTM,
      SliceFamilyHbr.univ_mem_oracleP A,
      fun m y _ => ⟨fun _ => Set.mem_univ y, fun _ => rejAllTM_rej y⟩,
      zeroSlot_of_hbrW _ _ (fun m y _ => ⟨fun _ => Set.mem_univ y, fun _ => rejAllTM_rej y⟩)⟩,
   ⟨Fin 2, inferInstance, fun _ => SliceFamilyHbr.accAllTM,
      SliceFamilyHbr.empty_mem_oracleP A,
      fun m y _ => ⟨fun h => absurd h (SliceFamilyHbr.accAllTM_not_rej y), fun h => h.elim⟩,
      zeroSlot_of_hbrW _ _ (fun m y _ =>
        ⟨fun h => absurd h (SliceFamilyHbr.accAllTM_not_rej y), fun h => h.elim⟩)⟩⟩

/-! ## §5 v5 形状（设计陈述）

`v5` = v4 把 `hnotRejB` 换掉、`hchain0` 换成 `SliceZeroSlot`：

```
hbrW    : ∀ W ∈ OracleP A, ∀ m y, |y| = m → (RejB (Bof W) y ↔ y ∈ W)   -- 原样
zeroSlot: ∀ W ∈ OracleP A, SliceZeroSlot (Bof W) W                     -- 由 hbrW 现证（零前提）
（其余 hblank / hne / hsA / hsR / hclean / hspace 原样；hnotRejB 删除）
结论    : SliceFamilyCorrect A (selW Bof l Hof CT d)
```

零切片槽**不是**前提（`zeroSlot_of_hbrW`），故 v5 的前提集是 v4 的**真子集**，
且 `⊤` 处不再矛盾 ⇒ 修复恰在「删 `hnotRejB` + 纠正零切片语义」这一步。
机器侧（链在零候选时**实际**接受 ⟺ `RejB (Bof W) []`）与 v4 的 `hspace` 同属
**未做的构造义务**（见 `NOTES_L103_NOTREJB.md` §4），本文件不声称已填。
-/

#print axioms PvsNP.SliceFamilyV5.v4_slots_unsat
#print axioms PvsNP.SliceFamilyV5.hnil_all_unsat
#print axioms PvsNP.SliceFamilyV5.univ_not_nil_free
#print axioms PvsNP.SliceFamilyV5.mem_sliceOf_eval_zero
#print axioms PvsNP.SliceFamilyV5.sliceOf_univ_zero
#print axioms PvsNP.SliceFamilyV5.zeroSlot_of_hbrW
#print axioms PvsNP.SliceFamilyV5.rejAllTM_rej
#print axioms PvsNP.SliceFamilyV5.v5_sat_univ
#print axioms PvsNP.SliceFamilyV5.v5_sat_empty
#print axioms PvsNP.SliceFamilyV5.v5_language_half_sat

end SliceFamilyV5
end PvsNP
