/-
# L82 · `hbr` 的形状：不是「难证」，是**不可满足**

`SliceFamilyV2.lean:291`（以及 L69 `SliceFamilyFinal.lean:134`）收的前提是

```lean
(hbr : ∀ (W : Language), W ∈ OracleP A →
  ∀ (m : ℕ) (y : List Bool), y.length = m → (RejB B y ↔ y ∈ W))
```

`B` 是固定参数，`RejB B` 与 `W` 无关，所以这句话等于说：

  **`OracleP A` 里每个语言都等于同一个语言 `{y | RejB B y}`。**

## 结论（先说答案）

1. **`hbr` 不可满足**（对任何 `A`）：`OracleP A` 至少含两个不同语言
   （恒真 `Set.univ` 与恒假 `∅`，各由一台零步停机的 OTM 判定），
   而 `hbr` 迫使它们相等。⇒ **`hbr_unsat`**（§2）。这是第 8 个真空前提。
2. 所以「把 `B` 换成 `Bof : Language → TM Qb (Option Bool)`」这条修法
   **在本框架里不可证**：`Qb` 是自由类型变量，取 `Qb = Fin 1` 时**任何** `TM (Fin 1) Γ`
   都只有唯一状态（`start = accept = reject`），由零步即「拒绝」，于是 `RejB` 恒真，
   `hbr'` 又会迫使所有 `W ∈ OracleP A` 相等。⇒ **`hbrBof_unsat`**（§4）。
   （不是我不肯证：是它在 `Qb` 上不成立。）
3. **可证的修法**：`W` 留在外面、`B` 随之选定，即**逐点版**
   `hbrW : ∀ m y, y.length = m → (RejB B y ↔ y ∈ W)`（`W` 固定）。
   这条**可满足**（`hbr_pointwise_sat`，§3），且已足够——
   `SliceFamilyFinal.sliceFamilyCorrect_pointwise` 吃的正是它。
   ⇒ **`sliceFamilyCorrect_v3`**（§5）：`hbr` 槽换成 `hbrW` + 结论逐 `W`，
   把 `hbr` 从「前提」降级成「对每个 `W` 各自的、可满足的接口」。

## 附带发现（写在这里，未在本文件形式化）

`SliceFamilyCorrect A sel` 的 `sel` 是 `fun _ q => sliceMachineForAll ...`，
**不依赖 `W`**；而结论 `x ∈ sliceOf W q ↔ 接受` 对**每个** `W ∈ OracleP A` 都要成立。
若 `W₁ ≠ W₂` 都在 `OracleP A`，取 `q` 使 `q.eval ·` 等于某个只在 `W₁` 有元的长度，
则 `sliceOf W₁ q ≠ sliceOf W₂ q` 而机器侧同一台 ⇒ **`SliceFamilyCorrect` 本身也不可满足**。
`hbr` 只是这个结构病的一个显式症状。修法与上面同型：`sel` 必须随 `W` 变
（`sel W q` 里 `B` 换成 `W` 的判定器），这是比 `hbr` 更大的一次签名手术。

判据：零 sorry / 零 admit；不改任何已存在 `.lean`。
-/

import PvsNP.Relativization
import PvsNP.SliceFamilyLang
import PvsNP.SliceFamilyFinal

namespace PvsNP
namespace SliceFamilyHbr

open Polynomial

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## §1 两台零步停机的 OTM：证明 `P^A` 至少两个语言 -/

/-- 一律接受：`start = accept = 0`，`halted` 在起手格局就成立，零步即停在接受态。 -/
def accAlwaysOTM : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 0
  reject := 1
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)
  ask := 0
  yes := 0
  no := 1
  wr := fun _ _ => none

/-- 一律拒绝：`start = reject = 0`，零步即停在拒绝态。 -/
def rejAlwaysOTM : OTM (Fin 2) (Fin 2) where
  start := 0
  accept := 1
  reject := 0
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ a => (0, a, Dir.stay)
  ask := 0
  yes := 1
  no := 0
  wr := fun _ _ => none

/-- 起手格局的状态就是 `start`（`init` 只动带子）。 -/
theorem init_state (M : OTM (Fin 2) (Fin 2)) (x : List Bool) :
    (M.toTM.init x).state = M.start := by
  cases x <;> rfl

/-- `accAlwaysOTM` 在 `P^A` 里判定 `Set.univ`（时间界 `fun _ => 0`）。 -/
theorem accAlwaysOTM_decides (A : List Bool → Bool) :
    ODecidesInTime accAlwaysOTM A Set.univ (fun _ => 0) := by
  intro x
  constructor
  · -- 零步即停机：起手态 = `start` = `accept`
    show accAlwaysOTM.toTM.halted (accAlwaysOTM.orun A 0 (accAlwaysOTM.oinit x)).cfg
    refine Or.inl ?_
    show (accAlwaysOTM.toTM.init x).state = accAlwaysOTM.accept
    rw [init_state]
    rfl
  · -- 判定：状态 = `accept` ⟺ `x ∈ univ`
    show ((accAlwaysOTM.orun A 0 (accAlwaysOTM.oinit x)).cfg.state = accAlwaysOTM.accept ↔
      x ∈ (Set.univ : Language))
    have hst : (accAlwaysOTM.orun A 0 (accAlwaysOTM.oinit x)).cfg.state
        = accAlwaysOTM.accept := by
      show (accAlwaysOTM.toTM.init x).state = accAlwaysOTM.accept
      rw [init_state]; rfl
    rw [hst]
    exact ⟨fun _ => trivial, fun _ => rfl⟩

/-- `rejAlwaysOTM` 在 `P^A` 里判定 `∅`（时间界 `fun _ => 0`）。 -/
theorem rejAlwaysOTM_decides (A : List Bool → Bool) :
    ODecidesInTime rejAlwaysOTM A (∅ : Language) (fun _ => 0) := by
  intro x
  constructor
  · show rejAlwaysOTM.toTM.halted (rejAlwaysOTM.orun A 0 (rejAlwaysOTM.oinit x)).cfg
    refine Or.inr ?_
    show (rejAlwaysOTM.toTM.init x).state = rejAlwaysOTM.reject
    rw [init_state]
    rfl
  · show ((rejAlwaysOTM.orun A 0 (rejAlwaysOTM.oinit x)).cfg.state = rejAlwaysOTM.accept ↔
      x ∈ (∅ : Language))
    have hst : (rejAlwaysOTM.orun A 0 (rejAlwaysOTM.oinit x)).cfg.state ≠
        rejAlwaysOTM.accept := by
      show (rejAlwaysOTM.toTM.init x).state ≠ rejAlwaysOTM.accept
      rw [init_state]
      decide
    constructor
    · intro h; exact absurd h hst
    · intro h; exact h.elim

/-- `Set.univ ∈ P^A`（指数取 `0`）。 -/
theorem univ_mem_oracleP (A : List Bool → Bool) :
    (Set.univ : Language) ∈ OracleP A :=
  ⟨2, 2, accAlwaysOTM, 0, by
    have h := accAlwaysOTM_decides A
    convert h using 2
    simp⟩

/-- `∅ ∈ P^A`（指数取 `0`）。 -/
theorem empty_mem_oracleP (A : List Bool → Bool) :
    (∅ : Language) ∈ OracleP A :=
  ⟨2, 2, rejAlwaysOTM, 0, by
    have h := rejAlwaysOTM_decides A
    convert h using 2
    simp⟩

/-! ## §2 `hbr` 不可满足 -/

/-- **`hbr` 迫使命题**：`hbr` 成立 ⇒ `OracleP A` 里任意两个语言相等。

（`RejB B` 与 `W` 无关，所以由同一句话在两处取 `m = y.length` 就得到 `y ∈ W₁ ↔ y ∈ W₂`。） -/
theorem eq_of_hbr {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (A : List Bool → Bool)
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    {W₁ W₂ : Language} (h₁ : W₁ ∈ OracleP A) (h₂ : W₂ ∈ OracleP A) : W₁ = W₂ := by
  refine Set.ext fun y => ?_
  exact (hbr W₁ h₁ y.length y rfl).symm.trans (hbr W₂ h₂ y.length y rfl)

/-- **一般版：两个不同语言同在 `OracleP A` ⇒ `hbr` 假。** -/
theorem hbr_false_of_two_langs {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (A : List Bool → Bool)
    (hbr : ∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W))
    {W₁ W₂ : Language} (h₁ : W₁ ∈ OracleP A) (h₂ : W₂ ∈ OracleP A) (hne : W₁ ≠ W₂) : False :=
  hne (eq_of_hbr B A hbr h₁ h₂)

/-- **`hbr` 不可满足**：对任何 `A`、任何 `B`，`SliceFamilyV2.lean:291` 的那条前提都是假的。

反例就取 `W = Set.univ` 与 `W = ∅`（都属 `OracleP A`，由 §1 的两台零步机判定），
在 `y = []`、`m = 0` 处同一句 `RejB B []` 要同时真与假。 -/
theorem hbr_unsat {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (A : List Bool → Bool) :
    ¬ (∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W)) :=
  fun hbr => hbr_false_of_two_langs B A hbr (univ_mem_oracleP A) (empty_mem_oracleP A)
    (by
      intro h
      have hh := congrArg (fun S : Language => ([] : List Bool) ∈ S) h
      simp at hh)

/-! ## §3 逐点版（`W` 固定、`B` 随之选定）**可满足**

用 `Qb = Fin 2`、`start = accept = 0`（零步即接受、永不拒绝）的 `accAllTM`，
配 `W = ∅`：`RejB accAllTM y` 恒假，正好等价于 `y ∈ ∅`。
因此 `hbr` 的逐点形状不是真空前提，是真正的接口。 -/

/-- 一律接受（永不拒绝）的 `TM`，字母表 `Option Bool`（与 `hbr` 的 `B` 同型）。 -/
def accAllTM : TM (Fin 2) (Option Bool) where
  start := 0
  accept := 0
  reject := 1
  blank := none
  inp := fun b => some b
  δ := fun _ a => (0, a, Dir.stay)

/-- `accAllTM` 从不「被拒」：起手格局已停机（在 `accept`），`run` 是常值。 -/
theorem accAllTM_not_rej (y : List Bool) : ¬ SliceFamilyLang.RejB accAllTM y := by
  rintro ⟨t, ht⟩
  have hhalt : accAllTM.halted (EnumLoop.homeBlanks accAllTM.start y 1) := Or.inl rfl
  have hrun : accAllTM.run t (EnumLoop.homeBlanks accAllTM.start y 1)
      = EnumLoop.homeBlanks accAllTM.start y 1 := TM.run_of_halted accAllTM hhalt t
  rw [hrun] at ht
  have hst : accAllTM.start = accAllTM.reject := by
    have := congrArg Cfg.state ht
    simpa only [EnumLoop.homeBlanks_state_self] using this
  exact absurd hst (by decide)

/-- **逐点版可满足**（这就是要收的那条前提，非真空）：`B = accAllTM`、`W = ∅`。 -/
theorem hbr_pointwise_sat (A : List Bool → Bool) :
    ∃ (Qb : Type) (_ : DecidableEq Qb) (B : TM Qb (Option Bool)) (W : Language),
      W ∈ OracleP A ∧
        (∀ (m : ℕ) (y : List Bool), y.length = m → (SliceFamilyLang.RejB B y ↔ y ∈ W)) ∧
        ¬ SliceFamilyLang.RejB B [] :=
  ⟨Fin 2, inferInstance, accAllTM, ∅, empty_mem_oracleP A,
    fun _ y _ => ⟨fun h => absurd h (accAllTM_not_rej y), fun h => h.elim⟩,
    accAllTM_not_rej []⟩

/-! ## §4 「`B` 换成 `Bof : Language → TM Qb (Option Bool)`」不可证

`Qb` 在 V2/V3 的签名里是**自由类型变量**。取 `Qb = Fin 1` 时态空间只有一个元素，
`start = accept = reject`；于是**任何** `B` 在零步就「被拒」，`RejB` 恒真，
`hbr'` 又退化成「所有 `W ∈ OracleP A` 相等」。所以这条修法不是（未证的）定理，
而是**假命题**——把它当已证定理写进 V3 会立刻引入矛盾。 -/

/-- `Fin 1` 上任何 `TM` 都零步「被拒」。 -/
theorem rejB_fin1 (B : TM (Fin 1) (Option Bool)) (y : List Bool) :
    SliceFamilyLang.RejB B y :=
  ⟨0, by
    rw [Subsingleton.elim B.start B.reject]
    exact TM.run_of_halted B (Or.inr (EnumLoop.homeBlanks_state_self B.reject y 1)) 0⟩

/-- **`Bof` 版 `hbr'` 不可满足**：`Bof : Language → TM (Fin 1) (Option Bool)` 时恒假。 -/
theorem hbrBof_unsat (Bof : Language → TM (Fin 1) (Option Bool)) (A : List Bool → Bool) :
    ¬ (∀ (W : Language), W ∈ OracleP A →
      ∀ (m : ℕ) (y : List Bool), y.length = m →
        (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)) := by
  intro h
  have hE := h (∅ : Language) (empty_mem_oracleP A) 0 [] rfl
  exact hE.mp (rejB_fin1 (Bof ∅) [])

/-! ## §5 V3 签名：`W` 留在外面、`hbrW` 逐点、`hnotRejB` 证 `[] ∉ W`

把 V2 里的 `hbr`（∀ `W`）换成 §3 的逐点形状 `hbrW`（`W` 固定），
结论就只在那个 `W` 上——这正是 `sliceFamilyCorrect_pointwise` 的形状，
于是 `hbr` 从「前提」降级为「接口」，`hnil` 由 `hbrW` + `hnotRejB` 现证。 -/

section Assembly

variable {Qb QH QCT : Type} [DecidableEq Qb] [Fintype Qb]
  [DecidableEq QH] [Fintype QH] [DecidableEq QCT] [Fintype QCT]

/-- **`sliceFamilyCorrect_v3`**：`W` 固定版（V2 的 `hbr` 换成可满足的 `hbrW`）。

与 V2 `sliceFamilyCorrect_v2` 的差别只有语言半：

* `hbr : ∀ W ∈ OracleP A, ...`（**不可满足**，见 `hbr_unsat`）→ 删掉；
* `hbrW : ∀ m y, |y| = m → (RejB B y ↔ y ∈ W)`（**可满足**，见 `hbr_pointwise_sat`）；
* 结论只在**同一个** `W` 上（`W ∈ OracleP A` 作为前提 `hW` 给出）；
* `hnil`（`[] ∉ W`）由 `hbrW` + `hnotRejB` 现证（`hnil_of_not_rejB`）。

空间/停机槽（`hPsp`/`hideal`/`hih` 或等价的 `hspace`）与 `hchain0` 原样保留。 -/
theorem sliceFamilyCorrect_v3
    (B : TM Qb (Option Bool)) (l : List ℕ) (Hof : List ℕ → TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) (A : List Bool → Bool) {W : Language}
    (hW : W ∈ OracleP A) {hsteps : List ℕ → ℕ → ℕ} {ctsteps : ℕ → ℕ}
    (hH : ∀ coeffs : List ℕ, SliceFamilyFront.Station (Hof coeffs) (fun n => SliceFamilyFront.oneEntry n)
      (fun n => SliceFamilyFront.oneEntry (EvalPolyTM.polyEval coeffs n)) (hsteps coeffs))
    (hCT : SliceFamilyFront.Station CT (fun m => SliceFamilyFront.oneEntry m)
      (fun m => EnumChainFull.entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (hbrW : ∀ (m : ℕ) (y : List Bool), y.length = m →
      (SliceFamilyLang.RejB B y ↔ y ∈ W))
    (b : ℕ → ℕ) (hclean : ∀ m : ℕ, PvsNP.EnumLoop.CleanHaltsPTB B m (b m) 1)
    (hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
      ∀ t ≤ (SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d q).T x.length,
        (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).run t
            (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
              (PvsNP.EnumChain.chainTM B l.length)).init x)).space
          ≤ (SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d q).S x.length)
    (hchain0 : ∀ (q : ℕ[X]) (x : List Bool), q.eval x.length = 0 →
      ¬ ∃ T0, (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).run T0
          (((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
            (PvsNP.EnumChain.chainTM B l.length)).init x)).state
            = ((SliceFamilyFront.frontTM (Hof (SliceFamilyCoeffs.coeffsOf q)) CT).seq
                (PvsNP.EnumChain.chainTM B l.length)).accept)
    (hnotRejB : ¬ SliceFamilyLang.RejB B []) :
    ∀ (q : ℕ[X]) (x : List Bool),
      (x ∈ sliceOf W q ↔
        OAcceptsInSpace (SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d q).M A x
          ((SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d q).S x.length)
          ((SliceFamilyCoeffs.sliceMachineForAll B l Hof CT d q).T x.length)) :=
  fun q x =>
    PvsNP.SliceFamilyFinal.sliceFamilyCorrect_pointwise B l Hof CT d A
      hH hCT hblank hne hsA hsR hl hbrW b hclean hspace
      (PvsNP.SliceFamilyFinal.hnil_of_not_rejB hbrW hnotRejB) hchain0 q x

end Assembly

#print axioms PvsNP.SliceFamilyHbr.univ_mem_oracleP
#print axioms PvsNP.SliceFamilyHbr.empty_mem_oracleP
#print axioms PvsNP.SliceFamilyHbr.eq_of_hbr
#print axioms PvsNP.SliceFamilyHbr.hbr_false_of_two_langs
#print axioms PvsNP.SliceFamilyHbr.hbr_unsat
#print axioms PvsNP.SliceFamilyHbr.hbr_pointwise_sat
#print axioms PvsNP.SliceFamilyHbr.rejB_fin1
#print axioms PvsNP.SliceFamilyHbr.hbrBof_unsat
#print axioms PvsNP.SliceFamilyHbr.sliceFamilyCorrect_v3

end SliceFamilyHbr
end PvsNP
