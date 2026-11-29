import PvsNP.Relativization
import PvsNP.SymMap
import PvsNP.Instantiate
import PvsNP.EnumLoop

/-!
# L13 · 缺口 A：字母表桥 `Fin m → Option Bool`

`OracleP` 里的机器长成 `OTM (Fin k) (Fin m)`（字母表 `Fin m`），而 L7/L8 的枚举循环
`EnumLoop.loopTM` 固定用 `Option Bool`（`none` 空白 / `some false` / `some true`）当字母表。
两边之间原本没有任何编码桥，本文件把它补齐。

## 内容

1. **符号编码** `embAB : Fin m → Option Bool`、**部分解码** `decAB : Option Bool → Option (Fin m)`；
   `decAB (embAB g) = some g`（前提 `m ≤ 3`，见第 5 节为什么绕不过）。
2. **机器换字母表** `OTM.mapSym e`：状态集不动，`δ` 先把新符号解回旧符号再跑原 `δ`，
   写回再编码；`ask/yes/no` 不动；`wr` 走同一个解码。
   `ostep` / `orun` / `oinit` 全部与换字母表交换，于是 `ODecidesInTime` 也搬过去。
3. `embAB_otm : OTM (Fin k) (Fin m) → OTM (Fin k) (Option Bool)`，加上
   `embAB_run`（逐格局对应，带上只差编码）与 `embAB_accept_iff`（接受与否不变）。
4. L8 接口的落地条件：`blank ↦ none`、`inp false ↦ some false`、`inp true ↦ some true`。
5. 退化分析：`m = 1` / `m = 2` / `m ≥ 4` 各会发生什么。

## 诚实的边界（重要）

`Option Bool` 只有 **3** 个符号，`Fin m` 有 `m` 个；单射编码存在 **当且仅当** `m ≤ 3`
（鸽笼）。所以第 2、4 条不是凭空"无条件"：它们的真实前提是 `m ≤ 3`（且 `m ≥ 1`，只为了让
`Function.invFun` 能补全）。要接进 L8 的 `loopTM` 还需三个符号全在像里、且空白/输入约定对齐，
合起来是 **`m = 3`**。详见 `NOTES_L13_ALPHA.md`。

判据：零 sorry、零假定理；`#print axioms` 见文件末尾。
-/

namespace PvsNP
namespace AlphaBridge

set_option maxHeartbeats 800000
set_option linter.unusedVariables false

/-! ## 1. 符号编码与部分解码 -/

/-- `Fin m` 的符号编码进 `Option Bool`：`0 ↦ none`、`1 ↦ some false`、其余 `↦ some true`。
（对 `m ≤ 3` 是单射；对 `m ≥ 4` 必然撞车，见第 5 节。） -/
def embAB {m : ℕ} (g : Fin m) : Option Bool :=
  if g.val = 0 then none else if g.val = 1 then some false else some true

/-- 反方向的**部分**解码：只对 `embAB` 的像上有定义，其余落 `none`。 -/
def decAB {m : ℕ} : Option Bool → Option (Fin m)
  | none => if h : 0 < m then some ⟨0, h⟩ else none
  | some false => if h : 1 < m then some ⟨1, h⟩ else none
  | some true => if h : 2 < m then some ⟨2, h⟩ else none

/-- `m ≤ 2` 时像里没有 `some true`，解码落空。 -/
theorem decAB_true_none_of_le_two {m : ℕ} (hm : m ≤ 2) :
    decAB (m := m) (some true) = none := by
  simp only [decAB]
  rw [dite_eq_right (by omega)]

/-- `m ≤ 1` 时连着 `some false` 也不在像里。 -/
theorem decAB_false_none_of_le_one {m : ℕ} (hm : m ≤ 1) :
    decAB (m := m) (some false) = none := by
  simp only [decAB]
  rw [dite_eq_right (by omega)]

@[simp] theorem embAB_mk_zero {m : ℕ} (h : 0 < m) :
    embAB (⟨0, h⟩ : Fin m) = none := by
  unfold embAB; simp

@[simp] theorem embAB_mk_one {m : ℕ} (h : 1 < m) :
    embAB (⟨1, h⟩ : Fin m) = some false := by
  unfold embAB; simp [show (1 : ℕ) ≠ 0 from by omega]

@[simp] theorem embAB_mk_two {m : ℕ} (h : 2 < m) :
    embAB (⟨2, h⟩ : Fin m) = some true := by
  unfold embAB; simp [show (2 : ℕ) ≠ 0 from by omega, show (2 : ℕ) ≠ 1 from by omega]

@[simp] theorem decAB_none {m : ℕ} (h : 0 < m) :
    decAB (m := m) none = some ⟨0, h⟩ := by
  simp only [decAB]; rw [dite_eq_left h]

@[simp] theorem decAB_false {m : ℕ} (h : 1 < m) :
    decAB (m := m) (some false) = some ⟨1, h⟩ := by
  simp only [decAB]; rw [dite_eq_left h]

@[simp] theorem decAB_true {m : ℕ} (h : 2 < m) :
    decAB (m := m) (some true) = some ⟨2, h⟩ := by
  simp only [decAB]; rw [dite_eq_left h]

/-- **编码—解码往返**（前提 `m ≤ 3`）。这是全部下游证明的引擎：
它说明 `embAB` 在 `m ≤ 3` 时是单射、`decAB` 在其像上是左逆。 -/
theorem decAB_embAB {m : ℕ} (hm : m ≤ 3) (g : Fin m) : decAB (embAB g) = some g := by
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le g.val) g.isLt
  have h3 : g.val < 3 := lt_of_lt_of_le g.isLt hm
  interval_cases h : g.val
  · rw [show embAB g = none from by unfold embAB; simp [h], decAB_none hm0]
    exact congrArg some (Fin.ext (by simp [h]))
  · rw [show embAB g = some false from by
        unfold embAB; simp [h, show (1 : ℕ) ≠ 0 from by omega],
      decAB_false (by omega)]
    exact congrArg some (Fin.ext (by simp [h]))
  · rw [show embAB g = some true from by
        unfold embAB
        simp [h, show (2 : ℕ) ≠ 0 from by omega, show (2 : ℕ) ≠ 1 from by omega],
      decAB_true (by omega)]
    exact congrArg some (Fin.ext (by simp [h]))

/-- 编码是单射（前提 `m ≤ 3`）。 -/
theorem embAB_injective {m : ℕ} (hm : m ≤ 3) : Function.Injective (embAB (m := m)) := by
  intro a b hab
  have h : decAB (m := m) (embAB a) = decAB (m := m) (embAB b) :=
    congrArg (decAB (m := m)) hab
  rw [decAB_embAB hm a, decAB_embAB hm b] at h
  exact Option.some.inj h

/-- `m = 3` 时编码是双射（三个符号全在像里）。接 `loopTM` 需要的就是这一条。 -/
theorem embAB_three_surjective : Function.Surjective (embAB (m := 3)) := by
  intro o
  cases o with
  | none => exact ⟨⟨0, by decide⟩, embAB_mk_zero _⟩
  | some b =>
    cases b
    · exact ⟨⟨1, by decide⟩, embAB_mk_one _⟩
    · exact ⟨⟨2, by decide⟩, embAB_mk_two _⟩

/-- `m = 3` 时编码把三个符号一一对上：这也正是 `Instantiate.optBoolFin3` 的换名。 -/
theorem embAB_three_bijective : Function.Bijective (embAB (m := 3)) :=
  ⟨embAB_injective (by decide), embAB_three_surjective⟩

end AlphaBridge

/-! ## 2. `OTM` 换字母表（状态集不动）

这一节的东西放在 `PvsNP` 根命名空间里（`OCfg.mapSym` / `OTM.mapSym` / `OTMProof.*`），
这样 `c.mapSym e` 的字段记法才能对上类型 `PvsNP.OCfg`。 -/

variable {Q : Type} [DecidableEq Q] {Γ Γ' : Type} [Nonempty Γ] [Nonempty Γ']

/-- 带缓冲的配置换字母表：带子过一遍 `e`，状态与查询缓冲不动。 -/
def OCfg.mapSym (e : Γ → Γ') (c : OCfg Q Γ) : OCfg Q Γ' := ⟨c.cfg.mapSym e, c.buf⟩

@[simp] theorem OCfg.mapSym_buf (e : Γ → Γ') (c : OCfg Q Γ) :
    (c.mapSym e).buf = c.buf := rfl

@[simp] theorem OCfg.mapSym_state (e : Γ → Γ') (c : OCfg Q Γ) :
    (c.mapSym e).cfg.state = c.cfg.state := rfl

/-- `TM` 换字母表抬到 `OTM`：状态名一个不动（`Fin k` 仍是 `Fin k`），
只有字母表换；`wr` 走同一个部分解码（`wr` 出的是**查询位**，不是符号，不用编码）。 -/
noncomputable def OTM.mapSym (e : Γ → Γ') (M : OTM Q Γ) : OTM Q Γ' where
  toTM := M.toTM.mapSym e
  ask := M.ask
  yes := M.yes
  no := M.no
  wr := fun q g' => M.wr q (Function.invFun e g')

namespace OTMProof

variable (e : Γ → Γ') (M : OTM Q Γ)

theorem mapSym_halted_iff (c : OCfg Q Γ) :
    (M.mapSym e).toTM.halted (c.mapSym e).cfg ↔ M.toTM.halted c.cfg :=
  PvsNP.mapSym_halted_iff e M.toTM c.cfg

theorem mapSym_ask (c : OCfg Q Γ) :
    (c.mapSym e).cfg.state = (M.mapSym e).ask ↔ c.cfg.state = M.ask :=
  Iff.rfl

theorem mapSym_answer (c : OCfg Q Γ) (b : Bool) :
    (M.mapSym e).answer (c.mapSym e) b = OCfg.mapSym e (M.answer c b) := by
  cases b <;> rfl

theorem mapSym_plain (he : Function.Injective e) (c : OCfg Q Γ) :
    (M.mapSym e).plain (c.mapSym e) = OCfg.mapSym e (M.plain c) := by
  obtain ⟨⟨s, l, a, r⟩, buf⟩ := c
  show (⟨(M.mapSym e).toTM.step ⟨s, l.map e, e a, r.map e⟩,
      buf ++ ((M.mapSym e).wr s (e a)).toList⟩ : OCfg Q Γ') = _
  rw [show (M.mapSym e).wr s (e a) = M.wr s a from by
    show M.wr s (Function.invFun e (e a)) = M.wr s a
    rw [Function.leftInverse_invFun he]]
  rw [show (M.mapSym e).toTM.step ⟨s, l.map e, e a, r.map e⟩
      = (M.toTM.step ⟨s, l, a, r⟩).mapSym e from
    mapSym_step e he M.toTM ⟨s, l, a, r⟩]
  rfl

/-- `ostep` 交换图：换字母表只换带子，查询/回答/单步全部同步。 -/
theorem mapSym_ostep (he : Function.Injective e) (O : List Bool → Bool) (c : OCfg Q Γ) :
    (M.mapSym e).ostep O (c.mapSym e) = OCfg.mapSym e (M.ostep O c) := by
  rw [OTM.ostep, OTM.ostep]
  by_cases h : M.toTM.halted c.cfg
  · rw [ite_eq_left h, ite_eq_left ((mapSym_halted_iff e M c).2 h)]
  · rw [ite_eq_right h, if_neg (fun hh => h ((mapSym_halted_iff e M c).1 hh))]
    by_cases ha : c.cfg.state = M.ask
    · rw [ite_eq_left ha, ite_eq_left ((mapSym_ask e M c).2 ha)]
      show (M.mapSym e).answer (c.mapSym e) (O (c.mapSym e).buf)
        = OCfg.mapSym e (M.answer c (O c.buf))
      rw [mapSym_answer]
      rfl
    · rw [ite_eq_right ha, if_neg (fun hh => ha ((mapSym_ask e M c).1 hh)), mapSym_plain e M he]

/-- `orun` 交换图（逐时刻）。 -/
theorem mapSym_orun (he : Function.Injective e) (O : List Bool → Bool) (t : ℕ)
    (c : OCfg Q Γ) :
    (M.mapSym e).orun O t (c.mapSym e) = OCfg.mapSym e (M.orun O t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    show (M.mapSym e).orun O t ((M.mapSym e).ostep O (c.mapSym e)) = _
    rw [mapSym_ostep e M he O c]
    exact ih (M.ostep O c)

/-- `oinit` 交换图。 -/
theorem mapSym_oinit (x : List Bool) :
    (M.mapSym e).oinit x = OCfg.mapSym e (M.oinit x) := by
  show (⟨(M.mapSym e).toTM.init x, []⟩ : OCfg Q Γ') = ⟨(M.toTM.init x).mapSym e, []⟩
  rw [show (M.mapSym e).toTM.init x = (M.toTM.init x).mapSym e from
    mapSym_init e M.toTM x]

/-- **接受与否不变**：换字母表后，同一时刻停在接受态 ⟺ 原来停在接受态。 -/
theorem mapSym_accept_iff (he : Function.Injective e) (O : List Bool → Bool) (t : ℕ)
    (c : OCfg Q Γ) :
    ((M.mapSym e).orun O t (c.mapSym e)).cfg.state = (M.mapSym e).accept
      ↔ (M.orun O t c).cfg.state = M.accept := by
  rw [mapSym_orun e M he]
  exact Iff.rfl

end OTMProof

/-- `ODecidesInTime` 沿换字母表搬运（同步数界、同多项式）。 -/
theorem ODecidesInTime.mapSym (e : Γ → Γ') (he : Function.Injective e) (M : OTM Q Γ)
    (A : List Bool → Bool) (L : Language) (T : ℕ → ℕ) (h : ODecidesInTime M A L T) :
    ODecidesInTime (M.mapSym e) A L T := by
  intro x
  obtain ⟨hhalt, hiff⟩ := h x
  have hhalt' : (M.mapSym e).toTM.halted
      ((M.mapSym e).orun A (T x.length) ((M.mapSym e).oinit x)).cfg := by
    rw [OTMProof.mapSym_oinit, OTMProof.mapSym_orun e M he]
    exact (OTMProof.mapSym_halted_iff e M _).2 hhalt
  refine ⟨hhalt', ?_⟩
  rw [OTMProof.mapSym_oinit, OTMProof.mapSym_orun e M he]
  exact hiff

namespace AlphaBridge

/-! ## 3. 接线：`Fin m` 装的机器 → `Option Bool` 装的机器 -/

section Instantiate

open Polynomial

variable {k m : ℕ} [Nonempty (Fin m)]

/-- 把 `OTM (Fin k) (Fin m)` 沿编码搬到 `OTM (Fin k) (Option Bool)`。
状态集、转移表、查询缓冲全部原样，只有字母表换了皮。 -/
noncomputable def embAB_otm (M : OTM (Fin k) (Fin m)) : OTM (Fin k) (Option Bool) :=
  M.mapSym (embAB (m := m))

/-- 底层 `TM`（L8 的 `loopTM` 吃的是 `TM Qb (Option Bool)`）。 -/
noncomputable def embAB_tm (M : OTM (Fin k) (Fin m)) : TM (Fin k) (Option Bool) :=
  (embAB_otm (m := m) M).toTM

@[simp] theorem embAB_tm_start (M : OTM (Fin k) (Fin m)) :
    (embAB_tm M).start = M.toTM.start := rfl

@[simp] theorem embAB_tm_accept (M : OTM (Fin k) (Fin m)) :
    (embAB_tm M).accept = M.toTM.accept := rfl

@[simp] theorem embAB_tm_reject (M : OTM (Fin k) (Fin m)) :
    (embAB_tm M).reject = M.toTM.reject := rfl

theorem embAB_tm_blank (M : OTM (Fin k) (Fin m)) :
    (embAB_tm M).blank = embAB (m := m) M.toTM.blank := rfl

theorem embAB_tm_inp (M : OTM (Fin k) (Fin m)) (b : Bool) :
    (embAB_tm M).inp b = embAB (m := m) (M.toTM.inp b) := rfl

/-- **逐格局对应**：换字母表后跑 `t` 步 = 原机跑 `t` 步再编码（带上只差编码，状态/缓冲不差）。 -/
theorem embAB_run (hm : m ≤ 3) (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg (Fin k) (Fin m)),
      (embAB_otm (m := m) M).orun A t (OCfg.mapSym (embAB (m := m)) c)
        = OCfg.mapSym (embAB (m := m)) (M.orun A t c) :=
  OTMProof.mapSym_orun (embAB (m := m)) M (embAB_injective hm) A

/-- 从初格局出发的版本（下游最常用的形状）。 -/
theorem embAB_run_init (hm : m ≤ 3) (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (t : ℕ) (x : List Bool) :
    (embAB_otm (m := m) M).orun A t ((embAB_otm (m := m) M).oinit x)
      = OCfg.mapSym (embAB (m := m)) (M.orun A t (M.oinit x)) := by
  rw [show (embAB_otm (m := m) M).oinit x
        = OCfg.mapSym (embAB (m := m)) (M.oinit x) from
      OTMProof.mapSym_oinit (embAB (m := m)) M x]
  rw [embAB_run hm M A]

/-- **接受与否不变**（从任意配置出发）。 -/
theorem embAB_accept_iff (hm : m ≤ 3) (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (t : ℕ) (c : OCfg (Fin k) (Fin m)) :
    ((embAB_otm (m := m) M).orun A t (OCfg.mapSym (embAB (m := m)) c)).cfg.state
        = (embAB_otm (m := m) M).accept
      ↔ (M.orun A t c).cfg.state = M.accept :=
  OTMProof.mapSym_accept_iff (embAB (m := m)) M (embAB_injective hm) A t c

/-- **接受与否不变**（从初格局出发、整台机跑 `t` 步）。 -/
theorem embAB_accept_iff_init (hm : m ≤ 3) (M : OTM (Fin k) (Fin m))
    (A : List Bool → Bool) (t : ℕ) (x : List Bool) :
    ((embAB_otm (m := m) M).orun A t ((embAB_otm (m := m) M).oinit x)).cfg.state
        = (embAB_otm (m := m) M).accept
      ↔ (M.orun A t (M.oinit x)).cfg.state = M.accept := by
  rw [embAB_run_init hm M A t x]
  exact Iff.rfl

/-- **判定整体搬运**：`M` 判 `L` 在 `T` 步内 ⟹ 换字母表的机器同步数界判 `L`。 -/
theorem embAB_decides (hm : m ≤ 3) (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (L : Language) (T : ℕ → ℕ) (h : ODecidesInTime M A L T) :
    ODecidesInTime (embAB_otm (m := m) M) A L T :=
  ODecidesInTime.mapSym (embAB (m := m)) (embAB_injective hm) M A L T h

/-- **接线到 `OracleP` 的形状**：`OracleP` 允许任意字母表大小，所以换完字母表（`m' = 3`）
仍是 `P^A` 成员。这条说明"字母表不是障碍"——真正的障碍在枚举循环那侧的接口（第 4、5 节）。 -/
theorem embAB_mem_oracleP (hm : m ≤ 3) (M : OTM (Fin k) (Fin m)) (A : List Bool → Bool)
    (L : Language) (p : ℕ[X]) (h : ODecidesInTime M A L (fun n => p.eval n)) :
    ∃ (k' m' : ℕ) (M' : OTM (Fin k') (Fin m')) (p' : ℕ[X]),
      ODecidesInTime M' A L (fun n => p'.eval n) :=
  ⟨k, 3, (embAB_otm (m := m) M).mapSym (optBoolToFin (le_refl 3)), p,
    ODecidesInTime.mapSym (optBoolToFin (le_refl 3)) (optBoolToFin_injective _)
      (embAB_otm (m := m) M) A L (fun n => p.eval n)
      (embAB_decides hm M A L (fun n => p.eval n) h)⟩

end Instantiate

/-! ## 4. L8 接口的三条落地条件

`loopTM` 的空白约定是 `none`，输入字母是 `some false` / `some true`，而 `homeAt` 摆出来的
候选格正是这两种。所以把机器接到 `loopTM` 上还需要：

* `M.blank.val = 0`（空白是字母表 0 号符号）⟹ 换字母表后 `blank = none`；
* `M.inp false = ⟨1, _⟩`、`M.inp true = ⟨2, _⟩` ⟹ 换字母表后输入字母正好是 `some false` / `some true`。
-/

section LoopInterface

variable {k m : ℕ} [Nonempty (Fin m)]

/-- 空白约定：原机空白是 0 号符号 ⟹ 换字母表后空白是 `none`。 -/
theorem embAB_blank_none (M : OTM (Fin k) (Fin m)) (h : M.toTM.blank.val = 0) :
    (embAB_tm M).blank = none := by
  rw [embAB_tm_blank]
  unfold embAB
  simp [h]

/-- 输入约定：原机把 `false` 写成 1 号符号 ⟹ 换字母表后写成 `some false`。 -/
theorem embAB_inp_false (M : OTM (Fin k) (Fin m)) (h1 : 1 < m)
    (h : M.toTM.inp false = ⟨1, h1⟩) :
    (embAB_tm M).inp false = some false := by
  rw [embAB_tm_inp, h, embAB_mk_one]

/-- 输入约定：原机把 `true` 写成 2 号符号 ⟹ 换字母表后写成 `some true`。 -/
theorem embAB_inp_true (M : OTM (Fin k) (Fin m)) (h2 : 2 < m)
    (h : M.toTM.inp true = ⟨2, h2⟩) :
    (embAB_tm M).inp true = some true := by
  rw [embAB_tm_inp, h, embAB_mk_two]

/-- **`loopTM` 就绪**：三条约定一起满足时，换字母表后的 `TM` 正好符合 `EnumLoop` 的接口
（`blank = none`、两个输入字母是 `some false` / `some true`）。 -/
theorem embAB_loop_ready (M : OTM (Fin k) (Fin m)) (h1 : 1 < m) (h2 : 2 < m)
    (hblank : M.toTM.blank.val = 0) (h0inp : M.toTM.inp false = ⟨1, h1⟩)
    (h1inp : M.toTM.inp true = ⟨2, h2⟩) :
    (embAB_tm M).blank = none ∧ (embAB_tm M).inp false = some false ∧
      (embAB_tm M).inp true = some true :=
  ⟨embAB_blank_none M hblank, embAB_inp_false M h1 h0inp, embAB_inp_true M h2 h1inp⟩

end LoopInterface

/-! ## 5. 退化分支：`m = 1` / `m = 2` / `m ≥ 4`

`Option Bool` 三符号，`Fin m` 要装进去：

* `m = 1`：像只有 `{none}`，也就只有空白；带子上一层全空，**同长候选的像完全一样**
  （下面 `embAB_init_fin_one_eq`），于是 `Rejects` / `InnerAcceptPrefix` 这些
  「内层机在候选 `bs` 上……」的谓词退化成与 `bs` 无关，枚举再也分不出见证。
* `m = 2`：像 `{none, some false}`；候选格 `some true`（`loopTM` 自增第一轮就会写上）
  落在像外，解码只能走 `invFun` 的补全分支，等价性当场断掉。
* `m ≥ 4`：单射不存在（鸽笼），没有任何忠实桥。
* 所以能真正接 `loopTM` 的只有 **`m = 3`**，并外加第 4 节三条约定。
-/

section Degenerate

/-- `m = 1`：单符号字母表整张像只有一个符号——空白。 -/
theorem embAB_fin_one (g : Fin 1) : embAB g = none := by
  have h : g.val = 0 := by have := g.isLt; omega
  rw [show g = ⟨0, by omega⟩ from Fin.ext h, embAB_mk_zero]

theorem embAB_fin_one_range : Set.range (embAB (m := 1)) = {none} := by
  ext o
  constructor
  · rintro ⟨g, rfl⟩
    exact embAB_fin_one g
  · rintro rfl
    exact ⟨⟨0, by decide⟩, embAB_fin_one _⟩

/-- 一律映成 `none` 的列表映射。 -/
theorem map_const_none_list (l : List Bool) :
    l.map (fun _ => (none : Option Bool)) =
      List.replicate l.length (none : Option Bool) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih, List.replicate_succ]

/-- `Fin 1` 上的列表过 `embAB` 全变 `none`。 -/
theorem map_const_fin_one (l : List (Fin 1)) :
    l.map (embAB (m := 1)) = l.map (fun _ => none) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, embAB_fin_one]

/-- 常值 `none` 的字母表映射：带子每个符号格都变成 `none`，状态不动。 -/
theorem mapSym_const_none {Q : Type} (c : Cfg Q (Fin 1)) :
    c.mapSym (embAB (m := 1)) =
      ⟨c.state, c.left.map (fun _ => none), none, c.right.map (fun _ => none)⟩ := by
  obtain ⟨s, l, a, r⟩ := c
  simp only [Cfg.mapSym, map_const_fin_one, embAB_fin_one]

/-- `m = 1` 下换字母表机器的输入映射：`inp` 是常值 `none`。 -/
theorem embAB_inp_fin_one {k : ℕ} (M : OTM (Fin k) (Fin 1)) :
    (embAB_tm M).inp = fun _ => none := by
  funext b
  rw [embAB_tm_inp]
  exact embAB_fin_one _

/-- `m = 1` 下换字母表机器的初格局：带子全空，只有右边格数跟输入长度走。 -/
theorem embAB_init_fin_one {k : ℕ} (M : OTM (Fin k) (Fin 1)) (x : List Bool) :
    (embAB_tm M).init x =
      ⟨(embAB_tm M).start, [], none, List.replicate (x.length - 1) none⟩ := by
  cases x with
  | nil => simp [TM.init, embAB_tm_blank, embAB_fin_one]
  | cons b bs =>
    simp [TM.init, embAB_inp_fin_one M, map_const_none_list, List.replicate_succ]

/-- **「同长候选初格局全同」**：`m = 1` 时换过字母表的机器在任意两个同长输入上初格局
一模一样（全是空白）。于是「内层机在这个候选上怎么跑」与候选内容无关——这就是退化。 -/
theorem embAB_init_fin_one_eq {k : ℕ} (M : OTM (Fin k) (Fin 1)) {x y : List Bool}
    (h : x.length = y.length) :
    (embAB_tm M).init x = (embAB_tm M).init y := by
  rw [embAB_init_fin_one, embAB_init_fin_one, h]

end Degenerate

/-! ## 6. 公理检查 -/

#print axioms PvsNP.AlphaBridge.decAB_embAB
#print axioms PvsNP.AlphaBridge.embAB_injective
#print axioms PvsNP.OTMProof.mapSym_orun
#print axioms PvsNP.OTMProof.mapSym_accept_iff
#print axioms PvsNP.AlphaBridge.embAB_run
#print axioms PvsNP.AlphaBridge.embAB_accept_iff
#print axioms PvsNP.AlphaBridge.embAB_decides
#print axioms PvsNP.AlphaBridge.embAB_loop_ready
#print axioms PvsNP.AlphaBridge.embAB_init_fin_one_eq

end AlphaBridge
end PvsNP
