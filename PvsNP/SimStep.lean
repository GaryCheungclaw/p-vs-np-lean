import PvsNP.TableLookup

/-!
# L5b · 表驱动模拟机 ②：单步执行器（纯函数层）

交接卡：`CARD_L5b_单步执行器.md`。本文件只做**纯函数层**：
模拟配置、写带、单步、多步迭代，以及相应规格定理。
**不建 `TM`、不做带编码**（下一段）。

## 0. 结构选择

`SimCfg`：本文件自建（仓库中现有的 `Cfg*` 结构都带机器/编码包袱，不等价）。
交接卡给了三字段；另加一个 `bump : Bool` 字段记录「左移撞墙」标记
（卡 §2.2 要求「head 为 0 时保持 0 并记录标记，别静默丢」）。

## 1. 语义约定

* 读：`tape.getD head 0`（越界按 0 补，不物理扩带）；
* 写：`writeAt tape head sym'`（写越界时物理补 0 到该位置）；
* 方向码：`0` 左移、`2` 右移、其它码原地（与证书层 `CodeCodec.δNat` 的
  `(目标状态, 目标符号, 方向码)` 三元组约定一致）；
* `lookup` 返回 `none` ⇒ 停机且模拟判 reject（`simStep = none`）。

## 2. 内容

| 定义 / 定理 | 内容 |
|---|---|
| `writeAt` / `writeAt_getD` | 写一格；逐点刻画「只改了这一格」 |
| `stepWith` | 按方向码落一步的纯函数 |
| `simStep` | 单步（`lookup` 为 `none` 时短路为 `none`） |
| `simStep_none_iff` | `simStep = none` ⟺ 查表无匹配 |
| `simStep_some_tape` | 单步成功：带上只有 `head` 格变，其余逐字不变 |
| `lookup_perm` / `simStep_det` | `NoDupKeys` ⇒ 结果与表顺序（`Perm`）无关 |
| `simRun` / `simRun_add` | n 步迭代 + 串联律（`Option` 短路版） |

判据：零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace SimStep

open PvsNP.TableLookup

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. 模拟配置 -/

/-- 模拟配置：带内容、读头位置、当前状态码，外加「左移撞墙」标记。 -/
structure SimCfg where
  tape : List ℕ
  head : ℕ
  st   : ℕ
  bump : Bool := false
deriving DecidableEq, Repr

/-- 读当前格（越界按 0 补）。 -/
def readSym (c : SimCfg) : ℕ := c.tape.getD c.head 0

/-! ## 2. 写带：只改一格 -/

/-- 在位置 `n` 写入 `v`：写越界时物理补 0 到该位置。 -/
def writeAt : List ℕ → ℕ → ℕ → List ℕ
  | [], 0, v => [v]
  | [], n + 1, v => 0 :: writeAt [] n v
  | a :: l, 0, v => v :: l
  | a :: l, n + 1, v => a :: writeAt l n v

/-- 空带的逐点刻画。 -/
theorem writeAt_nil_getD (n i v : ℕ) :
    (writeAt [] n v).getD i 0 = if i = n then v else 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [writeAt]
    | succ i => simp [writeAt]
  | succ n ih =>
    cases i with
    | zero => simp [writeAt]
    | succ i =>
      simp only [writeAt, List.getD_cons_succ, ih i]
      simp [Nat.succ_inj]

/-- **逐点刻画**：写后第 `i` 格 = 若 `i = n` 则 `v`，否则原值（越界 0）。 -/
theorem writeAt_getD (l : List ℕ) (n i v : ℕ) :
    (writeAt l n v).getD i 0 = if i = n then v else l.getD i 0 := by
  induction l generalizing n i with
  | nil => simpa using writeAt_nil_getD n i v
  | cons a l ih =>
    cases n with
    | zero =>
      cases i with
      | zero => simp [writeAt]
      | succ i => simp [writeAt]
    | succ n =>
      cases i with
      | zero => simp [writeAt]
      | succ i =>
        simp only [writeAt, List.getD_cons_succ, ih n i]
        simp [Nat.succ_inj]

/-- 写的位置上就是新值。 -/
theorem writeAt_self (l : List ℕ) (n v : ℕ) :
    (writeAt l n v).getD n 0 = v := by
  rw [writeAt_getD]
  simp

/-- 其它位置逐字不变。 -/
theorem writeAt_ne (l : List ℕ) (n i v : ℕ) (h : i ≠ n) :
    (writeAt l n v).getD i 0 = l.getD i 0 := by
  rw [writeAt_getD]
  simp [h]

/-! ## 3. 单步 -/

/-- 按方向码落一步：`0` 左移（撞墙保持 0 并置标记）、`2` 右移、其它原地。 -/
def stepWith (c : SimCfg) (st' sym' dir : ℕ) : SimCfg :=
  let tape' := writeAt c.tape c.head sym'
  if dir = 0 then
    { tape := tape', head := c.head - 1, st := st', bump := c.bump || (c.head == 0) }
  else if dir = 2 then
    { tape := tape', head := c.head + 1, st := st', bump := c.bump }
  else
    { tape := tape', head := c.head, st := st', bump := c.bump }

theorem stepWith_tape (c : SimCfg) (st' sym' dir : ℕ) :
    (stepWith c st' sym' dir).tape = writeAt c.tape c.head sym' := by
  unfold stepWith
  by_cases h0 : dir = 0
  · simp [h0]
  · by_cases h2 : dir = 2 <;> simp [h0, h2]

theorem stepWith_st (c : SimCfg) (st' sym' dir : ℕ) :
    (stepWith c st' sym' dir).st = st' := by
  unfold stepWith
  by_cases h0 : dir = 0
  · simp [h0]
  · by_cases h2 : dir = 2 <;> simp [h0, h2]

/-- **单步**：查表；`none` ⇒ 停机（`none`），`some` ⇒ 写带 + 按方向移动 + 更新状态。 -/
def simStep (T : List TableEntry) (c : SimCfg) : Option SimCfg :=
  (lookup T c.st (readSym c)).map (fun p => stepWith c p.1 p.2.1 p.2.2)

theorem simStep_eq_none (T : List TableEntry) (c : SimCfg) :
    lookup T c.st (readSym c) = none → simStep T c = none := by
  intro h
  simp [simStep, h]

theorem simStep_eq_some (T : List TableEntry) (c : SimCfg)
    {st' sym' dir : ℕ}
    (h : lookup T c.st (readSym c) = some (st', sym', dir)) :
    simStep T c = some (stepWith c st' sym' dir) := by
  simp [simStep, h]

/-- **`none` 刻画**：单步停机 ⟺ 查表没有匹配。 -/
theorem simStep_none_iff (T : List TableEntry) (c : SimCfg) :
    simStep T c = none ↔ lookup T c.st (readSym c) = none := by
  cases h : lookup T c.st (readSym c) with
  | none => simp [simStep, h]
  | some p =>
    obtain ⟨st', sym', dir⟩ := p
    simp [simStep, h]

/-- **单步成功的形状**：查表命中，且带上只有 `head` 那一格变了。 -/
theorem simStep_some_tape (T : List TableEntry) (c c' : SimCfg)
    (h : simStep T c = some c') :
    ∃ st' sym' dir : ℕ,
      lookup T c.st (readSym c) = some (st', sym', dir) ∧
        c'.tape = writeAt c.tape c.head sym' ∧
        c'.tape.getD c.head 0 = sym' ∧
        (∀ i, i ≠ c.head → c'.tape.getD i 0 = c.tape.getD i 0) := by
  cases hl : lookup T c.st (readSym c) with
  | none => rw [simStep_eq_none T c hl] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨st', sym', dir⟩ := p
    rw [simStep_eq_some T c hl] at h
    have hc' : c' = stepWith c st' sym' dir := (Option.some.inj h).symm
    refine ⟨st', sym', dir, rfl, ?_, ?_, ?_⟩
    · rw [hc', stepWith_tape]
    · rw [hc', stepWith_tape]
      exact writeAt_self c.tape c.head sym'
    · intro i hi
      rw [hc', stepWith_tape]
      exact writeAt_ne c.tape c.head i sym' hi

/-! ## 4. 方向 / 撞墙规格 -/

/-- 左移：读头减一（0 保持 0），撞墙标记被置上。 -/
theorem simStep_left (T : List TableEntry) (c : SimCfg) {st' sym' : ℕ}
    (h : lookup T c.st (readSym c) = some (st', sym', 0)) :
    simStep T c = some
      { tape := writeAt c.tape c.head sym', head := c.head - 1, st := st',
        bump := c.bump || (c.head == 0) } := by
  rw [simStep_eq_some T c h]
  simp [stepWith]

/-- 左移在 0 位：读头保持 0，`bump` 必为 `true`。 -/
theorem simStep_left_wall (T : List TableEntry) (c : SimCfg) {st' sym' : ℕ}
    (hh : c.head = 0)
    (h : lookup T c.st (readSym c) = some (st', sym', 0)) :
    ∃ c', simStep T c = some c' ∧ c'.head = 0 ∧ c'.bump = true := by
  refine ⟨_, simStep_left T c h, ?_, ?_⟩
  · simp [hh]
  · simp [hh]

/-- 右移：读头加一（越界读按 0 补，见 `readSym`）。 -/
theorem simStep_right (T : List TableEntry) (c : SimCfg) {st' sym' : ℕ}
    (h : lookup T c.st (readSym c) = some (st', sym', 2)) :
    simStep T c = some
      { tape := writeAt c.tape c.head sym', head := c.head + 1, st := st',
        bump := c.bump } := by
  rw [simStep_eq_some T c h]
  simp [stepWith]

/-- 非 0/2 方向码：原地不动，状态照更新。 -/
theorem simStep_stay (T : List TableEntry) (c : SimCfg) {st' sym' dir : ℕ}
    (h : lookup T c.st (readSym c) = some (st', sym', dir))
    (h0 : dir ≠ 0) (h2 : dir ≠ 2) :
    simStep T c = some
      { tape := writeAt c.tape c.head sym', head := c.head, st := st',
        bump := c.bump } := by
  rw [simStep_eq_some T c h]
  simp [stepWith, h0, h2]

/-- 命中目标状态一定更新为表项的目标状态。 -/
theorem simStep_st (T : List TableEntry) (c c' : SimCfg)
    (h : simStep T c = some c') :
    ∃ st' sym' dir : ℕ, lookup T c.st (readSym c) = some (st', sym', dir) ∧ c'.st = st' := by
  cases hl : lookup T c.st (readSym c) with
  | none => rw [simStep_eq_none T c hl] at h; exact absurd h (by simp)
  | some p =>
    obtain ⟨st', sym', dir⟩ := p
    rw [simStep_eq_some T c hl] at h
    have hc' : c' = stepWith c st' sym' dir := (Option.some.inj h).symm
    refine ⟨st', sym', dir, rfl, ?_⟩
    rw [hc', stepWith_st]

/-! ## 5. 确定性：无重复键 ⇒ 与表顺序无关 -/

/-- 无重复键时，`Perm` 变形不改变查表结果。 -/
theorem lookup_perm {T T' : List TableEntry} (hnd : NoDupKeys T) (hp : T.Perm T')
    (st sym : ℕ) : lookup T st sym = lookup T' st sym := by
  cases h : lookup T st sym with
  | none =>
    have hall : ∀ e ∈ T, ¬ hit e st sym := (lookup_none_iff T st sym).mp h
    have hall' : ∀ e ∈ T', ¬ hit e st sym :=
      fun e he => hall e (hp.mem_iff.mpr he)
    have h' : lookup T' st sym = none := (lookup_none_iff T' st sym).mpr hall'
    rw [h']
  | some r =>
    obtain ⟨e, he, hme, hte⟩ := lookup_some_mem h
    cases h' : lookup T' st sym with
    | none =>
      have hno : ∀ e' ∈ T', ¬ hit e' st sym := (lookup_none_iff T' st sym).mp h'
      exact absurd hme (hno e (hp.mem_iff.mp he))
    | some r' =>
      obtain ⟨e', he', hme', hte'⟩ := lookup_some_mem h'
      have he'T : e' ∈ T := hp.mem_iff.mpr he'
      have htr : target e' = r := lookup_det_result hnd h e' he'T hme'
      rw [← hte', htr]

/-- **确定性**：`NoDupKeys T` 时单步结果与表的顺序（`Perm`）无关。 -/
theorem simStep_det {T T' : List TableEntry} (hnd : NoDupKeys T) (hp : T.Perm T')
    (c : SimCfg) : simStep T c = simStep T' c := by
  simp only [simStep]
  rw [lookup_perm hnd hp]

/-! ## 6. 多步迭代 -/

/-- n 步迭代；任何一步停机即整体停机（`Option` 短路）。 -/
def simRun (T : List TableEntry) : ℕ → SimCfg → Option SimCfg
  | 0, c => some c
  | n + 1, c => (simStep T c).bind (simRun T n)

theorem simRun_zero (T : List TableEntry) (c : SimCfg) :
    simRun T 0 c = some c := rfl

theorem simRun_succ (T : List TableEntry) (n : ℕ) (c : SimCfg) :
    simRun T (n + 1) c = (simStep T c).bind (simRun T n) := rfl

theorem simRun_one (T : List TableEntry) (c : SimCfg) :
    simRun T 1 c = simStep T c := by
  simp [simRun_succ, simRun]

/-- **串联律**（短路版）：跑 `t+s` 步 = 先跑 `t` 步再跑 `s` 步。 -/
theorem simRun_add (T : List TableEntry) (t s : ℕ) (c : SimCfg) :
    simRun T (t + s) c = (simRun T t c).bind (simRun T s) := by
  induction t generalizing c with
  | zero => simp [simRun]
  | succ t ih =>
    have hs : t + 1 + s = (t + s) + 1 := by omega
    rw [hs]
    simp only [simRun]
    have hfun : simRun T (t + s) = fun a => (simRun T t a).bind (simRun T s) := by
      funext a
      exact ih a
    rw [hfun, Option.bind_assoc]

/-- 串联律的展开写法（先 `simRun t`，成功再 `simRun s`）。 -/
theorem simRun_add' (T : List TableEntry) (t s : ℕ) (c : SimCfg) :
    simRun T (t + s) c =
      match simRun T t c with
      | none => none
      | some c' => simRun T s c' := by
  rw [simRun_add]
  cases simRun T t c with
  | none => rfl
  | some c' => rfl

/-! ## 7. 小例子（可计算检查） -/

/-- 例：状态 0 读 0，写 1、右移、去状态 1。 -/
example : simStep [(0, 0, 1, 1, 2)] { tape := [0], head := 0, st := 0 } =
    some { tape := [1], head := 1, st := 1 } := by decide

/-- 例：左移在 0 位撞墙，`bump` 记录。 -/
example : simStep [(0, 0, 1, 0, 0)] { tape := [], head := 0, st := 0 } =
    some { tape := [0], head := 0, st := 1, bump := true } := by decide

/-- 例：查不到 ⇒ 停机。 -/
example : simStep [] { tape := [0], head := 0, st := 0 } = none := by decide

/-- 例：写越界补 0。 -/
example : writeAt [1] 3 7 = [1, 0, 0, 7] := by decide

/-- 例：两步迭代。 -/
example : simRun [(0, 0, 1, 1, 2), (1, 0, 2, 0, 2)] 2 { tape := [0], head := 0, st := 0 } =
    some { tape := [1, 0], head := 2, st := 2 } := by decide

end SimStep
end PvsNP

#print axioms PvsNP.SimStep.writeAt_getD
#print axioms PvsNP.SimStep.simStep_none_iff
#print axioms PvsNP.SimStep.simStep_some_tape
#print axioms PvsNP.SimStep.lookup_perm
#print axioms PvsNP.SimStep.simStep_det
#print axioms PvsNP.SimStep.simRun_add
