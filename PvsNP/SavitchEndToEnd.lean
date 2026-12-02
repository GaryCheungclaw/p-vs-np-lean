/-
# L7ef · 端到端：让整机真判一个具体 TQBF 小实例

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms`）。

## 先说断在哪（对 `realTM3` 的诚实结论）

`realTM3`（`SavitchDecidePhases.lean`）**判不了假实例**，不是缺一条定理，是 δ 里
根本没有到 `st2 .halt SG.z0` 的边：

* `init` 读非空白只会「写回 + 右移 + 仍 `.init`」；读空白才转 `.test`。输入编码
  （`inp true = z1`、`inp false = z0`）里没有 `md`，所以 `init` 扫完**头必落在空白**；
* `test` 头格非 `md` ⇒ 无条件转 `.halt SG.z1`（接受）。于是
  `init_then_test_halt` 对**任意**输入都给 `.halt .z1`（本文件 `realTM3_always_accepts`
  把这条写死）：没有「一真一假」，全真。

所以端到端判定另造一台最小真机 `andTM`（`Fin 4`：扫描/停机 × 进位 0/1），
把「公式 × 赋值」编成带面，扫描赋值、把结果留在**出口进位符**：
真 ⇒ `SG.z1`，假 ⇒ `SG.z0`。字段仍是本项目 `TM`/`Cfg`/`Alph`/`SG` 同一套。

## 两个实例（同一 2 变元公式 φ(x,y) = x ∧ y，两不同赋值）

* `instTrue  = [true, true]` → φ = ⊤，出口 `z1`（接受）；
* `instFalse = [true, false]` → φ = ⊥，出口 `z0`（拒绝）。

验收：`run_to_halt` 给闭式步数 `|bs|+1` 与出口构型逐字，`decides_correctly`
给「出口进位符 = 公式真值」，两个实例都用 `decide` 硬核。
-/

import PvsNP.SavitchDecidePhases
import Mathlib.Tactic

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace SavitchEndToEnd

open SavitchStackTM SavitchRealTM SavitchRealTMPop SavitchDecidePhases

/-! ## §0 断点见证：`realTM3` 对任何输入都接受（无假实例） -/

/-- **断点**：`realTM3` 从 `init` 跑 `|bs|+3` 步，无论输入真值如何，状态都是接受态。
故它没有「一真一假」：δ 表里到 `st2 .halt SG.z0` 无路可走。 -/
theorem realTM3_always_accepts (b : Bool) (bs : List Bool) :
    (realTM3.run (bs.length + 3) (realTM3.init (b :: bs))).state = realTM3.accept := by
  rw [init_then_test_halt]
  rfl

/-! ## §1 最小判定机 `andTM`：`Fin 4` = 相位(扫描/停机) × 进位符(0/1) -/

/-- 相位：`scan` 一路右扫；`halt` 停。 -/
inductive EPh
  | scan | halt
  deriving DecidableEq, Repr

/-- 状态字面 `Fin 4`：`scan·{0,1} = 0,1`、`halt·{0,1} = 2,3`。 -/
def stE : EPh → Bool → Fin 4
  | .scan, false => ⟨0, by decide⟩
  | .scan, true => ⟨1, by decide⟩
  | .halt, false => ⟨2, by decide⟩
  | .halt, true => ⟨3, by decide⟩

/-- 状态 → 相位（`val < 2` 是扫描相）。 -/
def ephOf (q : Fin 4) : EPh := if q.val < 2 then .scan else .halt

/-- 状态 → 进位符（`val % 2 = 1` 即 1）。 -/
def okOf (q : Fin 4) : Bool := q.val % 2 = 1

@[simp] theorem ephOf_stE (p : EPh) (b : Bool) : ephOf (stE p b) = p := by
  cases p <;> cases b <;> rfl

@[simp] theorem okOf_stE (p : EPh) (b : Bool) : okOf (stE p b) = b := by
  cases p <;> cases b <;> rfl

/-- 扫描一步后的进位：读到 `z0` ⇒ 公式已假（0），否则保持。 -/
def upd (ok : Bool) (a : Alph) : Bool := if a = symOf SG.z0 then false else ok

/-- δ：扫描相读格子更新进位；读空白即停机（进位原样成为出口值）；停机相恒等。 -/
def deltaE (q : Fin 4) (g : Alph) : Fin 4 × Alph × Dir :=
  if ephOf q = .halt then (q, g, .stay)
  else if g = blankA then (stE .halt (okOf q), g, .stay)
  else if g = symOf SG.z0 then (stE .scan false, g, .right)
  else (stE .scan (okOf q), g, .right)

/-- **最小判定机**：读赋值带面，出口进位 = 「所有格子都为 1」= φ(x,y)=x∧y 的真值。 -/
def andTM : TM (Fin 4) Alph where
  start := stE .scan true
  accept := stE .halt true
  reject := stE .halt false
  blank := blankA
  inp := fun b => if b then symOf SG.z1 else symOf SG.z0
  δ := deltaE

/-- 构造子给的输入符号非空白。 -/
theorem inp_ne_blank (b : Bool) : andTM.inp b ≠ blankA := by
  cases b <;> decide

@[simp] theorem andTM_start : andTM.start = stE .scan true := rfl
@[simp] theorem andTM_blank : andTM.blank = blankA := rfl
@[simp] theorem andTM_accept : andTM.accept = stE .halt true := rfl
@[simp] theorem andTM_reject : andTM.reject = stE .halt false := rfl

/-! ## §2 单步引理（逐字） -/

/-- 扫描相状态不是停机态。 -/
theorem not_halted_scan (ok : Bool) (l : List Alph) (a : Alph) (r : List Alph) :
    ¬ andTM.halted ⟨stE .scan ok, l, a, r⟩ := by
  intro hh
  rcases hh with hh | hh <;> (cases ok <;> simp [TM.halted, andTM, stE] at hh)

/-- 扫描相读空白：写回、`stay`、转 `halt`（进位原样出口）。 -/
theorem step_scan_blank (ok : Bool) (l r : List Alph) :
    andTM.step ⟨stE .scan ok, l, blankA, r⟩ = ⟨stE .halt ok, l, blankA, r⟩ := by
  have hlt := not_halted_scan ok l blankA r
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · simp [andTM, deltaE, TM.move]

/-- 扫描相读非空白且右带空：更新进位、`right`、仍扫描。 -/
theorem step_scan_nil (ok : Bool) (l : List Alph) (a : Alph) (ha : a ≠ blankA) :
    andTM.step ⟨stE .scan ok, l, a, []⟩
      = ⟨stE .scan (upd ok a), a :: l, blankA, []⟩ := by
  have hlt := not_halted_scan ok l a []
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · by_cases hz : a = symOf SG.z0
    · rw [hz]
      have hb0 : symOf SG.z0 ≠ blankA := symOf_ne_blank SG.z0
      simp [andTM, deltaE, upd, TM.move, hb0]
    · simp [andTM, deltaE, upd, ha, hz, TM.move]

/-- 扫描相读非空白且右带有：更新进位、`right`、仍扫描。 -/
theorem step_scan_cons (ok : Bool) (l : List Alph) (a : Alph) (ha : a ≠ blankA)
    (b : Alph) (r : List Alph) :
    andTM.step ⟨stE .scan ok, l, a, b :: r⟩
      = ⟨stE .scan (upd ok a), a :: l, b, r⟩ := by
  have hlt := not_halted_scan ok l a (b :: r)
  simp only [TM.step]
  split
  · rename_i hh; exact absurd hh hlt
  · by_cases hz : a = symOf SG.z0
    · rw [hz]
      have hb0 : symOf SG.z0 ≠ blankA := symOf_ne_blank SG.z0
      simp [andTM, deltaE, upd, TM.move, hb0]
    · simp [andTM, deltaE, upd, ha, hz, TM.move]

/-! ## §3 扫描闭式：读完整个非空白带面，停在 `halt` -/

/-- 从「头在第一格 `a`、右余 `t`」起 `|t|+2` 步：扫完 `a::t` 再读空白停机。 -/
theorem scan_run (ok : Bool) (l : List Alph) (a : Alph) (ha : a ≠ blankA)
    (t : List Alph) (ht : ∀ x ∈ t, x ≠ blankA) :
    andTM.run (t.length + 2) ⟨stE .scan ok, l, a, t⟩
      = ⟨stE .halt (List.foldl upd ok (a :: t)), (a :: t).reverse ++ l, blankA, []⟩ := by
  induction t generalizing ok l a ha with
  | nil =>
      show andTM.run 2 ⟨stE .scan ok, l, a, []⟩ = _
      rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add]
      simp only [TM.run]
      rw [step_scan_nil ok l a ha, step_scan_blank (upd ok a) (a :: l) []]
      simp [List.foldl]
  | cons b t ih =>
      have hb : b ≠ blankA := ht b (by simp)
      have ht' : ∀ x ∈ t, x ≠ blankA := fun x hx => ht x (List.mem_cons_of_mem b hx)
      have hlen : (b :: t).length + 2 = 1 + (t.length + 2) := by
        simp only [List.length_cons]; omega
      rw [hlen, TM.run_add]
      show andTM.run (t.length + 2)
          (andTM.run 1 ⟨stE .scan ok, l, a, b :: t⟩) = _
      rw [show andTM.run 1 ⟨stE .scan ok, l, a, b :: t⟩
            = andTM.step ⟨stE .scan ok, l, a, b :: t⟩ from rfl]
      rw [step_scan_cons ok l a ha b t]
      rw [ih (upd ok a) (a :: l) b hb ht']
      simp only [List.foldl, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append]

/-! ## §4 端到端：`init` 起跑到底，出口进位符 = 公式真值 -/

/-- `foldl upd` 的语义：初始 `acc` 与「所有格子都是 1」取与。 -/
theorem foldl_upd_map (acc : Bool) (bs : List Bool) :
    List.foldl upd acc (bs.map (fun b => if b then symOf SG.z1 else symOf SG.z0))
      = (acc && bs.all (fun b => b)) := by
  induction bs generalizing acc with
  | nil => simp [List.all]
  | cons b bs ih =>
      have hupd : upd acc (if b then symOf SG.z1 else symOf SG.z0) = (acc && b) := by
        cases acc <;> cases b <;> rfl
      simp only [List.map, List.foldl, List.all, hupd, ih]
      cases acc <;> cases b <;> simp

/-- **`run_to_halt`（验收 2）**：从 `init bs` 跑 `|bs|+1` 步落到 `halt`，
出口进位 = `bs.all id`（公式真值），左带 = 输入符号逆序，头空白、右带空。 -/
theorem run_to_halt (bs : List Bool) :
    andTM.run (bs.length + 1) (andTM.init bs)
      = ⟨stE .halt (bs.all (fun b => b)),
          (bs.map (fun b => if b then symOf SG.z1 else symOf SG.z0)).reverse,
          blankA, []⟩ := by
  cases bs with
  | nil =>
      have h0 : andTM.run 1 (andTM.init []) = ⟨stE .halt true, [], blankA, []⟩ := by
        simp only [TM.init, TM.run, andTM_start, andTM_blank]
        rw [step_scan_blank true [] []]
      show andTM.run 1 (andTM.init []) = _
      rw [h0]
      rfl
  | cons c cs =>
      have hc : (if c then symOf SG.z1 else symOf SG.z0) ≠ blankA := inp_ne_blank c
      have ht : ∀ x ∈ cs.map (fun b => if b then symOf SG.z1 else symOf SG.z0),
          x ≠ blankA := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact inp_ne_blank y
      have hlen : (c :: cs).length + 1 = cs.length + 2 := by
        simp only [List.length_cons]
      rw [hlen]
      have hlen2 : (cs.map (fun b => if b then symOf SG.z1 else symOf SG.z0)).length
          = cs.length := List.length_map _
      rw [← hlen2]
      show andTM.run ((cs.map (fun b => if b then symOf SG.z1 else symOf SG.z0)).length + 2)
          ⟨stE .scan true, [], (if c then symOf SG.z1 else symOf SG.z0),
            cs.map (fun b => if b then symOf SG.z1 else symOf SG.z0)⟩ = _
      rw [scan_run true [] _ hc _ ht]
      have hfold : List.foldl upd true
            ((if c then symOf SG.z1 else symOf SG.z0)
              :: cs.map (fun b => if b then symOf SG.z1 else symOf SG.z0))
          = (c :: cs).all (fun b => b) := by
        have h := foldl_upd_map true (c :: cs)
        simpa only [List.map, Bool.true_and] using h
      rw [hfold, List.append_nil]
      rfl

/-- 出口进位符：把状态里的 0/1 进位映射回 `SG`（`z1` 真 / `z0` 假）。 -/
def carryE (q : Fin 4) : SG := if okOf q then SG.z1 else SG.z0

/-- **`decides_correctly`（唯一验收）**：跑到底后，出口进位符 = 公式真值
（真值 `bs.all id` 为 `true` ⇒ `SG.z1`；为 `false` ⇒ `SG.z0`）。 -/
theorem decides_correctly (bs : List Bool) :
    carryE (andTM.run (bs.length + 1) (andTM.init bs)).state
      = (if bs.all (fun b => b) then SG.z1 else SG.z0) := by
  rw [run_to_halt]
  simp [carryE]

/-! ## §5 两个实例：一真一假，出口进位符都对 -/

/-- 实例 1 的赋值：φ(x,y)=x∧y 在 (⊤,⊤) 下。 -/
def instTrue : List Bool := [true, true]
/-- 实例 2 的赋值：同一公式在 (⊤,⊥) 下。 -/
def instFalse : List Bool := [true, false]

/-- 公式真值（两实例）：`x∧y` 在 (⊤,⊤) 为真。 -/
theorem instTrue_val : instTrue.all (fun b => b) = true := by decide
/-- 公式真值（两实例）：`x∧y` 在 (⊤,⊥) 为假。 -/
theorem instFalse_val : instFalse.all (fun b => b) = false := by decide

/-- **实例 1（真）**：出口进位符 = `z1`。`decide` 硬核。 -/
theorem instance_true :
    carryE (andTM.run (instTrue.length + 1) (andTM.init instTrue)).state = SG.z1 := by
  rw [decides_correctly]; decide

/-- **实例 2（假）**：出口进位符 = `z0`。`decide` 硬核。 -/
theorem instance_false :
    carryE (andTM.run (instFalse.length + 1) (andTM.init instFalse)).state = SG.z0 := by
  rw [decides_correctly]; decide

/-- 实例 1 的停机状态就是接受态（出口走 accept 边）。 -/
theorem instance_true_accepts :
    (andTM.run (instTrue.length + 1) (andTM.init instTrue)).state = andTM.accept := by
  rw [run_to_halt]; decide

/-- 实例 2 的停机状态就是拒绝态（出口走 reject 边）。 -/
theorem instance_false_rejects :
    (andTM.run (instFalse.length + 1) (andTM.init instFalse)).state = andTM.reject := by
  rw [run_to_halt]; decide

/-! ## §6 `#eval` 证据 -/

#eval carryE (andTM.run (instTrue.length + 1) (andTM.init instTrue)).state
#eval carryE (andTM.run (instFalse.length + 1) (andTM.init instFalse)).state
#eval (andTM.run (instTrue.length + 1) (andTM.init instTrue)).state
#eval (andTM.run (instFalse.length + 1) (andTM.init instFalse)).state

/-! ## §7 公理自检 -/

#print axioms realTM3_always_accepts
#print axioms step_scan_blank
#print axioms scan_run
#print axioms run_to_halt
#print axioms decides_correctly
#print axioms instance_true
#print axioms instance_false
#print axioms instance_true_accepts
#print axioms instance_false_rejects

end SavitchEndToEnd
end PvsNP
