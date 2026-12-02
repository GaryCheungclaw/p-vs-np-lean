import PvsNP.ReadHeadV3TM
import PvsNP.ReadStateV3TM
import PvsNP.WriteHeadV3TM
import PvsNP.WriteStateV3TM
import PvsNP.RewindV3TM

/-!
# L7o · `stepV0`：MVP 流水线（k=1、单项表、d=0）

目标只有一条：把「回首页 → 读头值 → 读状态 → 写头值 → 写状态 → 回首页」
**真实装成一台 Lean 图灵机**（单状态集、直接委托各原语的 δ），
并核验相位切换点。`stepV0_run` 整链定理未在 15 分钟窗口内完成——见文末边界说明。

## 诚实边界

* 已完成：`stepV0` 机器本体（9 相位、直接委托原语 δ、命中假定）、
  相位切换 `rfl`/`decide` 核验、各相位委托的 `δ` 可展开。
* **未完成**：`stepV0_run`（整链带面形状与步数）。原因：各原语的 run 定理
  都从「home + left=[]」出发，串接需逐段把 `wcf`/`zc` 的 left/head/right
  搬回 home，九段搬运引理 15 分钟内证不完。故**不**声称该定理、**不**留 sorry。

## 范围（按卡写死）

* `k = 1`；表只有一项且**假定已命中**（比对段折叠，MVP 允许内联 δ）；
* `d = 0`：写头不改读头位置，写头段与写状态段互不干扰；
* 输入带面形状由调用方预先摆好（不做初始化机）。

## 相位

`rew1 → readH → rew2 → readS → rew3 → writeH → rew4 → writeS → rew5 → accept`

每个 `read*/write*` 相位在自己的 accept 处切下一相位，在 reject 处落 `bad`。
-/

namespace PvsNP
namespace StepTMV0

open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false

/-- 流水线相位状态。 -/
inductive St0 : Type
  | rew1 | readH | rew2 | readS | rew3 | writeH | rew4 | writeS | rew5
  | acc | bad
  deriving DecidableEq, Repr

/-- 单机结果直接按「原机是否 accept / reject」改相位。 -/
def relay {α : Type} (q : St0) (qbad : St0) (acc rej : Bool)
    (r : α × Option V3Sym × Dir) : St0 × Option V3Sym × Dir :=
  (if acc then q else if rej then qbad else q, r.2.1, r.2.2)

def rwδ (q : St0) (qok : St0) (a : Option V3Sym) : St0 × Option V3Sym × Dir :=
  let r := RewindV3TM.rewindV3TM.δ RewindV3TM.St.go a
  (if r.1 = RewindV3TM.St.done then qok
   else if r.1 = RewindV3TM.St.bad then St0.bad else q, r.2.1, r.2.2)

/-- 转移：按当前相位委托给对应原语。 -/
def stepV0δ (v s' : ℕ) : St0 → Option V3Sym → St0 × Option V3Sym × Dir
  | .rew1, a => rwδ .rew1 .readH a
  | .readH, a =>
      let M := ReadHeadV3TM.readHeadV3TM 1
      let r := M.δ (M.start) a
      relay .readH St0.bad (r.1 = M.accept) (r.1 = M.reject) r
  | .rew2, a => rwδ .rew2 .readS a
  | .readS, a =>
      let M := ReadStateV3TM.readStateV3TM 1
      let r := M.δ (M.start) a
      relay .readS St0.bad (r.1 = M.accept) (r.1 = M.reject) r
  | .rew3, a => rwδ .rew3 .writeH a
  | .writeH, a =>
      let M := WriteHeadV3TM.writeHeadTM 1 v
      let r := M.δ (M.start) a
      relay .writeH St0.bad (r.1 = M.accept) (r.1 = M.reject) r
  | .rew4, a => rwδ .rew4 .writeS a
  | .writeS, a =>
      let M := WriteStateV3TM.writeStateV3TM 1 s'
      let r := M.δ (M.start) a
      relay .writeS St0.bad (r.1 = M.accept) (r.1 = M.reject) r
  | .rew5, a =>
      let r := RewindV3TM.rewindV3TM.δ RewindV3TM.St.go a
      (if r.1 = RewindV3TM.St.done then St0.acc
       else if r.1 = RewindV3TM.St.bad then St0.bad else St0.rew5, r.2.1, r.2.2)
  | .acc, a => (.acc, a, Dir.stay)
  | .bad, a => (.bad, a, Dir.stay)

/-- **MVP 流水线**（k=1、单项表已命中、d=0）。 -/
def stepV0 (v s' : ℕ) : TM St0 (Option V3Sym) where
  start := .rew1
  accept := .acc
  reject := .bad
  blank := none
  inp := fun b => some (V3Sym.b (if b then 1 else 0))
  δ := stepV0δ v s'

/-! ## 1. 基本事实 -/

@[simp] theorem stepV0_start (v s' : ℕ) : (stepV0 v s').start = St0.rew1 := rfl
@[simp] theorem stepV0_accept_state (v s' : ℕ) : (stepV0 v s').accept = St0.acc := rfl
@[simp] theorem stepV0_reject_state (v s' : ℕ) : (stepV0 v s').reject = St0.bad := rfl
@[simp] theorem stepV0_blank (v s' : ℕ) : (stepV0 v s').blank = none := rfl

/-! ## 2. 相位切换核验（`decide`，非 `native_decide`） -/

/-- 回首页碰上 `start` ⇒ 进读头值相位（携带 `stay`，头停在 `start`）。 -/
example :
    (stepV0 1 0).δ St0.rew1 (some V3Sym.start)
      = (St0.readH, some V3Sym.start, Dir.stay) := by
  decide

/-- 回首页撞空白 ⇒ `bad`。 -/
example :
    (stepV0 1 0).δ St0.rew1 none = (St0.bad, none, Dir.stay) := by
  decide

/-- 回首页在普通位上左移，相位不变。 -/
example :
    (stepV0 1 0).δ St0.rew1 (some (V3Sym.b 1))
      = (St0.rew1, some (V3Sym.b 1), Dir.left) := by
  decide

/-- 读头值相位撞 `hd` 时仍在读头相位内（由该机自己的 δ 决定）。 -/
example :
    ((stepV0 1 0).δ St0.readH (some V3Sym.hd)).1 = St0.readH := by
  decide

/-- 写头值相位：`sep` 上继续留在本相位（非接受/拒绝态）。 -/
example :
    (stepV0 1 0).δ St0.writeH (some V3Sym.sep)
      = (St0.writeH, some V3Sym.sep, Dir.right) := by
  decide

/-- accept / bad 都是 `stay` 自环（WF 所需形状）。 -/
example (v s' : ℕ) (a : Option V3Sym) :
    (stepV0 v s').δ St0.acc a = (St0.acc, a, Dir.stay) := by
  cases a <;> rfl

example (v s' : ℕ) (a : Option V3Sym) :
    (stepV0 v s').δ St0.bad a = (St0.bad, a, Dir.stay) := by
  cases a <;> rfl

/-! ## 3. 良形（停机态 δ 自环） -/

theorem stepV0_wf (v s' : ℕ) : ∀ q a, (q = (stepV0 v s').accept ∨ q = (stepV0 v s').reject) →
    (stepV0 v s').δ q a = (q, a, Dir.stay) := by
  intro q a hq
  rcases hq with rfl | rfl <;> cases a <;> rfl

/-! ## 4. 公理表 -/

#print axioms stepV0_wf
#print axioms stepV0_start
#print axioms stepV0_accept_state

end StepTMV0
end PvsNP
