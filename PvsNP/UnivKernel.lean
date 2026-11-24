import PvsNP.SpaceSim

/-!
# 表驱动单步语义（解释器的语义内核）

任何「按表跑机器」的解释器，语义上都只是在执行

`stepData d c`：查表 `d.δ` 得到 `(下一状态, 写出符号, 方向)`，再搬读写头。

这个文件把这件事抽象出来并证明它与真实机器**逐步一致**：

* `stepData` / `runData`：纯数据版的单步与多步
* `stepData_toData`：`stepData M.toData c = M.step c`
* `runData_toData`：`runData M.toData n c = M.run n c`
* `haltedData_toData` / `acceptData_toData`：停机与接受判定一致

有了它，后面无论走「编号解表」（任务 A）还是「表随查询走」（任务 B），
只要证明**物理机器实现了 `stepData`**，就直接得到模拟正确性，不必再纠缠语义。

判据：零报错、无 sorryAx。
-/

namespace PvsNP

variable {k m : ℕ}

/-- 数据版的停机判定（照 `TM.toData` 的字段顺序取接受/拒绝状态）。 -/
def haltedData (d : TMData k m) (c : Cfg (Fin k) (Fin m)) : Prop :=
  c.state = d.2.1 ∨ c.state = d.2.2.1

instance (d : TMData k m) (c : Cfg (Fin k) (Fin m)) : Decidable (haltedData d c) := by
  unfold haltedData; infer_instance

/-- 数据版的搬头（与 `TM.move` 完全同构，只是字母表与状态类型写成 `Fin k`/`Fin m`）。 -/
def moveData (blank : Fin m) (s : Fin k) (l : List (Fin m)) (a : Fin m) (r : List (Fin m)) :
    Dir → Cfg (Fin k) (Fin m)
  | .stay => ⟨s, l, a, r⟩
  | .left => match l with
    | [] => ⟨s, [], blank, a :: r⟩
    | b :: l' => ⟨s, l', b, a :: r⟩
  | .right => match r with
    | [] => ⟨s, a :: l, blank, []⟩
    | b :: r' => ⟨s, a :: l, b, r'⟩

/-- **表驱动单步**：查 `d` 的表，写符号，搬头。 -/
def stepData (d : TMData k m) (c : Cfg (Fin k) (Fin m)) : Cfg (Fin k) (Fin m) :=
  if haltedData d c then c
  else
    let e := d.2.2.2.2.2 c.state c.head
    moveData d.2.2.2.1 e.1 c.left e.2.1 c.right e.2.2

/-- **表驱动多步**。 -/
def runData (d : TMData k m) : ℕ → Cfg (Fin k) (Fin m) → Cfg (Fin k) (Fin m)
  | 0, c => c
  | n + 1, c => runData d n (stepData d c)

/-- `moveData` 就是 `TM.move`。 -/
theorem moveData_move (M : TM (Fin k) (Fin m)) (s : Fin k) (l : List (Fin m)) (a : Fin m)
    (r : List (Fin m)) (d : Dir) : moveData M.blank s l a r d = M.move s l a r d := by
  cases d with
  | stay => rfl
  | left => cases l with
    | nil => rfl
    | cons b l' => rfl
  | right => cases r with
    | nil => rfl
    | cons b r' => rfl

/-- 表驱动与真机**逐步一致**。 -/
theorem stepData_toData (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    stepData M.toData c = M.step c := by
  by_cases h : c.state = M.accept ∨ c.state = M.reject
  · simp [stepData, haltedData, TM.step, TM.halted, TM.toData, h]
  · simp [stepData, haltedData, TM.step, TM.halted, TM.toData, h, moveData_move]

/-- 表驱动与真机**轨迹一致**。 -/
theorem runData_toData (M : TM (Fin k) (Fin m)) :
    ∀ (n : ℕ) (c : Cfg (Fin k) (Fin m)), runData M.toData n c = M.run n c
  | 0, c => rfl
  | n + 1, c => by
    show runData M.toData n (stepData M.toData c) = M.run (n + 1) c
    rw [stepData_toData, runData_toData M n]
    rfl

/-- 停机判定一致。 -/
theorem haltedData_toData (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    haltedData M.toData c ↔ M.halted c := by
  unfold haltedData TM.halted TM.toData
  simp only

/-- 接受判定一致（用来对接 `acceptsInSpaceBound`）。 -/
theorem acceptData_toData (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    c.state = M.toData.2.1 ↔ c.state = M.accept := by
  simp [TM.toData]

end PvsNP

#print axioms PvsNP.stepData_toData
#print axioms PvsNP.runData_toData
#print axioms PvsNP.haltedData_toData
