/-
# S2-N73 · 把 `simStep` 编译成仓库里一等的 `TM`

详见 `CARD_S2-N73_模拟机编译成TM.md`。`UniversalSpaceSim.lean`（`62f8a74`）交付的
`simStep : SimCfg → SimCfg` 是**数学函数**，不是仓库的 `TM (Q Γ)`。本文件把它编译成
真正的有限状态单带图灵机：

| 段 | 内容 | 状态 |
|---|---|---|
| §1 | 状态设计：`stateCount k m` 显式写出并证有限 | ✅ |
| §2 | `transTable`：由机器编码 `c.rules` 造转移表 + `compile` | ✅ |
| §3 | **编译正确** `compile_step`：编译机的步 = `simStep`（投影意义） | ✅ |
| §4 | 空间 `compile_space`：编译不吃额外带子（单步 `+1`） | ✅ |

**状态设计的关键事实（很重要）**：`simStep` 是**一步到位**的函数——它从
`SimCfg` 的完整带子（`left / head / right`）和编码里的规则表 `c.rules` 直接算出下一配置，
不做「先走到某处读符号、再回来写」的多相搬运。所以：

* 被模拟状态 → 存在有限控制里：`k` 个；
* 当前读到的符号 → 它就在带子 `head` 位置，**直接读，不需要存进状态**；
* 规则表 → 全部烘焙进转移函数 `transTable`（有限对象）；
* 没有「走到哪一相」这回事（一步就走完）。

因此 `stateCount k m = k`（与 `m` 无关，也没有 `k*m` 或相位因子）。这不是偷懒，
而是 `simStep` 这个 API 的性质决定的；卡片里 `k*m*相位` 的估计对应的是需要多相搬运的
*逐符号*通用机，与本文件模拟的「一步重写」对象不是同一个东西。

**类型适配**：卡片的语句 `(compile c).step cfg = c.simStep cfg` 两侧类型不同
（仓库 `TM.step` 吃 `Cfg Q Γ`，`simStep` 吃 `SimCfg`）。故 §3 取**投影形式**
`project (simStep cfg) = (compile c).step (project cfg)`——这正是「compile 后的机器跑出来的
东西和 simStep 一模一样」的精确含义（`project` 是 `UniversalSpaceSim` 里已交付的规范嵌入）。
-/

import PvsNP.UniversalSpaceSim

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open PvsNP PvsNP.UniversalSpaceSim
open PvsNP.UniversalSpaceSim.MachineCode (dirOf)

namespace PvsNP
namespace UnivSimTM

/-! ## §1 状态设计 -/

/-- 状态数：只需记住被模拟机器的状态（`k` 个）。

读到的符号直接在带子上，规则表烘焙进有限控制，`simStep` 一步到位，
故不需要 `m` 因子、也没有额外相位。显式表达式：`stateCount k m = k`。 -/
def stateCount (k m : ℕ) : ℕ := k

/-- 字母表大小（符号存 `Fin (alphaCount m)`，恰是被模拟字母表）。 -/
def alphaCount (m : ℕ) : ℕ := m

/-- `stateCount` 的显式值（抄一遍）：`stateCount k m = k`。 -/
theorem stateCount_def (k m : ℕ) : stateCount k m = k := rfl

/-- 非空机器的状态数 > 0。 -/
theorem stateCount_pos {k m : ℕ} (hk : 0 < k) : 0 < stateCount k m := hk

/-- 状态集有限：`Fin (stateCount k m)` 是有限类型。 -/
theorem stateCount_finite (k m : ℕ) : Finite (Fin (stateCount k m)) := inferInstance

/-- 状态集的基数就是 `stateCount k m`。 -/
theorem stateCount_card (k m : ℕ) : Fintype.card (Fin (stateCount k m)) = stateCount k m :=
  Fintype.card_fin _

/-- 字母表非空。 -/
theorem alphaCount_pos {m : ℕ} (hm : 0 < m) : 0 < alphaCount m := hm

/-! ## §2 转移表与 `compile` -/

/-- **编译出的 `TM`**：状态集 `Fin c.k`、字母表 `Fin c.m`。

转移函数逐字照 `UniversalSpaceSim.mkTM` 的 `δ`（查 `c.rules`、越界取模），
故与之定义相等（见 `compile_eq_mkTM`）。 -/
def compile (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m) : TM (Fin c.k) (Fin c.m) where
  start := ⟨c.start % c.k, Nat.mod_lt _ hk⟩
  accept := ⟨c.accept % c.k, Nat.mod_lt _ hk⟩
  reject := ⟨c.reject % c.k, Nat.mod_lt _ hk⟩
  blank := ⟨c.blank % c.m, Nat.mod_lt _ hm⟩
  inp b := ⟨(if b then c.inp1 else c.inp0) % c.m, Nat.mod_lt _ hm⟩
  δ s a :=
    let r := c.lookupRule s.val a.val
    (⟨r.s' % c.k, Nat.mod_lt _ hk⟩, ⟨r.a' % c.m, Nat.mod_lt _ hm⟩, dirOf r.dir)

/-- `compile` 与 `UniversalSpaceSim.mkTM` 是同一台机器（逐字相同的 `δ`）。 -/
theorem compile_eq_mkTM (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m) :
    compile c hk hm = c.mkTM hk hm := rfl

/-- **§2 转移表**：`Fin (stateCount k m) × Fin (alphaCount m) → 新状态 × 新符号 × 方向`。

查表用 `MachineCode` 里已解码的规则列表 `c.rules`（经 `lookupRule`）。 -/
def transTable (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m) :
    Fin (stateCount c.k c.m) × Fin (alphaCount c.m) →
      Fin (stateCount c.k c.m) × Fin (alphaCount c.m) × Dir :=
  fun p => (compile c hk hm).δ p.1 p.2

/-- 转移表就是编译机的转移函数（从乘积形式取回柯里形式）。 -/
theorem transTable_apply (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m)
    (s : Fin c.k) (a : Fin c.m) :
    transTable c hk hm (s, a) = (compile c hk hm).δ s a := rfl

/-! ## §3 编译正确 -/

/-- **§3 编译正确**：编译机的单步，投影回去恰好是 `simStep`。

（`project` 是 `UniversalSpaceSim` 里已交付的规范嵌入 `SimCfg → Cfg (Fin k) (Fin m)`；
这条等价于「`compile c` 跑一步 = `simStep` 跑一步」，是 dtype 不同下的精确表述。） -/
theorem compile_step (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m) (cfg : SimCfg) :
    c.project hk hm (c.simStep cfg) =
      (compile c hk hm).step (c.project hk hm cfg) := by
  rw [compile_eq_mkTM c hk hm]
  exact c.project_simStep hk hm cfg

/-! ## §4 空间：编译不吃额外带子 -/

/-- 投影不改带子长度，故 `Cfg.space (project g) = SimCfg.cellsUsed g`。 -/
theorem space_project (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m) (g : SimCfg) :
    Cfg.space (c.project hk hm g) = SimCfg.cellsUsed g := by
  obtain ⟨st, l, hd, rr⟩ := g
  simp [Cfg.space, SimCfg.cellsUsed, MachineCode.project]

/-- **§4 编译不吃额外带子**：编译机单步后占用的带子格数 ≤ 原配置 + 1。

（状态是有限的、规则在控制里，编码不占带子；带子一格模拟符号一格。） -/
theorem compile_space (c : MachineCode) (hk : 0 < c.k) (hm : 0 < c.m) (cfg : SimCfg) :
    Cfg.space ((compile c hk hm).step (c.project hk hm cfg)) ≤
      SimCfg.cellsUsed cfg + 1 := by
  rw [← compile_step c hk hm cfg, space_project c hk hm (c.simStep cfg)]
  exact c.cellsUsed_simStep_le cfg

/-! ## 公理检查 -/

#print axioms stateCount_finite
#print axioms compile_eq_mkTM
#print axioms compile_step
#print axioms compile_space

end UnivSimTM
end PvsNP
