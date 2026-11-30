# NOTES_L185_SEG2ASSEMBLE —— 段 2 总装：2a/2b/2c/2d ⇒ `InlineSimSpecB_weak` 的段 2 部分

文件：`PvsNP/InterpBSeg2Assemble.lean`（**新文件**；未改任何已存在 `.lean`，未改 lakefile）
Gate：`lake env lean PvsNP/InterpBSeg2Assemble.lean` ⇒ **EXIT=0，零 sorry / 零 admit**
公理：全部定理 ⊆ `[propext, Classical.choice, Quot.sound]`（`#print axioms` 已附文件尾）
前置：`.lake` 里缺 `InterpBSeg2d.olean`，本卡用 `lean -o .lake/build/lib/lean/PvsNP/InterpBSeg2d.olean PvsNP/InterpBSeg2d.lean` 补编（未跑 `lake build`）。

## 1. `InlineSimSpecB_weak` 的字段 → 谁兑现（映射表）

`InlineSimSpecB_weak`（`InterpBSlack.lean:114`）逐字是：

```
∀ k m (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
  (∀ n, (n^d+d) + askCells sA (n^d+d) ≤ n^e+e) →
  ∃ s : SpaceDecider, ∀ x : List Bool,
    OAcceptsInSpaceB M (oracleAsDecider sA) x (|x|^d+d) (configCount k m (|x|^d+d))
      ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true
```

| # | 字段/子义务 | 由哪段兑现 | 定理（本文件里的一处引用） | 状态 |
|---|---|---|---|---|
| 1 | **空间预算前提** `(n^d+d)+askCells+C ≤ n^e+e` | 2b | `seg2_peak_budget`（=`InterpBSeg2b.seg2b_space_budget`=`peak_space_poly_slack`） | ✅ 无条件 |
| 2 | 布局**不涨空间**（编码外层带一格不涨） | 2a | `seg2_space_ledger` 第 2 元（=`InterpBSeg2.space_encCfg`） | ✅ 无条件 |
| 3 | 搬运**不涨空间**（块数守恒） | 2d | `seg2_space_ledger` 第 3 元（=`InterpBSeg2d.space_eq`） | ✅ 无条件 |
| 4 | 状态桥单射（模拟器知道外层 `(相位,状态)`） | 2a | `seg2a_layout` 第 1 元（=`outerState_injective`） | ✅ 无条件 |
| 5 | 带子可解回（`decCells ∘ encCells = some`） | 2a | `seg2a_layout` 第 3 元 | ✅ 无条件 |
| 6 | 带内搬运与解码**交换**（语义） | 2b | `seg2b_parts` 第 2 元（=`decode_commutes_transport`） | ✅ 无条件 |
| 7 | 搬运**步数线性** `≤ 2·(块数+1)` | 2b | `seg2b_parts` 第 3 元（=`transportSteps_le`） | ✅ 无条件 |
| 8 | 搬运机步数 `2L+3 ≤ 4·(L+1)`（`C=4`） | 2d | `seg2d_parts` 第 1 元（=`InterpBSeg2d.steps_le`） | ✅ 无条件 |
| 9 | `simCells` 位打包定长 4 / 往返 / 与搬运交换 | 2c | `seg2c_parts` 三元 | ✅ 无条件 |
| 10 | `CopyInSpec`/`CopyOutSpec` 形状兑现（`seg = pack t`） | 2c+2d | `seg2d_parts` 第 2 元（=`copyIn_spec`） | ✅ 无条件 |
| 11 | **整机 `s.M`**（逐位模拟 + 询问当场跑 `sA` + 相位记账，声明空间恰吸收预算） | —— | `Seg2Machine`（`def`）/ `Seg2MachinePending` | ❌ **未造** |
| 12 | 与**段 1**衔接（输入初始化落带、`O(|x|)` 步可达编码配置） | —— | `Seg1InitPending` | ❌ **未造** |
| 13 | 与**段 3**衔接（内层停机 → 外层接受/拒绝写回） | —— | `Seg3WritebackPending` | ❌ **未造** |
| — | **物理搬家**的线性预算 | —— | **不写成命题**（见 §4：单带下为 `Θ(L·n)`，是假的） | ❌ 已知不可行 |

一句话：**1–10 全部机检完毕**（段 2 的「零件」齐了）；**11–13 是缺口**，写成了明确命题。

## 2. 交付的定理（逐条）

```lean
theorem seg2a_layout (hk : 0 < k) :
    Function.Injective (fun pq : Fin P × Fin k => outerState pq.1 pq.2)
  ∧ (∀ p c, (encCfg p c).space = c.space)
  ∧ (∀ t, decCells (encCells t) = some t)

theorem seg2b_parts (sA) (d C) :
    (∃ e, ∀ n, (n^d+d) + askCells sA (n^d+d) + C ≤ n^e+e)
  ∧ (∀ u v, decCells (transport (encCells u) (encCells v)) = some (transport u v))
  ∧ (∀ w s, transportSteps w.length ≤ 2*((transport w s).length+1))

theorem seg2c_parts :
    (∀ t : List G10, (pack t).length = 4*t.length)
  ∧ (∀ t, unpack (pack t) = some t)
  ∧ (∀ u v, pack (transport u v) = transport (pack u) (pack v))

theorem seg2d_parts :
    (∀ seg, 2*seg.length+3 ≤ 4*(seg.length+1))
  ∧ (∀ t, CopyInSpec t (pack t) ∧ unpack (pack t) = some t)

theorem seg2_parts (hk) (sA) (d C) : 2a ∧ 2b ∧ 2c ∧ 2d      -- 一处拿全
theorem seg2_peak_budget (sA) (d C) : ∃ e, ∀ n, … ≤ n^e+e   -- 空间预算（无缺口）
theorem seg2_space_ledger (sA) (d C) : （预算可吸收）∧（布局零开销）∧（搬运零开销）
```

**条件总装**（§7）：

```lean
def Seg2Machine (k m) (M) (sA) (d C E) : Prop :=
  (∀ n, (n^d+d) + askCells sA (n^d+d) + C ≤ n^E+E) →
    ∃ s : SpaceDecider, s.d = E ∧ ∀ x,
      OAccepts… ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true

theorem inlineWeak_of_seg2Machine
    (h : ∀ k m M sA d C E, Seg2Machine k m M sA d C E) : InlineSimSpecB_weak
theorem spaceInterpB_of_seg2Machine (hA : oracleLang A ∈ PSPACE) (h : …) : SpaceInterpB A
theorem inlineWeak_of_pending (h : Seg2MachinePending) : InlineSimSpecB_weak
```

**为什么 `Seg2Machine` 要求 `s.d = E`（不能放松成「空间 ≤ E」）**：
`acceptsInSpace` 对预算**不单调**——`BudgetGap.acceptsInSpace_not_mono_space` 给了反例
（机器在小预算里死循环，大预算下「越界」跑完反而接受）。所以「小预算下接受」推不出
「`n^E+E` 下接受」，只能要求机器**就在** `n^E+E` 上给判据。这一步是接口的硬约束，
不是证明偷懒。而 `InlineSimSpecB_weak` 本身对 `s.d` 完全不约束，所以「取 `s.d := E`」不亏。

## 3. 为什么缺口 11 还没到（诚实）

缺口 11 = 把 1–10 的零件**装成一台有限状态机**：`s.M : TM (Fin K) (Fin Γ)`，其中
`K = stateCount k P ki ctrl`、`Γ = altCount m B`（2a 给的字母表/状态摊平），`δ` 要同时做

1. 读外层区一格 → 按 `M.δ` 换符号/移头/换外层状态（状态用相位列记账，2a）；
2. 内层机 `sA.M` 在 4 格一块的位打包上跑一步（2c 的 `simCells`/`Blk4`），
   每步带内操作是 2b/2d 的「扫 + 过一遍」（`sweepTM`/`copyTM`，都已是具体 `run` 等式）；
3. 内层机进询问态时，**当场**跑 `oracleAsDecider sA`（`SpaceInterp.interpStep` 的函数版已有，
   但没落成 `TM`），把查询串搬进内层区、跑完搬回；
4. 相位计数（外层走一步 / 内层跑一轮 / 应答 / 写回）。

第 3、4 条需要「状态里装计数器 + 带子在两区之间来回搬」，仓库既有的 `Retract`/`mapTM`
只能搬**有限**状态集，搬不了这种「带子即寄存器」的机器（`SpaceInterp.lean` 头注、
`NOTES_L19_SPACEINTERP.md` 已把这层评为 **1500–3000 行**，并指出它与
`DeciderExists.UniversalSpaceSim` 是**同一个**缺口）。

本卡**没有**把这台机器造出来，也没有假装 `sweepTM`/`copyTM` 拼一拼就等于它：
`seg2_parts` 给的是**它需要的所有零件**（布局/搬运/打包/搬运机/空间账），
`Seg2MachinePending` 要的是**那台机本身**。两者不同，NOTES 不混。

## 4. 为什么「物理搬家的线性预算」不写成命题

2b/2d 的「搬运」是 `transport w s = s ++ w` 的**列表级交换** + `sweepTM`/`copyTM`
的「读头把整段右→左过一遍、内容守恒」。它**不是**把一段搬去另一个物理位置：
后者在单带上要 `Θ(L·D)` 步（`L` = 段长、`D` = 要越过的目标段长），线性不可能。
写成 `∀ L D, ∃ steps ≤ 4(L+1), …` 只会得到一个**假命题**——所以本卡不写，
只在 `NOTES_L178_SEG2B.md`、`NOTES_L181_SEG2D.md` 与这里记录：
真要线性搬家得换**多带模型**（仓库没有 `TwoTape`/`MultiTape` 类型），
这属于「换模型」而不是「补证明」。

## 5. 下一步（若要继续推缺口 11）

最短路径不是从 `sweepTM`/`copyTM` 拼，而是：

1. 先写 `InterpTM.step` 的**函数版代数**（已在 `SpaceInterp.interpStep`）到 `TM` 的翻译层：
   把 `InterpCfg` 编成 `Cfg (Fin K) (Fin Γ)`，证 `step` 与之交换（2a 的解码往返是起点）；
2. 再证「一个外层步 = O(1) 轮内层步 + 一次应答」，用 2b/2d 的步数界；
3. 最后 `peak_space` 用 `seg2_space_ledger` + `seg2_peak_budget` 一次收口，
   直接喂 `inlineWeak_of_seg2Machine`。

即：`Seg2MachinePending` 是**唯一**挡在 `InlineSimSpecB_weak` 前面的东西
（`Seg1InitPending`/`Seg3WritebackPending` 是它的子义务，可先各自成定理再拼）。
