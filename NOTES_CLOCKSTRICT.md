# NOTES · 语义层地基之二：严格空间口径（标准 DSPACE）+ 解释器迁移

分支起点 `a7eb251` · 新增 `PvsNP/ClockStrict.lean`（`PvsNP.lean` 加 import、`Audit.lean` 加 5 条登记）
· 零 sorry / 零 admit · 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

---

## 0. 一句话

标准 `DSPACE`（要求预算内**真停机**）已经进主仓，并证到：**严格见证机被表驱动机器解释之后，
严格性一点不丢**（同样的 `configCount` 步数上界、逐点空间 `≤ S`、语言判定不变）。

这条是 `SliceGapStrictFor` 那个卡点的第一块：以后走严格口径，不用再回到弱口径的坑里。

## 1. 两种口径（§1）

| 名字 | 形状 |
|---|---|
| `InSpaceWeakly M L S` | `∀ x, x ∈ L ↔ acceptsInSpace M x (S x.length) = true`（仓库现行，`PSPACE` 用的） |
| `InSpaceStrictly M L S` | `∀ x, HaltsInSpace M x (S x.length) ∧ (x ∈ L ↔ acceptsInSpace … = true)`（标准 DSPACE） |
| `strictly_imp_weakly` | 严格 ⇒ 弱（单向；反方向在同一台见证机上就假） |
| `DSPACEStrict` | `{L | ∃ s, InSpaceStrictly s.M L (fun n => n ^ s.d + s.d)}` |
| `DSPACEStrict_subset_PSPACE` | `DSPACEStrict ⊆ PSPACE`（直接构造，不重证） |

⚠️ 与 `archive/defaudit_261126/SpaceDefs.lean` 的关系：口径判定与反例那套（`weakly_not_strictly_ceTM` 等）
仍在 archive；本文件只搬了主仓要用的最小子集，并且**没有重定义 `HaltsInSpace`**（用 `Clock.lean` 那份）。

## 2. 解释器迁移（§2、§3）

| 名字 | 内容 |
|---|---|
| **`runInSpace_castCfg`** | `(tableTMOf M d).runInSpace S t (castCfg c) = (M.runInSpace S t c).map castCfg`（逐步一致） |
| **`acceptsInSpaceBound_eq`** | 同一预算 `T` 下，读表机与真机的接受判定**完全相同** |
| **`tableTM_strict_decides`** | 严格见证机 ⇒ 读表机在同一 `configCount` 步数上界内真停机、逐点 `≤ S`、判定同一个 `L` |

证明只吃三条现成的：`space_castCfg`、`tableTM_halted_iff`、`tableTM_step`（都在 `Clock.lean`）。
没有新的机器、没有新的数值估计。

## 3. 没做的

* `PSPACE ⊆ DSPACEStrict`（反方向）**不证、也不该硬证** —— 那等价于 clocked 解释器（真正的 G5 活）。
* `CodeOracleObligationsStrict` 那套义务**还没搬进主仓**：等 `SliceGapStrictFor` 的接口定型一起搬。

## 4. 下一个 20% 该做什么（一句话）

把 `SliceGapStrictFor`（`archive/defaudit_261126/SpaceDefs.lean` §7）按严格口径搬进主仓，
用 `tableTM_strict_decides` 把「解释器那一半」填成定理；剩下就只有 oracle 应答机（G5）本体。

## 5. 验收

* `lake build PvsNP`：3346 jobs 全绿。
* `Audit.lean`：本文件 5 条全部白名单内公理。
* `bash tools/gate.sh`：三项全过（508 定理 / 215 文件）。
