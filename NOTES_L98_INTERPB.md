# L98 · 第四条前提 `hInterpB` 的侦察报告

日期：2026-11-30 · 只读侦察 + 一条机检见证 · 未改任何已存在 `.lean`

---

## 0. 一句话结论

| 项 | 判断 |
|---|---|
| **三态** | **可满足（非真空）** —— 真机器义务，不是第 11 个空前提 |
| **数学上真假** | 真（`PSPACE^A = PSPACE`，`A ∈ PSPACE` 时的标准事实；形式化未见反例，但**未证**） |
| **造价** | **不可控**：底下的"无空间界、无 oracle 的通用机"已烧 6,680 行仍未交付（L22→L53）；本义务是它的**加强版** |
| **要不要开工** | **不开工**。`hInterpB` 应明确记为「与 `UniversalSpaceSimFin` 同一缺口」，本轮不碰 |

**机检依据**：`PvsNP/InterpBProbe.lean` 证 `∀` 域里存在元组使前提成立 ⇒ 不是空真。
axioms = `[propext, Classical.choice, Quot.sound]`（零 sorry）。gate：

```
EXIT=0
'PvsNP.InterpBProbe.inlineSimSpecB_premise_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.InterpBProbe.askCells_probe' depends on axioms: [propext]
```

---

## 1. 逐字定义（`PvsNP/PSPACEWithB.lean`）

### 1.1 `SpaceInterpB`（`:423`）—— 就是 `hInterpB`

```lean
def SpaceInterpB (A : List Bool → Bool) : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (d : ℕ), ∃ s : SpaceDecider, ∀ x : List Bool,
    OAcceptsInSpaceB M A x (x.length ^ d + d) (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true
```

同文件已证：`spaceInterpB_iff_subset : SpaceInterpB A ↔ PSPACEWithRunB A ⊆ PSPACE`
（`:446`，双向零 sorry）。所以**它没有额外的建模内容**，纯粹是机器层。

### 1.2 `InlineSimSpecB`（`:452`）—— 供给路线

```lean
def InlineSimSpecB : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
    (∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e) →
    ∃ s : SpaceDecider, s.d = e ∧ ∀ x : List Bool,
      OAcceptsInSpaceB M (oracleAsDecider sA) x (x.length ^ d + d)
        (configCount k m (x.length ^ d + d))
      ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true
```

供给链（已证，零 sorry）：`spaceInterpB_of_memPSPACE : oracleLang A ∈ PSPACE → InlineSimSpecB → SpaceInterpB A`。

---

## 2. 三态判定：为什么是「可满足」而不是「真空」

### 2.1 真空的唯一含义 = 前提 `P` 永不成立

语句形如 `∀ … , P → Q`。**若 `P` 对所有元组为假**，整句空真，那就是任务里说的
「又一次真空前提」（今晚已抓 10 次的那类）。

### 2.2 机检证否：`P` 有解

`InterpBProbe.inlineSimSpecB_premise_satisfiable`：

```lean
∃ (k m : ℕ) (_M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e : ℕ),
  ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) ≤ n ^ e + e
```

取法：`k = m = 1`，`d = 0`（⇒ `n^0 + 0 = 1`，`askCells sA 1 = simCells 1 1 1` 是**常数**），
`e = 73`。用 `simCells_poly`（`OracleInPSPACE.lean:227`）的粗界
`simCells 1 1 1 ≤ 8·(2+1)² = 72 < 73` 得到 `1 + C ≤ 73 ≤ n^73 + 73` 对所有 `n` 成立。

**诚实边界**：本文件只机检了**前提有解**（⇒ 非空真），**没有**机检该元组下的结论 `Q`。
（那需要展开 `acceptsInSpace`/`runInSpace` 的初格局空间账，对三态判定不是必需的。）

### 2.3 排除「∀ 套在不可能同时满足的条件上」

- 前提 `P` 只涉及 `sA`/`d`/`e`，**不涉及** `M`；不存在「同一台机对所有 oracle 都成立」这类耦合。
- `e` 是全称的，但 `e` 小到装不下时 `P` 自动为假（如 `e = 0`：`n^d + d + askCells > 1` 对大 `n`），
  属**正常的空蕴含**，不是缺陷。
- `s.d = e` 的精确等号也不是障碍：`acceptsInSpace` 对空间界单调
  （机器用更少格子时，给更大界仍停在同一结论），故「机器实际只需 `≤ e`」不冲突。

**⇒ 量化结构本身没有陷阱。它是一条内容实在的机器义务。**

### 2.4 是否可能为**假**（比真空更危险的另一种结论）

未发现形式化反例。理由：`OAcceptsInSpaceB` 已把 `buf.length` 计入空间
（`cfg.space + cfg.buf.length ≤ S`，§1 定义），所以「查询串长度」被钉死在 `S` 内；
前提 `(n^d+d) + askCells ≤ n^e+e` 恰好是「内层带 + 一次应答工作区」的**求和**账
（串行应答，不按查询次数叠加，见 `SpaceInterp.lean:207` 注释）。
单带实现只要用**字母表加宽**标出区域边界/相位，就**不需要额外的分隔格**，
故 `≤ n^e+e` 可以严丝合缝。**这是"可造"的形状，不是"自相矛盾"的形状。**

---

## 3. 造价：为什么判定为「不可控」

### 3.1 需要的四件事（按依赖顺序）

| # | 义务 | 仓库现状 |
|---|---|---|
| A | 任意 `TM (Fin k) (Fin m)` 的**通用**模拟机（状态集有限） | **未交付**：`UniversalSim.UniversalSpaceSimFin`（`:81`）只有陈述，**无证明**；L22→L53 已砸 **6,680 行**（`UniversalFinS1..S10`）仍在拼 |
| B | 空间**有界**的通用模拟机（A 的加强版：峰值 `≤ S`） | 只有**格子计数** `simCells`（`OracleInPSPACE.lean:222`）+ `simCells_poly`；**机器本体没有**（L11 自述「唯一缺口（通用模拟机）」） |
| C | 运行中遇 `ask` 时**内联跑 `sA`** 求 `O buf`，并把答案写回（嵌套解释器） | **零**。`UniversalSim.simTM v`（`:117`）只把**固定判定函数** `v` 烧进 δ，不做逐步模拟、不跑子机 |
| D | A+B+C 的**空间账**合成到 `n^e + e` | 零；现有的只有 `orun_buf_length_le`（`SpaceInterp.lean:188`）、`orun_cfg_eq_toTM_upto`（`OdoWidthMax.lean:159`，**仅对 `odoTM`**） |

### 3.2 关键的造价证据

- **最弱的那台机都没造完**：`UniversalSpaceSimFin` 的 `SimSpecAt` **连步数/空间界都没有**
  （`UniversalSim.lean:72`），就是这么弱的版本，6,680 行之后仍未交付（S10 诚实清单：连
  `step6TM` 的机器级整步都还没拼）。
- **`InlineSimSpecB` 比旧的 `InlineSimSpec` 更难**：旧版有 `hQ` 假设（查询长度 ≤ S），
  B 版**删掉了它**（因为 `OAcceptsInSpaceB` 自带），所以是**更强**的陈述、更少的假设 ⇒ 造价 ≥ 旧版。
- 旧版 `InlineSimSpec`（`SpaceInterp.lean:525`）同样从未被证，且其注释直说
  「与 `DeciderExists.UniversalSpaceSim` / `UniversalSim.UniversalSpaceSimFin` 同一个缺口」。

**保守估计**：ΔA（把 6.7k 行收口）+ ΔB（空间界）+ ΔC（嵌套 oracle 子程序）+ ΔD（空间账）
≈ **再一个 L22 量级（5k–10k 行）**，且 ΔA 本身尚未有人完成过 ⇒ 不是「几百行」的活。

---

## 4. 依赖清单（若将来真要开工）

**可直接用**（已证，零 sorry）

- `simCells` / `simCells_poly` / `configCount` / `Cfg.space` —— `OracleInPSPACE.lean:222`、`SpaceSim.lean:24,27`
- `SpaceDecider`、`TM.ofData/toData`、`TMData`、`enumSpaceDecider` —— `SpaceSim.lean:66-113`
- `OTM.ostep/orun/plain/answer/unfold`、`orun_of_halted`、`orun_add` —— `Relativization.lean:36-70`、`SliceFamilyOracle.lean:583`
- `orun_buf_length_le` —— `SpaceInterp.lean:188`（内层带长度界）
- `spaceB_mono` / `spaceB_transfer` / `queryBoundedRun_of_bufBudget` —— `PSPACEWithB.lean:77-224`（把 B 口径与旧口径互转）
- `peak_space_poly`、`askCells_poly`、`oracle_eq_asDecider` —— `SpaceInterp.lean:476,217,98`

**必须先补**（缺）

- `UniversalSpaceSimFin`（A）—— 陈述在 `UniversalSim.lean:81`，`UniversalFinS1..S10` 是半成品
- 空间有界版（B）—— 无任何陈述，需先写规格
- 嵌套解释器（C）—— 无任何痕迹
- 合成空间账（D）—— 无

**不碰**：`SliceFamilyMv.lean` / `SliceFamilySelW.lean` / `UniversalShiftAsym.lean`（本轮禁改）。

---

## 5. 建议（给主线）

1. **本轮不开工**。`hInterpB` 的定位应写进文档：「`SpaceInterpB A` ⇔ `PSPACEWithRunB A ⊆ PSPACE`，
   机器层缺口 = 通用空间有界模拟机 + 嵌套 oracle 应答 = `UniversalSpaceSimFin` 的加强版」。
2. 四条前提的**诚实状态**：`hPS` ✅、`hBufBdd` ✅、`hNP` 🔄（切片线收口中）、
   **`hInterpB` ❌（本报告：真义务、非真空、造价 ≥ 一个 L22 量级）**。
3. 若主线要的是「结论**无条件**成立」，正确路线**不是**去证 `InlineSimSpecB`，而是绕开它：
   用已证的 `spaceInterpB_iff_subset` 把 `hInterpB` 换成**别的**包含关系来源
   （例如从 `PSPACE` 的枚举/自指结构直接构造，见 `SpaceSim.lean` 的 `upspaceOracle_tag_iff` 一路）。
   这才是 L98 该问的下一问。
