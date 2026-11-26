# NOTES · 空间口径审计：`acceptsInSpace` vs 标准 `DSPACE`（2026-11-26 夜 · 分支 `defaudit_261126`）

**任务边界**：只做判定 + 影响面，**一个核心定义都没改**（`SpaceSim.lean` 只读、`CodePrinter`/`CodeOracleRoute`/`Collapse.lean` 都没碰）。
产出：`PvsNP/SpaceDefs.lean`（零 sorry）＋ 本文件。

---

## 0. 一句话结论

病根不是「预算不够大」，而是 `acceptsInSpace` 只约束**接受侧**：语言里的串必须在预算内接受并停机，
语言外的串**允许永不停机**（越界返回 `none` 也算「不接受」）。标准 `DSPACE` 多要求一条
「**在预算内停机**」。差的就是这一个合取项；补上它，`CodePrinter` 那条链**正好**够用
（`strictly_lang_eq_padLen`，已证），而补这一条**不需要改 `PSPACE` 的定义**——另开一个
`DSPACEStrict` + 改述两条路线义务即可，**已证定理一条都不用重证**。

---

## 1. 两种口径（两条 `def`，`PvsNP/SpaceDefs.lean`）

```lean
def HaltsInSpace (M) (x) (S) : Prop :=
  ∃ c, M.runInSpace S (configCount k m S) (M.init x) = some c ∧ M.halted c

def InSpaceWeakly (M) (L) (S : ℕ → ℕ) : Prop :=        -- 仓库现行（`PSPACE` 用的）
  ∀ x, x ∈ L ↔ acceptsInSpace M x (S x.length) = true

def InSpaceStrictly (M) (L) (S : ℕ → ℕ) : Prop :=      -- 标准 DSPACE
  ∀ x, HaltsInSpace M x (S x.length) ∧
       (x ∈ L ↔ acceptsInSpace M x (S x.length) = true)
```

* 强弱：`InSpaceStrictly ⇒ InSpaceWeakly`（`strictly_imp_weakly`，单向）。
  反方向**在同一台见证机上就假** —— kernel `decide` 算出来的：
  `weakly_not_strictly_ceTM`：`ceTM`、`L = {x | acc(ceTM,x,1)}`、预算恒 1
  → 弱口径成立（`Iff.rfl`），严格口径不成立（`[true]` 那一格：`ceTM_not_halts_one`，
  `runInSpace 1 19 (init [true]) = none`，第一步右移就撑到空间 2）。
* 语言类：`DSPACEStrict := {L | ∃ s, InSpaceStrictly s.M L (fun n => n^s.d + s.d)}`，
  `DSPACEStrict_subset_PSPACE` 已证（单向）。**反方向不证、也不该硬证**
  （那等价于 clocked 解释器，见 §3 修法 3）。

一句话：**仓库的 `PSPACE` 是「标准 PSPACE ∪ 一批非停机见证机造出来的语言」，标准 DSPACE 是它的子类**；
`PSPACE` 里那批多出来的语言要不要紧，取决于见证机停不停 —— 而 `codeOracle` 路线的打印机
只能处理停机的见证机。

---

## 2. 影响面：改口径要动多少条（**数字**）

### 2.1 先划清两件事

* 全仓有 **101 条声明（30 个文件）** 的代码里出现 `acceptsInSpace`。
* 代码里出现 `PSPACE`（这个词）的只有 **23 条**（27 条原始匹配，4 条是下一条声明的文档串被算进来了：
  `padLen_one_one`、`pow_add_le_padLen_succ`、`sliceGapFor_upspace_iff`、`exists_high_d`）。

⚠️ **关键**：两种修法都**不重新定义** `acceptsInSpace`（它是机器语义，改了全仓 101 条都得动）。
变的是「哪个谓词算 `PSPACE` 的成员」，所以**受影响面只有这 23 条，不是 101 条**。

### 2.2 若按「修法 1a：直接把 `PSPACE`（`SpaceSim.lean:130`）改成标准口径」

23 条里：**1 条是定义本身**（`PSPACE`），剩 22 条定理。逐条判定（读代码，不是估）：

| 桶 | 条数 | 明细（文件:行） | 要不要真改 |
|---|---|---|---|
| **必须重证 / 改述** | **10** | `SpaceBasics:112` `empty_mem_PSPACE`、`SpaceBasics:118` `univ_mem_PSPACE`（可修：`haltsInSpace_of_init_halted`，各 ~3 行） | 要 |
| | | `SpaceBound3:137` `PSPACED_subset_PSPACE`、`SpaceBound3:154` `PSPACED_subset_PSPACE_and_OracleP`、`SpaceBound3:184` `spaceLangC_mem_PSPACE`、`SpaceBound3:188` `spaceLang_mem_PSPACE`、`SpaceBound3:193` `exists_high_degree_mem_PSPACE` | **标准口径下不可证**（`PSPACED`/`spaceLang` 的见证机是任意的、不停机），必须把 `PSPACED` 也改成停机版或改述 |
| | | `SpaceQuery2:212` `oracleP_subset_pspace_of_sim`（`OraclePSimObligation` 要加停机项） | 要（义务加一条） |
| | | `TqbfRoute:149` `bgs_collapse_of_pspace_and_slice`（第 177 行 `hPS ⟨s, fun x => (hs x).symm⟩` 把**任意** `SpaceDecider` 塞进 `hPS`） | 要（这是**两条路线共用的装配**，改 hPS 类型 = 改路线接口） |
| | | `Collapse:84` `sliceLang_mem_OracleP_of_space_decider`（同上写法） | 要 |
| **只改 proof、不改数学** | **1** | `TagDecide:338` `PSPACE_subset_OracleP_tqbf`（只是 `obtain ⟨s, hs⟩` 后 `hs x` 变成合取，取 `.2`） | ~3 行 |
| **statement 级，零工作量** | **11** | `CollapseAssembly:22/31/38`、`SpaceQuery2:222/228/236/239`、`SpaceBound3:170` `boundedOracle_collapse_of_hyp`、`TqbfRoute:180` `TqbfObligations`、`CodeOracleRoute:123/133` | 0 |
| 定义本身 | 1 | `SpaceSim:130` `PSPACE` | 1 行（但是核心定义） |

**合计：改 `PSPACE` 定义（1a）= 动 1 个核心定义 + 10 条要重证（其中 4 条在标准口径下直接不成立、必须改述）+ 1 条 proof 修补。**
另外要连带改述的接口还有 3 条（不是 `PSPACE` 字样、但被上面拖下水）：
`SliceGapFor`（`TqbfRoute:130`）、`CollapseFinal.SliceGap`（`OracleAsk:223` 的见证机要不要求停机）、
`OraclePSimObligation`（`SpaceQuery2:205`）。

### 2.3 若按本审计建议的「修法 1b：加法式」

**不动 `PSPACE` 一个字**，只新增 `DSPACEStrict`（已写）+ `SliceGapStrictFor`（已写）+ 装配定理
（已写，`bgs_collapse_of_dspace_and_slice`，逐字搬 `TqbfRoute` 那条，只多用一个 `HaltsInSpace`）。

| 项 | 数字 |
|---|---|
| 已证定理要重证的 | **0** |
| 要改的核心定义 | **0** |
| 要改的既有文件 | **0**（全部是新增：`SpaceDefs.lean` 204 行） |
| 新增的路线义务 | 2 条（`DSPACEStrict ⊆ OracleP codeOracle2`、`SliceGapStrictFor codeOracle2`） |

**证据（kernel 检查过，不是口头）**：`bgs_collapse_of_dspace_and_slice : DSPACEStrict ⊆ OracleP A →
SliceGapStrictFor A → ∃ A', OracleP A' = OracleNP A'`，零 sorry。

唯一「损失」：最终定理里写的是 `DSPACEStrict` 而不是 `PSPACE`。这其实是**更标准**的写法
（`DSPACEStrict` 就是经典 `∪_d DSPACE(n^d)`，预算 `n^d + d` 只差个 `+d`），
而仓库的 `PSPACE` 是它**外面套了一层非停机见证机**的版本。

---

## 3. 加法式能不能让两条 `Prop` 都成立（能，卡点在哪）

**能，但有且只有一个卡点：切片义务必须跟着加 `HaltsInSpace`。**

* `DSPACEStrict ⊆ OracleP codeOracle2`（PSPACE 侧）：**打印机现成就够**。
  停工见证机 ⇒ `acceptsInSpace` 对预算单调饱和 ⇒ `padLen (d+1) n` 与 `n^d + d` 同答案：
  `strictly_accepts_padLen` / `strictly_lang_eq_padLen`（已证，各 3–8 行），
  底料 `pow_add_le_padLen_succ`（`SpaceMono2`）+ `acceptsInSpace_eq_of_le_of_halts`（`SpaceMono2`）。
  空串本来就不吃链：`CodePrinter` 的守卫直接按 `acceptsInSpace s.M [] (0^s.d + s.d)` 落接受/拒绝
  （`codePrinterOTM_guard_empty`，已证，与口径无关）。
* `SliceGapStrictFor codeOracle2`（切片侧）：**卡在这**。内部要跑 `s.M` 并**证明它自己停机**，
  即解释器要带显式步数/空间钟（`HaltsInSpace` 的证明 = 步数账 + 预算够）。这正是修法 3 那块，
  1500–2500 行，**两条 Prop 共用**，任何路线都躲不掉。
* 如果**不**加强切片义务（保持旧 `SliceGapFor` 弱口径）：装配定理没法用 ——
  `DSPACEStrict ⊆ OracleP A` 推不出「任意 `SpaceDecider` 的语言 ∈ `P^A`」，
  而旧装配恰恰需要后者（`TqbfRoute:177`）。要补这一步就得 `weak → strict`，
  又回到 clocked 解释器。**所以「加法式」不是绕过解释器，只是把它从 PSACE 侧挪到切片侧。**

另外顺手钉了两个否定（防止后来的人走回头路）：
* `weakly_not_enough_padLen`：弱口径 + `padLen` 预算 ⇒ 存在「打印机接受但 `x ∉ L`」的见证
  （就是 `BudgetGap.naive_padLen_bridge_fails` 的口径版）⇒ **不改口径、只换预算大小的桥，接不上**。
* `weakly_not_strictly_ceTM`：弱 ⇏ 严（同一台机）⇒ 「`PSPACE` 与 `DSPACEStrict` 是同一个类」
  这条路不能靠一句 `Iff.rfl` 糊过去。

---

## 4. 三条修法：真实成本（行数 + 动不动核心定义）

| 修法 | 要动核心定义 | 新增/改动行数 | 风险 | 判定 |
|---|---|---|---|---|
| **1a 改 `PSPACE` 定义（`SpaceSim:130`）** | **是**（+ 4 条 `SpaceBound3` 定理在标准口径下不成立、要改述） | 定义 1 行 + 重证 10 条（其中 2 条 ~3 行、4 条要改述、1 条装配改接口、1 条 proof 修补）+ 3 个接口连带 | 中（牵动两条路线共用的装配 + `PSPACED` 家族） | 不必 |
| **1b 加法式（本审计建议）** | **否** | 已经写了 204 行（`SpaceDefs.lean`，零 sorry）+ 装配 40 行；剩下：打印机侧 100–250 行、切片侧 1500–2500 行（共用） | 低（不碰任何既有声明） | ✅ **走这条** |
| **2 打印机吐精确预算 `n^d + d`** | 否 | 新的「把一元块乘 `n`、乘 `d` 轮」带子机器 **400–900 行**；`PSPACE` 侧不再需要 `padLen` 桥 | 高（机器层从零造 + 步数/空间账） | 不做 |
| **3 clocked 解释器** | 否 | **1500–2500 行**（`SliceGapStrictFor` / 旧 `SliceGapFor` 共用） | 高但躲不掉 | 必须做，且**和 1b 是同一块** |

**为什么 1b 优于 2**：
1. 便宜 3–4 倍（0 新机器 vs 400–900 行）；
2. 2 只换预算大小、**不动口径**，于是 `BudgetGap.naive_padLen_bridge_fails` 那类地雷
   在别的路线上照样活着（弱口径不变）；1b 把口径问题一次清掉；
3. 2 的「乘 n 块」机器只服务这一条 Prop；1b 复用的是已经在树上的 `padLen` 链；
4. 1b 的切片义务自带停机项，正好是解释器**必须**证明的东西（不白干）；2 的切片义务仍是弱口径，
   解释器将来还得额外补一份停机证明 —— 净成本更高。

**为什么 1a 不划算**：多付 10 条重证 + 4 条改述 + 改 1 个核心定义，换来的只是最终定理里
把 `DSPACEStrict` 三个字写成 `PSPACE`。**同一个数学内容，没必要付这个税**。
（若将来要对外宣称「PSPACE ⊆ P^A」原文，另起一条 `PSPACE_weak ⊆ DSPACEStrict` 的定理即可 ——
那正是解释器 + 弱→严的转换，和修法 3 同源，不是新账。）

---

## 5. 下一步（按顺序，都不需要拍板）

1. 打印机侧把 `DSPACEStrict ⊆ OracleP codeOracle2` 装配完（100–250 行）：
   `codePrinterInner_run`（已有）+ `codeEmit_run`（已有）+ 守卫（已有）+ 步数/空间账 +
   `ODecidesInTime` 打包 + `strictly_lang_eq_padLen`（已有）。
2. 切片侧解释器（1500–2500 行）：带钟跑 `s.M`，出 `SliceGapStrictFor codeOracle2`，
   顺带把 `HaltsInSpace` 的步数账做掉。
3. 收口：`codeOracle_route_of_obligations_strict`（已有）→ `∃ A, OracleP A = OracleNP A`。

## 6. 状态

* `PvsNP/SpaceDefs.lean`：`lake env lean` 零报错；`#print axioms` 全部只有
  `propext / Classical.choice / Quot.sound`（无 `sorryAx`）。
* `Audit.lean` 已登记本文件 11 条。
* 未动：`SpaceSim.lean`、`CodePrinter.lean`、`CodeOracleRoute.lean`、`Collapse.lean`、`TqbfRoute.lean`。
