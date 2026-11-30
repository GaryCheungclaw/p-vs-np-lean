# L102 · 「用 `SpaceSim.upspaceOracle_tag_iff` 绕开通用模拟机拿 `SpaceInterpB`」——判定报告

日期：2026-11-30 · 只读侦察 + 一条机检诊断文件（`PvsNP/InterpBBypass.lean`，不新增已存在文件的改动）

---

## 0. 一句话结论

| 项 | 判断 |
|---|---|
| **这条路是真是假** | **假（只是换名）** —— `upspaceOracle_tag_iff` 的数学内核是 `spaceLang i ∈ PSPACE` 的**定义级重述**（一行 `Iff.rfl`），对固定 oracle 无条件成立，**不产生任何新的包含关系** |
| **它到 `SpaceInterpB` 缺哪几步** | 缺**唯一**那步：通用空间有界模拟机 + 嵌套 oracle 应答（即 `InlineSimSpecB` / `UniversalSpaceSimFin` 同一缺口）。而且 `SpaceInterpB A` **本身蕴含 `A ∈ PSPACE`**（机检：`oracleLang_mem_PSPACE_of_spaceInterpB`）；对 `codeOracle2` 这条必要条件**就是** `CodeQuerySim`（通用模拟机）。所以「绕开」在逻辑上不可能 |
| **造价** | 不是 800 行的问题：走到头 ≥ 一个 L22 量级（5k–10k 行），且 ΔA 本身历史未完成 |
| **要不要开工** | **不开工**。`hInterpB` 的定位不变：「与 `UniversalSpaceSimFin` 同一缺口」 |

机检（`PvsNP/InterpBBypass.lean`，44 行有效内容，零 sorry）：

```
EXIT=0
'PvsNP.oracleLang_mem_pspaceWithRunB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.oracleLang_mem_PSPACE_of_spaceInterpB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.not_spaceInterpB_of_oracleLang_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 1. `upspaceOracle_tag_iff` 逐字是什么（`SpaceSim.lean:182-203`）

```lean
noncomputable def upspaceOracle : List Bool → Bool := fun w =>
  @decide (∃ i : ℕ, ∃ x : List Bool, w = tagEncode i x ∧
      acceptsInSpace (enumSpaceDecider i).M x
        (x.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d) = true)
    (Classical.propDecidable _)

theorem upspaceOracle_tag_iff (i : ℕ) (x : List Bool) :
    upspaceOracle (tagEncode i x) = true ↔
      acceptsInSpace (enumSpaceDecider i).M x
        (x.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d) = true
```

**核验三点**（任务要求）：

1. **有没有隐含要求？** 没有。`i : ℕ`、`x : List Bool` **全称、无前提**。不需要 `sA` 是任何形状 —— 它连 `SpaceDecider` 都不作为参数出现，`i` 只是「第 i 台枚举机」的编号。
2. **是否对任意 oracle 机 `M` 成立？** **不存在 `M`。** 命题里唯一的「机器」是 `enumSpaceDecider i`，即**枚举出来的那台**，且是固定死的（`i` 给定）。没有任何 ∀`M`、∀`A` 的量化。
3. **它的证明**：正向 `of_decide_eq_true` + `tagEncode_injective` 解码；反向 `decide_eq_true ⟨i, x, rfl, hacc⟩`。**就是 unfold `upspaceOracle` 的定义**。

右侧 `acceptsInSpace (enumSpaceDecider i).M x (x.length ^ ·.d + ·.d) = true` 逐字就是
`spaceLang i` 的定义（`SpaceSim.lean:134`）。所以 `upspaceOracle_tag_iff` ⇔
「`spaceLang i` 的成员判定 = `spaceLang i` 的成员判定」，只多了一层 `tagEncode` 打包 +
`tagEncode_injective` 的解码唯一性。**没有别的。**

等价改写 `spaceLang_iff_oracle : x ∈ spaceLang i ↔ upspaceOracle (tagEncode i x) = true`
（`SpaceSim.lean:205`）就是同一句。

**旁证（重要）**：库里早已有人把它的内核单独写出来 —— `PvsNP/SpaceBound3.lean:188`
`theorem spaceLang_mem_PSPACE (i : ℕ) : spaceLang i ∈ PSPACE := ⟨enumSpaceDecider i, fun _ => Iff.rfl⟩`。
主体**一行、`Iff.rfl`**。也就是说这条「路线」的全部数学内容，仓库一年前就当作
「`PSPACE` 的定义 unfold」用掉了（那边用它证「`PSPACE` 成员横跨所有次数」）。

---

## 2. 为什么它不可能给出 `SpaceInterpB`（两条硬理由）

### 2.1 `SpaceInterpB A` 是关于 `A` 的**语义条件**，不是恒等式

`SpaceInterpB A` 逐字（`PSPACEWithB.lean:423`）要求**任意** OTM `M`、任意 `d` 都被一台
`SpaceDecider` 模拟。配上已证的 `spaceInterpB_iff_subset`，再加本轮的机检补充：

```lean
theorem oracleLang_mem_pspaceWithRunB (A) : oracleLang A ∈ PSPACEWithRunB A   -- 无条件：问一次
theorem oracleLang_mem_PSPACE_of_spaceInterpB (hI : SpaceInterpB A) : oracleLang A ∈ PSPACE
theorem not_spaceInterpB_of_oracleLang_not_mem (hA : oracleLang A ∉ PSPACE) : ¬ SpaceInterpB A
```

⇒ `SpaceInterpB A` **蕴含 `A ∈ PSPACE`**，且 `A ∉ PSPACE` 时它为**假**。
而 §1 的命题对**任意固定 oracle 无条件为真**。一条无条件恒等式不可能蕴含一条
「对某些 `A` 为假」的命题 —— **量化和真假结构都不匹配**。「换名」都算抬举：连名字都没换到点上
（`upspaceOracle_tag_iff` 讲的是**同一个** oracle 的自洽性，`SpaceInterpB` 讲的是**跨机器换实现**）。

### 2.2 对真正要用的 `A = codeOracle2`，必要条件**本身就是缺口**

`FinalBGS.lean:264,277` 要的是 `hInterpB : SpaceInterpB codeOracle2`（`collapse_d1`）。
把 2.1 的机检条件代入：

```
SpaceInterpB codeOracle2  ⇒  oracleLang codeOracle2 ∈ PSPACE  ⇔  codeOracle2Lang ∈ PSPACE
```

而 `oracleLang codeOracle2 = codeOracle2Lang`（`OracleInPSPACE.lean:266`）判定的是
「解出 `codeQuery s z S` 后在预算 `S` 下跑 `s.M`」—— 这正是
**`CodeQuerySim`**（`OracleInPSPACE.lean:271`，「一台普通 TM 在 `codeQuery` 串上忠实复现被编码的机器」）。

> **⇒ 任何 `hInterpB` 的证明都会顺手下送一台通用空间模拟机。**
> 「绕开通用模拟机去证 `hInterpB`」在逻辑上自相矛盾：`hInterpB` 严格强于该模拟机的存在性。

这是本报告最硬的一句：不是「造价高」，是**方向反了**。

### 2.3 顺带：换成 `upspaceOracle` 只会更难

`upspaceOracle` 的查询里 `d_i` 是**无界**的（`CodeOracleRoute.lean:73`：「这是 `upspaceOracle`
缺的那条（那边 `d_i` 无界，`OracleAsk.query_space_unbounded`）」）。`codeOracle2` 之所以把预算
编码成 `unary S` 并把 `codeTail` 放尾部，就是为了拿到 `codeQuery_budget_lt_length : S < |w|`
（`CodeOracleRoute.lean:88`），从而「回答一次查询只需 `poly(|w|)` 空间」。
`upspaceOracle` 没这个钉死条件 ⇒ 连 `oracleLang upspaceOracle ∈ PSPACE` 都不成立/未知。
并且 `collapse_d1` 需要的是 `codeOracle2` 那份，搬到 `upspaceOracle` 还要额外一条 oracle 等价桥
（`SliceSemBridge.weak_lang_eq` 那类只给切片语言相等，不给 oracle 逐点相等）。**双输。**

---

## 3. 造价

| 若坚持走 | 需要交付 | 量级 |
|---|---|---|
| A | 从 `upspaceOracle_tag_iff` 造 `∃ s : SpaceDecider` 模拟任意 `M^A` | 必须先有通用空间有界模拟机（L22 未交付，6,680 行） |
| B | 嵌套 oracle 应答（`ask` 时内联跑被编码的机） | 零现成，`UniversalSim.simTM` 只烧固定判定函数 |
| C | 空间账合成到 `n^e + e` | 零现成 |

**总计 ≥ 5k–10k 行 ⇒ 远超 800 行门槛 ⇒ 只交判断，不动手。**

---

## 4. 建议（给主线）

1. `hInterpB` 状态**不变**：真义务、非真空、**不可绕**（本轮新增：它**蕴含**通用模拟机 ⇒ 绕道不可能）。
2. 若主线要「结论无条件」，可行方向**只剩**两条：
   - (i) 把 `hInterpB` 从**结论链**里换成**已验证的** `PSPACE ⊆ OracleP A` 之类的弱前提（但 `FinalBGS` §4 已论证 `hInterpB` 不可去：`not_spaceInterp_of_oracleLang_not_mem` 的 B 版本轮已补上）；
   - (ii) 老老实实收口 `UniversalSpaceSimFin`（L22 路线），这是唯一正门。
3. `SpaceSim.upspaceOracle_tag_iff` 一路的**正确定位**：它是「`PSPACE` 自指/枚举」的工具
   （`SpaceBound3` 已这么用），**不是**包含关系来源。写进文档，避免下一次再被当成捷径。

## 5. 边界（诚实）

- 本轮机检的是 §2.1 的三条（`spaceInterpB → A ∈ PSPACE` 等），**没有**机检
  「`∃ A, oracleLang A ∉ PSPACE`」（这是集合论/复杂度常识，Lean 里不可直接给出实例而不解硬度问题）。
  但这不影响结论：2.2 的论证只用**必要条件**方向（`hInterpB ⇒ 模拟机`），那方向是本轮机检过的。
- 「仅换名」的判断基于 §1 的逐字核验（命题里无 ∀`M`、无前提、证明即 unfold），不是基于篇幅猜测。
