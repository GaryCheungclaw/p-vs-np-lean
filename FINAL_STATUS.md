# FINAL_STATUS — `HSem` 现在的确切状态（T27）

一句话：**`HSem` 已被拼成一条干净的「若…则…」**，前提只有两件——
`DeviceLayer`（机器构造，未做）和 `FlipAccept`（内层机的补判定性，未证）。
除此之外没有第三个缺口。

---

## 一、已无条件证完（`∀ j` / `∀ 参数`，零假设）

| 定理 | 内容 |
|---|---|
| `PvsNP.HFlipReal.hflip_iff_flipAccept` | `InnerOK` 下「reject 侧规格 ⟺ accept 侧规格」——**符号翻转零成本** |
| `PvsNP.HFlipReal.reach_reject_iff_not_reach_accept` | 确定性 + 驻点 ⇒「跑到 reject ⟺ 跑不到 accept」 |
| `PvsNP.UniversalSim.complementDeciderInit_all` | `ComplementDeciderInit j` 对**每个** `j` 成立（出口只要求状态到 accept） |
| `PvsNP.UniversalSim.universalSpaceSimAt` | 无界状态集版通用复现机成立（`Q` 无约束） |
| `PvsNP.SyncLemma.flipAccept_eagerTM` / `flipAccept_neverTM` | 恒假 / 恒真两端都满足 `FlipAccept` |
| `PvsNP.FinalStatement.residualMachine_of_no_otm` / `_of_all_otm` | 剩余义务在两端**真**（上两条的打包版） |
| `PvsNP.FinalStatement.residualMachine_nontrivial` | 存在 `j` 使剩余义务真、存在 `j` 使其假 |
| `PvsNP.FinalStatement.initShapeResidual_all` | 放宽出口后剩余义务 `∀ j` 无条件成立 |

## 二、有条件证完（前提逐条列出）

**收口命题（T27 交付）**

```lean
theorem hsem_conditional
    (hD : DeviceLayer M T B q bb) (h : FlipAccept B j) : HSem j q M T
```
条件 = `DeviceLayer`（机器层）+ `FlipAccept`（语义层）。
打包版：`hsem_conditional_of_packaged`（同一台 `B` 的存在命题）。

**关系（正向 / 反向）**

| 定理 | 方向 |
|---|---|
| `hsem_conditional` | `FlipAccept` **⇒** `HSem` |
| `hsem_residual_obligation` | `¬ HSem` **⇒** `¬ FlipAccept`（逆否，把缺口定位到这一格） |
| `hsem_iff_residual_table` | 上面两条的合并对照表 |

**剩余义务的硬约束（有前提，均为无条件引理）**

| 定理 | 内容 |
|---|---|
| `residual_prefix_closed` | 剩余义务 ⇒ `OtmAccept j` 非空前缀封闭（**必要性**） |
| `residual_unsat_of_gap` | 目标有前缀缺口 ⇒ 剩余义务**假** |
| `residualMachine_jWalk_false` | 具体编号 `jWalk` 上剩余义务假（T26 实例） |
| `residualMachine_of_residualObligation` | `HFlipReal.ResidualObligation` ⇒ `ResidualMachine` |

## 三、明确假设 / 规格问题（不可证或规格本身有问题）

1. **`InitToHomeAtBridge j`**（`FinalStatement.lean` 里的 `def`，**未证**）：
   `ComplementDeciderInit j → ResidualMachine j`。
   即「出口放宽成 `init` 形状后拿到的机器，能否升级成 `homeAt` 逐字返回」。
   T21 §3 的论证：读输入必须踩到空白格，一踩就把空白记进带子，`homeAt` 的逐字形状
   就回不去了 ⇒ 这条桥**不是**可计算性问题，是表示层问题。**唯一没证的一格。**
2. **`HFlipReal.ResidualObligation j` / `FinalStatement.ResidualMachine j`**（显式 `Prop`，未证）：
   「存在一台 `homeAt` 形状的补判定器」。**对 `jWalk` 已被证明为假** ⇒ 它不可能无条件成立，
   必须带「目标前缀封闭」这类前提，或把出口改成 `init` 形状。
3. **`UniversalSpaceSimFin`**（真 UTM、状态有限）：仍无形式化。本仓库
   `UniversalSpaceSimAt`（`Q` 无约束）成立，但这**不是**通用图灵机。
4. **`upspaceOracle` 不是良定对象**（T21）：它是 `noncomputable` 的无界存在定义，
   不是一台机器能复现的 oracle。

## 四、未做

| 件 | 说明 |
|---|---|
| `DeviceLayer` 的**机器构造** | 前缀擦写机 + 数值拟合 + δ 分阶段（`HSemAssembly` §5 三项）|
| `FlipAccept` 的**具体机器** | 只能是「前缀封闭目标 + `homeAt` 返回」的机器；`jWalk` 类目标上不存在 |
| `hsem_inst'`（`FourNoHalt` / `DeviceFull2`）的**装配收口** | 它已是无条件时间字段版，但仍要 `hflip` + `sim` 数据；未接进本文件 |
| `HSem ⇒ FlipAccept`（反向蕴含） | **未证且未断言**：`HSem` 成立不一定因为 `FlipAccept`（可能有别的路径），故只证了 ⟸ 及其逆否 |

---

判据：`lake env lean PvsNP/FinalStatement.lean` EXIT=0；零 sorry/admit；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何已存在 `.lean`。
