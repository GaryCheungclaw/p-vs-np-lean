# 解释器零件盘点（2026-11-27 17:4x，主会话实地核对）

目标只有一句：`SliceGapStrictFor codeOracle2`。它要求一台**不带 oracle 的 `SpaceDecider`**，
在 `|x|^d + d` 空间里判定切片语言；而切片语言里的 oracle 是 `codeOracle2`，
**应答必须内联进机器** ⇒ 机器要在带子上解出「查询里的那台机器」，然后自己跑它。

## 一、已绿（ΓH = Fin 10，当前主线）

| 件 | 文件 | 主定理 |
|---|---|---|
| 查询头解析（预算 + 输入长 + 输入 + 代码尾九段） | `HeadTM.lean` … `HeadTM4.lean` | `headTM_spec` / `headTM4_spec_real` / `decHead4_spec` |
| 表段读取（`hw^v z` 分块） | `TabTM.lean` | `tabTM_spec` / `tabTM_decodes` |
| 一元算术（乘法，供稠密索引 `q*m+g`） | `ArithTM.lean` | `mulTM_spec` / `mulTM_tape_count` |
| 跳 `n` 项（计数器读进状态） | `SkipDynTM.lean` | `skipDynTM_run` / `skipDynTM_halt` / `skipDynTM_tape` / `skipDynSteps` |
| 表项三块 `hw → o`（交给下游复制） | `Read3TM.lean` | `read3TM_spec` / `read3TM_tape` |
| 左右行走原子（步数精确） | `WalkLeft.lean` | `walkLeftGen` / `walkRightGen` / `walkRoundGen` |
| 单项跳过（旧件） | `SkipTM.lean` | `skipTM_spec` / `skipTM_spec_all` |

⇒ **「表在带子上 + 稠密索引定位 + 读出三元组」这一整层齐了。**（G5j/G5k 已并 main：`8fa1e75` / `e9f160a`）

## 二、可复用（ΓL = Fin 7，T 路线，靠符号重标提升到 ΓH）

`PvsNP/SymMap.lean` 已有整条轨迹同步：`mapSym_run` / `mapSym_runInSpace` /
`mapSym_acceptsInSpaceBound`（前提：`e : ΓL → ΓH` 单射）。所以 ΓL 的机器**不用重证**，
套一层 `mapSym e` 就搬到 ΓH。

建议注入（10 个符号里挑 7 个互不相同）：

```
z ↦ hz(0)   o ↦ ho(1)   s ↦ hs(9)   x ↦ hx(3)
w ↦ 2       y ↦ 4       t ↦ 6        -- 2/4/6 在 ΓH 里空着
```

可复用的 ΓL 件：

| 件 | 文件 | 主定理 |
|---|---|---|
| 配置编码/解码（格值 + 头标 + 往返） | `CfgCodec.lean` | `decCell_encCell` / `decCell_encHead` / `decCellsAux_encCells` / `decState_encU` |
| 一元段 `o^(n+1) z` | `LookupTM.lean` | `decU_encU` |
| 复制机（只认 `o` 段） | `StepCopy.lean` / `StepLeftWrite.lean` | `copyRun` / `copyRunL` |
| 计数器（一轮 / 迭代 / `2^m` 完整性） | `Count*` / `T9Total.lean` | `incN` / `roundsSteps` |
| 单步装配（对**固定**机器） | `StepBAssemble.lean` | `stepTM_run` |

⚠️ 注意 `stepTM_run` 是**固定 δ** 的单步机（模拟预先指定的机器）。
解释器要的是**表从带上动态来**，所以它只能当骨架参考，不能直接用。

## 三、缺的四件（按依赖顺序）

1. **动态单步机**（ΓH，新件）：拿 `read3TM` 出的三元组 `(q', g', dir)`，
   找到当前配置的头标格 → 写 `g'` → 按 `dir` 挪头标 → 把状态段改写成 `encU q'`。
   这一步是「跑表」的实体，最难的是**从表项位置回到配置位置**（要么记距离，要么留哨兵）。
2. **循环机**：步数预算减一 + 停机判据（`q' = accept` 即停）。计数器可直接提升 ΓL 的 `incN` 族。
3. **空间记账**：解释器全程格数 ≤ 多项式（T8 的 `SpaceAccount` 思路 + `BudgetGap` 的常数松紧）。
4. **装配**：`SliceGapStrictFor codeOracle2`，并接 `CodeOracleRoute.codeOracle_route_of_slice`。

## 四、设计自由度收口（避免下一轮又漂）

- 字母表统一 **ΓH**；ΓL 一律走 `mapSym` 提升，**不许**在 ΓH 里重写「已验证过」的件。
- 每件任务卡**只含一个机器 + 一条主规格**；先 `grep` 确认没有重复件再动手。
- 表项里的 `hw^v z` 与配置格的 `o^(v+1) z` **用不同记号**，避免「值 0」与「空段」混淆
  （这正是 `unary 0 = [false]` 那个坑的同源问题）。

## 五、这轮花掉的钱（记账）

- 一次**重复劳动**：让子代理重做已合并的 `skipDynTM` → 2.6M token（输入 2.2M / 输出 373k），作废，`g5k_261127` 只留分支不合。
- 教训：**开子线前由主线先 `git log --oneline -5` + `grep` 自己核一遍**，别把「我记得没做」当「没做」。
