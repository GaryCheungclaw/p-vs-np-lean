# NOTES_G7_INLINE · oracle 内联（OTM + 答机 ⇒ 无 oracle TM）：判定

> G7 子会话，2026-11-29。只读审计 + 新增 `PvsNP/OracleInline.lean`。**未改任何已存在 `.lean`**。
> 结论一句话：**「对任意 A 内联」是假的（已证）**；`A = codeOracle2` 那条在原理上可做，但要做的是「解析 + 有限仿真」编译器（就是审计里的 400–700 行），**不是**一条免费的引理。

## 1 判定：任意 A ⇒ 内联引理为假（不是「难证」，是**反例可造**）

### 1.1 语义事实（逐条 grep 核实）

| 事实 | 证据 |
|---|---|
| oracle 在 OTM 语义里是**黑箱**：`ostep` 在 `ask` 态直接 `M.answer c (O c.buf)`，`O : List Bool → Bool` 任意函数，无任何可计算性条件 | `PvsNP/Relativization.lean:39-49`（`def ostep`）、`:33-36`（`answer`）、`:55-56`（`oinit`） |
| `.slice j q` 的**搜索是有限的**：`∃ y, y.length = q.eval x.length ∧ orun A (p.eval |y|) (oinit y) 接受` —— 只有「y 的长度」被钉死，但 `y` 本身有 `2^{q(|x|)}` 个，需要枚举 | `PvsNP/SpaceSim.lean:176-181` |
| `acceptsInSpace` 是**有限燃料**仿真（`configCount k m S` 步），所以是可计算的 Bool，不是 `∃t` | `PvsNP/SpaceSim.lean:64-65`（`def acceptsInSpace := M.acceptsInSpaceBound x S (configCount k m S)`） |
| `codeOracle2` 是**具体**的 `noncomputable def`：`∃ s z S, w = codeQuery s z S ∧ acceptsInSpace s.M z S`，而 `codeQuery` **单射**（解码唯一） | `PvsNP/CodeOracleRoute.lean:99-101`、`:81-96`（`codeQuery_inj`） |
| `SliceGapStrictFor` 的见证是 `SpaceDecider`（`TM (Fin k) (Fin m)`，**没有 oracle 字段**） | `PvsNP/SliceStrict.lean:26-30`；`PvsNP/SpaceSim.lean:77-81` |

### 1.2 反例骨架（已形式化，见 `PvsNP/OracleInline.lean`）

1. 取 `j₀` 使 `enumDecider j₀ = queryOTM + 预算 X+3`（`enumDecider_surjective`，`PvsNP/Enumeration.lean:84`）。
   `queryOTM` 已完全证了 `ODecidesInTime queryOTM A (queryLang A) (fun n => n+2)`（`PvsNP/OracleVerifiers.lean:126`）。
   ⇒ **`oracleSliceLang A j₀ X = testLang A`**（`TestLang` = `{x | ∃ y, |y|=|x| ∧ A y}`，`Relativization.lean:119`）。
2. 对任意 `S : Set ℕ`，取 `A_S w := (w = 1^{|w|} ∧ |w| ∈ S)`。此时 `oracleSliceLang A_S j₀ X = {x | |x| ∈ S}`。
3. `SliceGapStrictFor A_S` 若成立 ⇒ 有台 `SpaceDecider` 判定「长度是否 ∈ S」，即
   `Φ(S) := {n | acceptsInSpace s.M (1^n) (n^s.d+s.d)}` 覆盖**所有** `S ⊆ ℕ`。
4. 但 `SpaceDecider` 只有**可数**多台（`PvsNP/SpaceSim.lean:90` + `:103` 的 `enumSpaceDecider` 满射），
   而 `Set ℕ` 不可数（Cantor）⇒ 矛盾。

⇒ **定理 `not_forall_sliceGapStrictFor : ¬ ∀ A, SliceGapStrictFor A`**（零 sorry；公理只用 `propext/Classical.choice`）。

**所以「oracle 内联引理」不可能以 `∀ A` 的形式存在。** 任何声称有的写法必然在某处偷偷用了「A 可计算」。

### 1.3 那 A = codeOracle2 呢？

可计算（解析 `codeQuery` → 取唯一 `(s,z,S)` → 有限仿真 `configCount k m S` 步）。所以**原理上可内联**，但需要一台真机器：

- 解 9 段一元 + `encNats (tableFlat s)`（铺带机，审计 §3 已另列 600–900 行）；
- 拿 `(k,m)` 算 `configCount k m S`（乘法，`mulTM` 有）；
- 有限仿真被查机器的 `δ`（这需要**一致版 stepHTM**，审计 §1 已判定现版是「每步一族」）；
- 空间账：查询串长度 ≤ 内联机自己 buffer 的长度，仿真空间 `O(S)`，`S` 是查询里的一元数 ⇒ 总空间要对 `|x|^d+d` 显式核对（`SpaceSim.lean:58-66` 的「爆空间 ⇒ false」口径）。

**这些全是审计 §4 的 4/6/7 号活，不是一条引理。** 400–700 行的估计是**编译器**的估计，不是证明技巧问题。

## 2 正确形式（三选一，推荐 (a)）

**(a) 换见证类型（推荐，0 行机器代码）**：`SliceGapStrictFor A` 的 `∃ s : SpaceDecider` 改成
`∃ s : SpaceDeciderWith A`（`M : OTM`，带 oracle 的空间判定器）。BGS 坍缩的数学内容**不需要**无 oracle 的 TM：
`bgs_collapse_of_dspace_and_slice` 里 `hPS` 本来就是 `OracleP A`（带 oracle），只有 `hSlice` 被旧接口写成了无 oracle。
改后 `DSPACEStrict`/`OracleP`/`Slice` 三边口径一致，装配定理逐字不动（只把 `acceptsInSpace` 换成带 oracle 版）。

**(b) 保接口，加前提**：`SliceGapStrictFor A` 前加 `hA : ComputableOracle A`（定义：∃ 机器 `C`，`∀ w, C 在 |w|^e 空间内停机且接受 ↔ A w`），
内联引理变成「组合机」定理——**真的**，但仍是 400–700 行编译器。

**(c) 只在 A = codeOracle2 上做**：可行（1.3），但要先补齐一致版 `stepHTM`（审计 §1/§4-4），**顺序上被阻塞**。

## 3 本批新增（`PvsNP/OracleInline.lean`，`lake env lean` EXIT=0，0 error / 0 sorry，公理已核）

- `askDecider : OracleDecider`（`queryOTM`，预算 `X+3`）+ `askDecider_orun`：**这台机在 A 上就是「问 A 整串」**（点值等式，已证）。
- `oracleSliceLang_ask : oracleSliceLang A j X = testLang A`（`enumDecider j = askDecider` 时）。
- `lenSet` + `sliceGapStrictFor_machineDecidable`：`SliceGapStrictFor A` ⇒ 每片都「长度集可被 `SpaceDecider` 判定」。
- **`not_forall_sliceGapStrictFor`**：`¬ ∀ A, SliceGapStrictFor A`（Cantor + 可数）。
- `SpaceDeciderWith` / `acceptsInSpaceWith` / `SliceGapStrictForO`：正确形式 (a) 的定义（只定义，不假装证明）。

## 4 给下一手的精确缺口

1. 若走 (a)：只差「`acceptsInSpaceWith` 与 `ODecidesInTime` 口径对齐」的 2 条小引理 + 装配定理的字段替换（~80 行）。
2. 若走 (c)：先做审计 §4-4（一致版 `stepHTM`，800–1200 行），再做本文件的 1.3 四件套（400–700 行）。
3. **不要再找「一条内联引理」**：1.2 已证它不存在。
