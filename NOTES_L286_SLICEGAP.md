# NOTES_L286 · `UpspaceSliceGap`（枚举路线）执行记录 + 阻断清单

> 子线 `L286-slicegap-enum`，2026-11-30 晚。目标：造 `Collapse.lean:109` 要的那台
> `SpaceDecider`（`NP^{upspaceOracle} ⊆ PSPACE` 的机器层）。
> **结论：这台机器按现有定义造不出来；本会话交付的是「为什么」的算术内核（已绿），
> 以及三段施工逐段的缺件证据（file:line）。没有写任何假定理。**

## 1. 交付（已 commit）

`PvsNP/CollapseSliceGapEnum.lean`（约 190 行，gate `EXIT=0`，零 `sorry`）：

| 定理 | 内容 |
|---|---|
| `tagEncode_length` | `|tagEncode i z| = i + 2 + |z|` |
| `tag_index_lt` | `i < |tagEncode i z|`（⇒ 次数 `d_i < |w|`，成本上界来源） |
| `sliceAllowance` | 额度 `n^d + d`（`SpaceDecider` 口径） |
| `trunc_budget_le` | **正面**：`d_i ≤ D ⇒` 回答成本 `|z|^{d_i}+d_i ≤ |w|^D + D`（截断 oracle 才吃得下） |
| `pow_cost_core` | 纯算术：`i+2 ≤ N`、`2^D+D+1 ≤ N`、`D < d_i ⇒ (i+2+N)^D + D < N^{d_i} + d_i` |
| `exists_tag_budget_exceeds_of_unbounded` | **核心钉子**：枚举次数无上界 ⇒ 每个 `D` 都有 tag 使**精确**预算 `|z|^{d_i}+d_i` **严格超过** `|w|^D + D` |
| `degree_unbounded_enum` | `enumSpaceDecider` 次数无上界 |
| `exists_tag_budget_exceeds` | 对 `enumSpaceDecider` 的钉子 |
| `no_fixed_degree_covers_all_tags` | **不存在** `D` 使所有 tag 的精确预算塞进 `|w|^D+D` |
| `no_fixed_degree_covers_all_tagsC` | 同一结论对可计算枚举 `spaceDeciderOf` |

公理：只有 `propext / Classical.choice / Quot.sound`（`#print axioms` 已核）。

## 2. 这条钉子为什么杀掉「照 docstring 施工」的第 4 步

`Collapse.lean:96` 的施工说明第 4 步是「遇 `ask` 拿到 `w = tagEncode i z`，用
`acceptsInSpace (enumSpaceDecider i).M z (|z|^{d_i} + d_i)` 回答」。要做这件事，
执行模拟的那台 `SpaceDecider s` 必须在自己的带子上把这个判定跑出来，即它的空间
必须 ≥ 该次的**精确**预算。而：

* `s` 的次数 `s.d` 是**一个固定常数**，额度是 `|x|^{s.d} + s.d`；
* tag 里的 `d_i` **无上界**（`degree_unbounded_enum`），且 `d_i < i < |w|`；
* 于是对 `D = s.d`，`exists_tag_budget_exceeds` 给出合法的 tag，其成本
  `|z|^{d_i} + d_i` 超过 `s` 的全部额度。

再加 `ExactPrinter.padLen_printer_offByOne`（`ExactPrinter.lean:197`：
预算差一格就**换答案**）：**不能**用「把预算调小/调大凑合」的办法绕过去 ——
`acceptsInSpace` 对预算是敏感的，`SpaceInterp.lean` §7 那条「`OCfg.buf` 不计空间」
的模型缺陷正是从这里来的（oracle 侧免费、TM 侧要付钱）。

⚠️ 诚实边界：§1 的钉子证明的是「**按预算原地重跑**这条路不可能」，
**不是**「`UpspaceSliceGap` 是假命题」。要证伪需要空间层级 + 投影下不封闭的
下界论证，本仓没有、本会话也没造。用词请保持「该施工方案不可行」。

## 3. 三段施工的真实状态（都是缺件，不是懒）

### 阶段 A：算 `m = q.eval |x|`（按 `x.length` 求多项式值）
* **缺件**：`EvalPolyTM.lean:27` 明写「缺『把一元块 materialize 成 k 份』的机器」，
  Horner 每轮的「备料相」没有现成件；`EvalPolyMachine.lean` 只交了 `coeffs = [c]`
  的特例，且状态数随 `n` 增长（非一致）。
* 另外 `CertEnum.lean:30` 第 3 条：连 `chainTM` 需要的入口打印机
  （`x ↦ encInput (q.eval |x|) tab (0^m)`）都**没有**；`LenPrinter.lenPrinter` 只打 `|x|`。

### 阶段 B：枚举 `{0,1}^m`（空间复用）
* **这一段的零件是真的**：`EnumChainTM.chainTM_space_le`（`EnumChainTM.lean:247`）、
  `chainTM_space_le_accept`/`_Bacc`、`CountAll.count_all`（`count_all` 给 `2^m` 个值的
  遍历与步数账）、`CertEnum.bitCounter_space`（`≤ m+2`）。
* **接口不合**：`chainTM` 的 body 必须是 `TM Qb (Option Bool)`
  （`EnumChainTM.lean:247`），而 `(enumDecider j).M` 是 `TM (Fin k) (Fin m)` 任意字母表；
  `CertEnum.lean` 头部第 1 条点名「仓库无字母表编码桥」。
* 还有 `CertEnum` 第 2 条：`loop_found` 对可满足实例不可用（旧库缺陷，已给修好的前缀版）。

### 阶段 C：模拟 `(enumDecider j).M` + 回答 oracle
* **ask 设备已经有**：`AskDevice.SubAnswerSpec`（`AskDevice.lean:232`）+ F4 空间账
  （`AskSpace.askSpace_poly`，单次回答空间 `≤ P(n)`，一个次数吃得下）+ F5
  `AskDecider.askDecider`（真 `SpaceDecider` 封装）。**这是这条路唯一现成的一层。**
* **但它要一个「固定次数」的 oracle**：`SubAnswerSpec A D` 里的 `D` 是常数；
  §1 的 `no_fixed_degree_covers_all_tags` 说 `upspaceOracle` 没有这样的 `D`。
  ⇒ ask 设备接不上 `upspaceOracle`，只能接 `upspaceOracleTrunc D`
  （`OracleAsk.lean:117`），而 `OracleAsk.upspaceOracleTrunc_ne`（同文件 `:136`）
  证明截断**就是换掉了 `A`**（`collapseA` 变），不能拿来证原命题。
* 另外「有限状态通用模拟机」仍是未证的 `Prop`：`UniversalSim.lean:17` 的
  `UniversalSpaceSimFin`；`CollapseInlineSimImpl.lean` 的对齐判定明写
  「`UniversalSim.simTM` 连类型都对不上、一步都不模拟」。

## 4. 建议（给主线）

1. **不要再派「造 2^{q(n)} 枚举机」的线**。缺的是三处机器（材料化乘法 / 字母表桥 /
   有限状态通用模拟）× 一处算术硬伤（§2），不是工时问题。
2. 走 `HANDOFF_20261130_2115.md` §4 的 TQBF 路线：`P^TQBF ⊆ PSPACE` 的 oracle 是
   **固定语言**，其判定器次数固定 ⇒ 正好落在 `trunc_budget_le` / `askSpace_poly`
   吃得下的那一档；`spaceDeciderOf` 可计算枚举已绿（`SpaceEnum`）。
3. 若要保留「枚举路线」的一句话结论，用 §1 的 `no_fixed_degree_covers_all_tags`
   作为书面否证依据，别再重开。
4. 口径不变：只说「Lean 4 形式化了 BGS 方向的塌缩（条件版）」，不说 P ≠ NP。

## 5. 复跑

```
cd ~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/CollapseSliceGapEnum.lean > /tmp/sge.log 2>&1; echo EXIT=$?
# EXIT=0；#print axioms 只有 propext / Classical.choice / Quot.sound
```
