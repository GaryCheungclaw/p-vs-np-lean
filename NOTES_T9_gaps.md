# T9 收口的缺口清单（2026-11-26 19:5x，PolyAssemble / PolySteps / PolyInterface）

三件已交付（全绿、零 sorry、公理只有 propext / Classical.choice / Quot.sound）：

| 件 | 文件 | 关键定理 |
|---|---|---|
| 1 | `PvsNP/PolyAssemble.lean` | `polyStep_iff_exists_poly`、`seq_run_polyStep`、`polyStep_seqChain`、`not_polyStep_two_pow`、`not_polyStep_enum_loop`、七条 `*_le_quad` |
| 2 | `PvsNP/PolySteps.lean` | `stepAsteps_polyStep`、`oneStepSteps_polyStep`、`phase12Steps_polyStep`、`tail3steps_polyStep`、`tail3Lsteps_polyStep`、`perRoundSteps_polyStep`、`enumDeciderSteps_polyStep` |
| 3 | `PvsNP/PolyInterface.lean` | `exists_d_of_polyStep`、`spaceDecider_d_of_polyStep`、`exists_d_of_space_polyStep`、`spaceDecider_d_of_configFit`、`routeA_unavailable_for_enum_loop` |

`d` 的显式值（路线 A）：`d = max (q.eval 1 + q.natDegree) (p.eval 1 + p.natDegree) + 1`，
其中 `q,p` 为 `polyStep_to_poly` 给出的 `C·(X+1)^D`，故
`q.eval 1 + q.natDegree = Cq·2^Dq + Dq`。路线 B 同形（只吃空间那一支）。

---

## 缺口（按「挡住 T9 哪个字段」排）

### G1（最硬）规模量 ↔ 输入长度，全无
`W`、`|A|`、`m`、`k`、`a`、`v`、`npad`、`u`、`pad2`、`kk` 这一批都是**裸自然数参数**，
仓库里**没有任何一条定理**把它们和 `|x|` 连起来。现状：
- `StepA.stepAsteps W q k a v A ≤ 8(N+1)²`（`N` 压住 `W,|A|,k,a,v`）——`N` 是**假设**给的；
- `PolySteps` 里每条 `*_polyStep` 都要求 `hW : PolyStep W`、`hL : PolyStep (|A|)` 等——同样是**假设**。

**缺的是**：一张「decoder：输入带 → (W, |A|, m, k, …)」的**量级定理**，形状应是
`W n ≤ C·(n+1)^D`（同 `|A|`、`m`、`k`）。这属于 codec 层（`CfgCodec` / `CodeCodec` /
`Embed` 那一支），T9 不能替它假设，所以本批只做到「条件结论」。
> 没有 G1，T9 的 `d` 就只能以「假设各规模是多项式」为前提给出 —— 收口是空的。

### G2 「段步数之和 = 整趟步数」只在 `seq` 层，没接到真实机器
`PolyAssemble.seq_run_polyStep` / `polyStep_seqChain` 是 `TM.seq` 的通用形状；
但**实际整趟 decider** 是 `initWork ▸ (tryOne ▸ branch) ▸ clear ▸ count ▸ loop` 这种
多层 `branch`/嵌套 `seq`，仓库里**没有**一条「总步数 = 各段之和 + 交接头」的整链定理。
手上有的是分段的 `*_run_*`（`stepA_run_aux`、`oneStep_run`、`phase12_run_cfg_safe`、
`tail3_run`、`tail3L_run` 等）和 `TM.run_add`。
**缺的**：把 `TM.seq` 反复嵌套后步数写成 `∑` 的引理（可以纯机械地做，但要一层层对齐
`seq` 的 `hM` 前提），以及**分支**（`branch`/`cond`）两臂步数取 max 的那一条。

### G3 枚举循环的轮数 `2^m` 直接判死路线 A
`not_polyStep_enum_loop : ¬ PolyStep (fun m => 2^m·(b+2m+7))` —— 已证。真实枚举是
`2^m` 趟（`EnumLoop.enumLoop_run` 系列的轮数账），所以：
- **路线 A（`spaceDecider_d_of_polyStep`）对 T9 的真实循环不适用**；
- 必须走路 B（`spaceDecider_d_of_configFit`），其唯一附加条件是
  `steps |x| ≤ configCount k m (|x|^d + d)`。

### G4 路线 B 缺的那条纯算术：`2^m·poly(m) ≤ k(S+1)(M+1)^S`
**口径已查清（本批新发现）**：`EnumLoop` 里的 `m` 是**候选（证书）长度**，不是符号数 ——
`loop_none_poly` 的假设就是 `bs.length = m`，候选总数 `2^m`，界是
`K ≤ 2^m · (C·m^D)`（`EnumLoop.lean:1138`）。而 `SpaceSim.configCount k M S` 里的字母表因子里
the `M` 是**外层机器的符号数**（常数，由字母表合并定）。也就是说两个 `m` **不是同一个量**，
写代码时必须改一个名（建议 `SpaceSim` 侧用 `M`、候选长度用 `m`）。

于是路线 B 的条件 `steps ≤ configCount k M S` 变成纯算术：

```
2^m · (C·m^D) ≤ k · (S + 1) · (M + 1)^S，其中 S = n^d + d
```

- 只需 `S ≥ 2m`（且 `M + 1 ≥ 2`）就够：`(M+1)^S ≥ 2^{2m} ≥ 2^m · (C·m^D)`（后者对
  `m` 足够大时成立，小 `m` 并进 `d`）；
- 而 `S ≥ 2m` 就是 `n^d + d ≥ 2·m(n)` —— 与 `exists_plan_two` 同型：需要
  `m(n) ≤ poly(n)`（G1 的一部分）才能把 `d` 取大；
- 仓库里**没有**「`2^m ≤ (M+1)^S` 当 `S ≥ 2m`」这类指数不等式，也没有
  `2^m ≤ 2^{2m}`（`Nat.pow_le_pow_right` 加一点算术就能做，但现在是零）。

### G5 每步空间的多项式界（q 那一支）没有逐段版本
`PolyInterface` 的两个接口都要 `hq : PolyStep space`（或 `space` 常数的显式 `q`）。
仓库里有单步空间的**常数**界（`Cfg.space_le_of_content_le`、T6 的复制机 `space ≤ 2n+3`），
但**没有**「整趟 decider 每步用多少格 ≤ 多项式」的定理 —— 需要「格子布局账」：
表段 `tabBits ≤ |A|·W`、计数器 `2m+6`、工作区 `O(m)` 之和 ≤ `poly(n)`。
这条与 G1 同类：需要「布局长度 = 段长之和」一条 `content` 层面的不等式。

### G6 `n = 0` 的口径
`PolyStep` 用 `(n+1)^D` 故意避开 `n=0`；`SpaceAccount.space_account_poly` 的结论是
`n^D + D`，在 `n = 0` 时 `0^D = 1`（`D = 0`）或 `0`（`D ≥ 1`），`exists_plan_two` 里
`pow_add_le` 已处理。但**输入为空串**时 decider 必须也接受/拒绝正确，而各段
（`stepAsteps` 等）在 `W = |A| = 0` 时的语义**没人验过**（`#eval` 也没跑过空输入）。
这是收口时的边角，早说不亏。

---

## 结论一句话

`d` 的**算术骨架**齐了（三件全绿）：段是多项式、串联封闭、单指数 `d` 显式可得。
但 T9 要真填 `SpaceDecider.d`，还差 G1（规模 ↔ 输入长度）、G2（整链步数 = 段之和）、
G4（`2^m` 塞进 `configCount` 的纯算术）、G5（每步空间的多项式账）四条 ——
这四条都在 codec / 布局层，**不在本批的职责范围内**，但**必须先做**，否则 `d` 是空的。
