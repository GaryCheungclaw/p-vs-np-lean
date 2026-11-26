# G1 结案报告：规模参数 ↔ 输入长度（2026-11-26 晚，`PvsNP/PolyGaps.lean`）

**一句话**：`W`、`|A|`、`m` 三个能落地（前两个要先补定义），`q`/`a`/`v` 被别人压住，
`k`/`npad`/`u`/`pad2`/`kk` **无定义也无约束**；因此 **T9 的 `d` 现在填不了**，
缺的不是常数，是**一份布局定义**（`decoder : 输入带 → 段长`）+ **G4 的指数算术**。

零 sorry / 零 admit；公理只有 `propext / Classical.choice / Quot.sound`（15 条主轴全查过）。

---

## 1. `W` 是编码的函数，还是裸参数？

**答：到现在为止是裸参数；但可以、也应该定义成编码的函数（本文件补上了定义）。**

证据链：

* `CfgCodec` 里 `W` 是**调用方传进来的**：`encCellW W v = o^(v+1) z w^(W-(v+2))`，
  只要求 `v + 2 ≤ W`（`encCellW_length`）。全仓库**没有**任何 `def` 或定理把某个 `W` 和输入接起来。
  `StepA.stepAIn W q k a v A L R6` 的 `W`、`L`、`R6` 都是参数。
* 它**可以**由输入定出来：格子里写的是状态号（`< k`）、符号号（`< m`）、方向码（`0/1/2`），
  所以最小合法值就是 `max (max k m) 4 + 1`。本文件定义 `cfgW s := max (max s.k s.m) 4 + 1`，
  并证明 `cfgW s ≤ |x| + 5`（`cfgW_le_input`），且三种值都写得进去
  （`cfgW_state` / `cfgW_sym` / `cfgW_dir`）。
* **`|x|` 从哪来**：输入就是 `encInput m tab y = 1^m 0 tab y`（`EnumTable.encInput_realTable_segments`），
  三段都是一元位，所以 `k`、`m`、`|tableList s| = k·m` 全都 `≤ |x|`
  （`stateSym_le_input`、`tableRows_le_input`、`candLen_le_input`）。

⚠️ **一个容易搞错的点（上一轮的任务书里也差点这么写）**：`StepA.stepAsteps` 的
`A : List (ℕ × Bool)` **不是** `tableList s`（那是 `List (ℕ × ℕ × ℕ)` 的转移表，在输入带上）。
`A` 是**被模拟配置的格区**（运行时对象，`encCfgW W q (A ++ (a,true) :: …)` 里那一串）。
所以「`|A| ≤ |x|`」**推不出来**，也不该推：`|A|` 是被模拟机器跑起来占的格数（= G5 的 `S`、
路线 B 的 `configCount`）。本文件的收口定理把它留成**唯一的外部前提**。

## 2. 几个参数能真正推成 `PolyStep`？哪几个推不出来？

| 参数 | 结论 | 定理 |
|---|---|---|
| `m`（候选长度） | `≤ |x|` ✅ | `candLen_le_input` |
| `|tableList s|`（转移表行数 = k·m） | `≤ |x|` ✅ | `tableRows_le_input` |
| `s.k`、`s.m`（状态数、符号数） | `≤ |x|`（要 `1 ≤ k`、`1 ≤ m`）✅ | `stateSym_le_input` |
| `W := cfgW s`（格宽） | `≤ |x| + 5` ✅（**先要这道定义**） | `cfgW_le_input` |
| `q`、`a`、`v`（状态号、格值） | 被几何前提压住 ⇒ `≤ W` ✅ | `qav_le_width` |
| `k`（阶段 6 抄写源长） | 几何前提 `k + 2 ≤ W - 1` 压住 ⇒ `≤ W`；**去掉前提就无界** ⚠️ | `stepAsteps_unbounded` |
| `npad`、`u`（阶段 9▸10▸11 的段长） | **无界**，`tail3_run` 对它们零前提 ❌ | `tail3steps_unbounded` |
| `pad2`、`kk` | 只有 `kk + 2 ≤ pad2`，两者都能任意大 ❌ | 同上（`kk ≤ pad2 - 2` 不封顶） |
| `|A|`（被模拟配置格数） | **不由输入决定**（= 运行时空间）❌ | 无（需 G5） |
| `rounds`（枚举趟数 = `2^m`） | **不是多项式**（`not_polyStep_enum_loop`）❌ | 已有 |

能推成 `PolyStep` 的：`m`、`|tableList s|`、`k`（状态数）、`m`（符号数）、`cfgW`、`q`/`a`/`v`（几何内）。
推不出来的：`|A|`（运行时）、`npad`/`u`/`pad2`/`kk`（布局未定义）、`rounds`（指数）。

## 3. T9 的 `d` 现在能不能填？缺的是哪一条定义？

**不能填。** 缺三样，按难易排：

1. **布局定义（缺的那一条定义）**：一个 `layout : List Bool → (npad, u, pad2, kk, A)`，
   外带一条长度账 `≤ c·(|x|+1)`。有了它，第 2 节表里最后两行立刻变 ✅
   （`|A|`、`npad`/`u`/…），`perRound_stepsOnInput` 就能**无条件**用。
   现在仓库里连「工作带的段长」这个概念都没有 —— `StepA`/`StepB` 的 run 定理全是
   「给定段长形状」的条件式，形状由调用方保证，而调用方在仓库里不存在。
2. **G4 的纯算术**：`2^m·poly(m) ≤ k·(S+1)·(M+1)^S`（`S = n^d + d`）。
   本文件已把 G1 那一半给足：`m ≤ |x|` ⇒ 取 `S ≥ 2m` 只需 `n^d + d ≥ 2n`（`d = 2` 够）。
   但 `<2^m ≤ (M+1)^S 当 S ≥ 2m>` 这条**不等式本身仓库里还没有**。
3. **G2 整链步数**：六段之和 ↔ 真实 decider 的整趟。这条是纯机械的，但不在本批范围。

**结论**：`d` 的显式值形状（`PolyInterface` 的 `max (q.eval 1 + q.natDegree) …`）**不是瓶颈**；
瓶颈是**上面第 1 条**——没有布局定义，`d` 里那几项的系数只能挂在假设上，写出来也是空的。

---

## 本文件交付的定理（`PvsNP/PolyGaps.lean`，全部机器检查）

输入层框架：`StepsOnInput`（`C·(|x|+1)^D`）、`BoundedByInput`（被长度的多项式支配）、
`stepsOnInput_quad`（把 `*_le_quad` 从参数搬到输入长度，`D = 2·D_N`）、`+`/`*`/mono 封闭。

A 档：`candLen_le_input`、`tableRows_le_input`、`stateSym_le_input`、
`cfgW` + `cfgW_state`/`cfgW_sym`/`cfgW_dir`/`cfgW_le_input`。

B 档：`qav_le_width`。

C 档（反证）：`stepAsteps_unbounded`（`k`）、`tail3steps_unbounded`（`npad`）。

收口：
* `stepA_steps_le_of_len : W ≤ n+1 → |A| ≤ n → stepAsteps W … ≤ 800·(n+1)²`（格宽显式）
* `stepA_steps_le_input : … W := max k m + 1，800·(|x|+1)²`
* `stepA_steps_le_input_cfgW : … W := cfgW s，20000·(|x|+1)²`（唯一外部前提 `|A| ≤ |x|`）
* `perRound_stepsOnInput`（每趟，输入层，`D = 2·D_N`）
* `enumTotal_stepsOnInput`（`init + rounds·perRound + tail`；`rounds = 2^m` 时不适用，见 G3）
