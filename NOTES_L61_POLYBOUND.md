# NOTES L61 · `PvsNP/OdoPolyBound.lean` 收口（步数多边形界）

状态：**文件回绿，`EXIT=0`，0 个 error、0 个文件级 warning**（304 行）。
本棒 commit：`4f699b8`（`fix(L61): OdoPolyBound 回绿 …`），上一棒被硬中断时留 2 个 error。

复跑（唯一 gate，别跑 `lake build`）：

```
cd projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/OdoPolyBound.lean        # EXIT=0，只吐 mathlib 有本地改动那条 warning
```

## 1. 两个 error 的根因与修法

| 位置 | 根因 | 修法 |
|---|---|---|
| `77:28`（`le_pow3_succ`） | `le_trans (le_pow2_succ a) (succ_le_pow3_succ a)` —— 中间那一格要的是 `(a+1)^2 ≤ (a+1)^3`，而 `succ_le_pow3_succ` 给的是 `a+1 ≤ (a+1)^3`，**接不上**（中断前写的半成品） | 新增 `pow2_le_pow3_succ a : (a+1)^2 ≤ (a+1)^3 := pow_le_pow_exp (by omega) (by norm_num)`，再 `le_trans (le_pow2_succ a) (pow2_le_pow3_succ a)` |
| `247:44`（`odoTotalSteps_le` 里的 `hd1`） | `Nat.le_mul_of_pos_right (n + 1) hnpos` 的第一个显式参数被推成「右因子」，隐式左因子按期望类型统一成 `n+1` ⇒ 得到 `n+1 ≤ (n+1)(n+1)`，要的是 `d+1 ≤ (d+1)(n+1)` | 换成不依赖参数顺序的写法：`Nat.mul_le_mul_left (d+1) (1 ≤ n+1)` + `simpa only [Nat.mul_one]` |

顺带把 `simpa using` 触发的那条 `linter.unnecessarySimpa` 也清掉了，文件现在干净。

## 2. 最终界形状（**机器真界，不是估计**）

```lean
theorem odoTotalSteps_le (d n : ℕ) :
    odoTotalSteps d n ≤ 500 * (d + 1) ^ 3 * (n + 1) ^ (d + 3)
```

**无条件**（`d`、`n` 任意，含 `n = 0`）。两个分支：

* `1 ≤ n`：`odoCopyCost ≤ 200(d+1)^3(n+1)^2` + `tickSum ≤ 12(d+1)^2(n+1)^{d+3}` + setup/wrap 粗界，`nlinarith` 总装；
* `n = 0`：`0^d - 1 = 0`（`zero_pow_sub_one`）+ `tickSum_zero`，退化成 `d+1 ≤ (d+1)^3`。

`odoTotalSteps` 的定义是 §I.2 的四段闭式，**逐项与 `odo_run_gen` 的步数式同形**
（`odoTotalSteps_eq_run` 用 `ring` 证）。所以这不是「自己编一个界」，是给真实步数配的上界。

## 3. 陈述审计（要求：不许写假界，`#print axioms` 逐条跑）

`#print axioms` 结果（全部只吃标准三条，**无 `sorryAx`**）：

```
odoTotalSteps_le        : [propext, Classical.choice, Quot.sound]
odoTotalSteps_polyStep  : [propext, Classical.choice, Quot.sound]
odoTotalSteps_exists_poly : [propext, Classical.choice, Quot.sound]
odoCopyCost_le          : [propext, Classical.choice, Quot.sound]
tickSum_odo_le          : [propext, Classical.choice, Quot.sound]
odoTotalSteps_eq_run    : [propext]
```

逐条看法：

* `odoTotalSteps_eq_run` —— 纯 `ring` 恒等式（两边是同一个多项式的不同括号），**平凡真**。
  它的「值 = 真实步数」这一层**不在**本文件，而在 `ExactBlockOdo.odo_run_gen`（精确 run 定理，
  前提 `3 ≤ d`、`2 ≤ |x|`）。本文件只是把那条闭式抄成可做算术的形状，**没有假装证明了仿真是对的**。
* `odoCopyCost_le` / `tickSum_odo_le` —— 各自都用了上游**真定理**（`copyCellA_le`、
  `copyCoreCost_le`、`copyMidCost_le`、`tickSum_le`）。`tickSum_odo_le` 的 `b < n` 前提由
  `List.replicate d 0` + `1 ≤ n` 给出，合法。
* `odoTotalSteps_polyStep` / `odoTotalSteps_exists_poly` —— 陈述**成立且不弱**：
  对每个**固定** `d`，`fun n => odoTotalSteps d n` 确实被 `500(d+1)^3·(n+1)^{d+3}` 压住。
  `PolyStep` 的 def 与 `PvsNP/PolyAssemble.lean:20`（正文里唯一那个真 def，第 20 行在 docstring 内）**逐字一致**：
  `∃ C D, ∀ n, f n ≤ C * (n + 1) ^ D`。两条互为 `⟨500(d+1)^3, d+3, …⟩` 的两种写法，都对。

结论：**没有假定理，没有假界，没有 sorry。** 唯一「松」的地方是常数与指数：

| 项 | 现有 | §I.2 原本想要的 | 差距 |
|---|---|---|---|
| `odoCopyCost` | `200(d+1)^3(n+1)^2` | ~`O(d^2 n^2)` 同阶，常数松 | 常数 |
| `tickSum` | `12(d+1)^2(n+1)^{d+3}` | `4d(n+1)^{d+1}+2` | **多 `(n+1)^2` 与一个 `(d+1)`** |
| 总 | `500(d+1)^3(n+1)^{d+3}` | `4d(n+1)^{d+1}+2` | 指数 +2 |

多出来的 `(n+1)^2` 全部来自 `tickSum_le` 的粗界（§I.2 记的老账：`2n+6 ≤ 4d^2-2d` 在大 `n` 崩）。
**形状是多项式，这个不变**；只是不是最紧的那条。任务书明确「只拿形状，不追漂亮常数」，符合。

## 4. `PolyStep` 接不接得上下游？——接得上，但还差三块

`SpaceAccount.space_account_poly` 要吃的是：

1. `t ≤ p.eval n`（某个 `p : ℕ[X]`）—— ✅ 本文件给：`odoTotalSteps_polyStep` ⇒
   `polyStep_iff_exists_poly`（`PolyAssemble`）换到 `ℕ[X]` 口径；
2. `p.eval n ≤ k * (n^D + D + 1)`（`k` = 状态数，固定 `d` ⇒ 固定 `k`）—— ✅ 结构上接得上；
3. `∀ i ≤ t, (M.run i (M.init x)).space ≤ q.eval n`（**全程带宽 max**）—— ❌ **未证**
   （`NOTES_L21_ODO.md` §I.3 的老缺口，逐相位带形归纳还没做）。

另外三条**适用范围**必须先说清（否则第 1 条就是假的用法）：

* `odo_run_gen` 要求 `3 ≤ d` 且 `2 ≤ |x|`。本文件的界**无条件**，但拿它去实例化
  「步数 = 整跑」时只能落在 `d ≥ 3, n ≥ 2`；`n ∈ {0,1}` 与 `d = 2` 走 §9/§10 的其它出口。
* `PolyStep` 是「**固定 `d`**、对输入长 `n` 多项式」。`d` 一旦随输入长增长，
  指数 `d+3` 和常数 `500(d+1)^3` 都会爆 —— 这一层**不是** `n` 的多项式。
  下游若要求「整族机器对 `d` 统一」，这条界不够（但 Odo 路线里 `d` 是归约参数、按实例固定，大概率没问题，
  接的人自己核一句）。
* 缓冲长度 `|x|^d + d` 那部分的空间账也还没算进来（属第 3 条同一块缺口）。

## 5. 下一棒（按硬缺口排序）

1. **全程带宽 max**：`∀ i ≤ 总步数, odoWidth (orun i oinit) ≤ d(n+2)+1`（§I.3）。
   现有材料：段出口界 + 段内 `tickCfgJ` 取等 + 移动账（左移不变 / 右扫进新格 +1）。
2. 把 `odoTotalSteps_polyStep` 真正推进 `SpaceDecider.d` 字段（`PolyAssemble` T9 骨架已有，缺的是 1）。
3. （可选，省钱不省事）`tickSum_le` 换进位计数口径，把 `(n+1)^{d+3}` 压成 `(n+1)^{d+1}`。

## 6. 本棒没动的文件

只改 `PvsNP/OdoPolyBound.lean`（+ 本 NOTES）。`ExactBlockOdo.lean` / `SliceFamily*.lean`
一行未碰，`lake build` / `tools/gate.sh` 没跑。
