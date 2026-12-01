# NATURAL.md —— 屏障二（自然证明）机器检验现状

> 更新：2026-12-01 13:30　｜　口径：**只能说「用 Lean 4 形式化验证了自然证明路线的塌缩定理」**，
> 不能延伸成任何关于 P ≠ NP 的断言。

## 1. 现在最硬的那条

`PvsNP.BarrierSingle.natural_barrier_single`（`PvsNP/BarrierSingle.lean:47`，commit `a81747c`）

```lean
theorem natural_barrier_single (C : Property)
    (hcon : ConstructiveWeak C)                    -- 只要真值表算对
    (c n : ℕ) (hn : 1 ≤ n) (hnL : LargeAt C c n)   -- 只要**某一层**大
    (F : BoolSeq) (hF : F ∈ PPoly) (hnU : F n ∉ C n)  -- 只要 F 在该层逃出
    (hsec : ∀ c', SecureAgainstSmallDag C c' 1) : False  -- 从 m ≥ 1 起
```

公理：`[propext, Classical.choice, Quot.sound]`。零 `sorry` / 零新 `axiom`。

⚠️ **这条比之前报的 headline 都弱**。第三轮审计（`AUDIT3_新定理账.md`）实测发现：
`natural_barrier_both` 的 `∀ N` 只用到了 `N = 1`，`∀ f` 只用到了给定的 `F`。
所以所谓「无穷多层大」的合并前提，真正需要的只有**一层**。
本条的实现与 `natural_barrier_both_of_single` 一起把这个事实机检了。

## 2. 这条相对经典写法的放宽（都是机检的，不是口头）

| 项 | 经典写法 | 这里 | 依据 |
|---|---|---|---|
| 构造性 | `L ∈ P`（有判定器、停机） | 只要长度 `2^n` 真值表、在 `p.eval(2^n)` 步那一处算对 | `BridgeWeak.lean:48` |
| 大性 | 每一层都不小 | 无穷多层不小 | `BarrierInf.lean:41` |
| 尺寸敏感安全 | 从 `m = 0` 起 | 从 `m = 1` 起 | `BarrierFinal.lean:75` |

结论不变：**假设全部成立 ⇒ 矛盾**。

## 3. 三段链条

```
ConstructiveWeak ──┐
                   ├─→ 桥（PolyTimeBridge C K）──┐
真值表算对 ────────┘                             │
                                                 ├─→ 小 DAG 测试 ──┐
LargeInf（某层够大）──────────────────────────────┘                 │
                                                                   ├─→ False
UsefulAgainstPPoly（某层被挤）──────────────────────────────────────┤
                                                                   │
hsec（m ≥ 1 起安全）────────────────────────────────────────────────┘
```

## 4. 模块索引

| 文件 | commit | 内容 |
|---|---|---|
| `BridgeWeak.lean` | `48389c3` | `WeakDecidesInTime` / `ConstructiveWeak` / 弱版桥 |
| `NaturalNoPatch.lean` | `d914625` | `m = 0` 补丁从前提里拿掉 |
| `BarrierFinal.lean` | `98fd227` | 弱判定 + 无补丁，合并 |
| `BarrierInf.lean` | `68094b9` | **`Large` → `LargeInf`**，只要求无穷多层大 |
| `BarrierMenu.lean` | `bb8c52e` | 取舍版：`Useful` → `UsefulWeak`，代价是 `Large` 留全称 |
| `BarrierBoth.lean` | `fcef088` | `LargeInfUseful`：同一层又大又逃出（**后被审计查出 `∀N`/`∀f` 用不上**）|
| `BarrierSingle.lean` | `a81747c` | **单层头条**：只吃一层（当前最硬）|
| `AUDIT3_新定理账.md` | — | 第三轮：5 条装饰 / 7 处可弱化（含 `∀N` 只用 `N=1`）|
| `Regression.lean` | `fecb81e` | 12 条头条的签名护栏（只 `example`） |
| `AUDIT_假设账.md` | — | 第一轮审计：2 装饰 / 4 可弱化 |
| `AUDIT2_自然性质三件套.md` | — | 第二轮：`Large`→`LargeInf` 可行、`Useful` 可大弱 |
| `HEADLINES.md` | `d689ed6` | 166 条定理的公理审计表（`tools/gen_headlines.py` 生成）|

## 4.5 四个头条怎么选

| 头条 | 构造性 | 大性 | 通用性 | 适合什么时候用 |
|---|---|---|---|---|
| `no_natural_property_dag_closed_final` | 弱 | 每层 | 尾巴 | 想在论文里写「假设最少」|
| `natural_barrier_inf` | 弱 | 无穷多层 | 尾巴 | 想说明「不需要每层都大」|
| `natural_barrier_large_weakuseful` | 弱 | 每层 | 单层逃出 | 想说明「不需要尾巴」|
| `natural_barrier_both` | 弱 | 无穷多层 | 单层逃出（同一层）| 两个都想要，前提合并成一条 |

## 5. 已知的边界（**不许在对外材料里省略**）

1. **`Useful` 显得很松**（能弱到「某一层有一族逃出去」），但**真正干活的是 `hsec`**。
   别读成「屏障空了」。
2. 两条弱化（`LargeInf` + 弱 `Useful`）**不能同时上**：凑不到同一层（推理，未机检）。
3. `hsec` 的形状不能改成「只对 `c ≥ 1`」——那个改动是**等价**的，不构成改进（第一轮 §C-2）。
4. `Useful` 的弱化版还没做成定理（下一步）。
5. 全套都是「给定假设 ⇒ 矛盾」，**不蕴含 P ≠ NP**。

## 6. 对外一句话

> 我们用 Lean 4 形式化验证了自然证明路线的塌缩定理，并且把三条常用假设各自放宽了一档
> （构造性只要真值表算对、大性只要无穷多层、跳过 `m = 0`），结论仍是矛盾。
> 全部公理只有 `propext` / `Classical.choice` / `Quot.sound`。
