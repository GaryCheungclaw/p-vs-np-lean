# L86 · 空间口径统一：`|encInput m tab 0^m|` → `|x|`（`PvsNP/SliceFamilyNorm.lean`，359 行）

gate：`lake env lean PvsNP/SliceFamilyNorm.lean` → **EXIT=0**，零 sorry / 零 admit，
13 条 `#print axioms` 只有 `propext` / `Classical.choice` / `Quot.sound`。

## 一句话结论（先说最要紧的）

* **算术桥成了**（`encInput_pow_le_of` / `polyEval_encInput_le` / `q_encInput_le`），
  `E` 显式：`E = (2B+2+t)^((L+1)·dT5) + (L+1)·dT5 + dT5`（`B` 系数和 + 1、`L` 系数表长、`t=|tab|`）。
* **但 v3 的 `hspace` 槽（`∀ q` + 固定 `d`）本身装不下**：`S n = n^d + d`
  （`sliceMachineForAll_S`，`d` 与 `q` 无关）而链要花 `X^dT5 + dT5`、`X = 2·q.eval n + 1 + |tab|`。
  反例 `q = X^(d+1)`、`n = 2` 对所有 `d` 都破（`no_uniform_norm`，已形式化）。
* 所以 `hspace` 槽**不能**按 v3 原样填。**要么改成逐 `q` 存在 `d`，要么把 `q` 限在有限族**；
  两种情况下 §3/§4 的已证桥都给得出显式 `d`/`E`。

## 1. `hspace` 槽逐字形状（`SliceFamilyHbr.lean:283`）

```lean
(hspace : ∀ (q : ℕ[X]) (x : List Bool), 1 ≤ q.eval x.length →
  ∀ t ≤ (sliceMachineForAll B l Hof CT d q).T x.length,
    (… (frontTM (Hof (coeffsOf q)) CT).seq (chainTM B l.length) … .run t …init x).space
      ≤ (sliceMachineForAll B l Hof CT d q).S x.length)
```

`sliceMachineForAll_S`：`.S n = n ^ d + d`（**rfl**，`d` 是 `sliceMachineForAll` 的参数，
不是 `q` 的函数）。左端链的输入是 `encInput m tab 0^m`、`m = q.eval |x|`（L80
`chainTM_space_le_dT5_restricted` 逐字是 `≤ (encInput …).length ^ dT5 + dT5`）。

## 2. 算术桥（正结果，已证）

| 定理 | 内容 |
|---|---|
| `polyEval_le_sum` | `polyEval cs n ≤ (cs.sum+1)·(n+1)^cs.length`（**无需**多项式度数引理） |
| `pow_le_norm_core` | `m ≤ B(n+1)^L`、`n ≥ 1` ⇒ `(2m+1+t)^dT5 + dT5 ≤ n^E + E`，`E = (2B+2+t)^((L+1)dT5) + (L+1)dT5 + dT5` |
| `encInput_pow_le_of` | 上面换成 `normE_of B L t` 的写法（定义即 `E`） |
| `polyEval_encInput_le` | 真的 `encInput`（`encInput_length` 落成 `2·polyEval+1+|tab|`） |
| `q_encInput_le` | `m = q.eval n`（`polyEval_coeffsOf` 过桥），指数 `normE (coeffsOf q) tab` |
| `chain_slot_norm` / `chain_slot_norm_q` | **L80 槽 → `|x|` 口径**：`∀ i ≤ s, sp i ≤ X^dT5 + dT5` ⇒ `∀ i ≤ s, sp i ≤ n^E + E` |

支撑引理：`pow_le_pow_exp`、`pow_le_pow_base`、`le_pow_self`、`pow_add_le_pow_mul`（都自证，
不依赖库里的命名差异）。`dT5` 只用 `PvsNP.T5.two_le_dT5`（`dT5 = 16417`）。

**`E` 的实际大小**：`q = X^(d+1)` 时 `cs = coeffsOf q = [0,…,0,1]`，`cs.sum = 1`、
`cs.length = d+2`，故 `E ≈ 5^((d+3)·16417) + …` —— 正是 §5 说它是 `d` 的指数塔的原因。

## 3. L80 槽怎么接（一行，机器无关）

```lean
chain_slot_norm_q
  (sp := fun i => ((chainTM B l.length).run i
            ((chainTM B l.length).init (encInput m tab (List.replicate m false)))).space)
  s q tab n hn
  (chainTM_space_le_dT5_restricted B m hm l hl a as htab hblank hne hb W)
```

（`m := q.eval n`、`hn : 1 ≤ n`；L80 那条的结论正是 `∀ i ≤ s, sp i ≤ X^dT5 + dT5`。）
本文件**没有** import `SliceFamilyBC2`（oleans 未建），所以上面这行是「形状对齐」的
说明而不是一条 Lean 定理 —— `chain_slot_norm*` 对**任意** `sp` 都成立，套进去即可。

## 4. 否定：`∀ q` + 单 `d` 不可能（`no_uniform_norm`，已证）

```lean
theorem no_uniform_norm :
    ¬ ∃ E : ℕ, ∀ (q : Polynomial ℕ) (n : ℕ), 1 ≤ n →
      (encInput (q.eval n) [] (List.replicate (q.eval n) false)).length ^ dT5 + dT5 ≤ n ^ E + E
```

证明核心 `two_pow_counter d : 2^d + d < (2·2^(d+1)+1)^dT5 + dT5`：
取 `q = X^(d+1)`、`x` 长 `2` ⇒ `m = 2^(d+1)`、`X = 2m+1`，
`X^dT5 ≥ 2^((d+1)dT5) ≥ 2^(2d+2) > 2^(d+1) ≥ 2^d + d`（用 `dT5 ≥ 2`）。
所以：**`S n = n^d + d`（固定 `d`）+ `∀ q` 这个组合，任何真会物化 `1^m` 的链都装不下。**

> 边界（诚实）：这里证的是**算术层**否定 —— 「槽 ⇒ 数值不等式」那一步要求
> 「链在某时刻的空间 ≥ `|encInput|`」。这是机器事实，但本仓**没有**
> 形如 `chainTM_space_ge_encInput` 的引理（L76 只有上界没有下界）。
> 所以否定只到「算术不可满足」，不到「机器级 ¬hspace」。缺的引理：一条
> **`∃ t ≤ T, |encInput| ≤ space`**（或交接时刻 `space ≥ |init|` 的单调性）。

## 5. 修法（二选一，都能用已证的桥）

* **(a) `hspace` 改成逐 `q`**：`∀ q x, ∃ d, …` —— 直接取 `d := normE (coeffsOf q) tab`
  （即 §2 的 `E`），`S n = n^d + d` 由 `sliceMachineForAll` 的 `d` 参数给出。
  代价：`sliceMachineForAll` 的 `d` 变成 `q` 的函数（签名 `(q) → SliceMachine` 里带 `d`），
  也就是 v4 的 `sliceMachineForAll' : ℕ[X] → SliceMachine` 要按 `q` 选 `d`。
* **(b) `q` 限在有限族 `Q`**：取 `B := max_{q∈Q} (cs.sum + 1)`、`L := max_{q∈Q} cs.length`、
  `t := |tab|`，用 `encInput_pow_le_of`（`B, L, t` 固定）得**一个** `E`，
  `d := E` 就填满 v3 的 `hspace`（前提是 `Q` 有限、`tab` 固定）。
  这是最小改动版：`hspace` 加前提 `q ∈ Q`（或整体改成 `∀ q ∈ Q`）。

**不建议**：把 `m = q.eval |x|` 换成 `m ≤ |x|`（`hbrW`/`hclean` 的语言半是按每长度 `m`
给的，缩口径会丢逐串对应）。本文件的桥不需要这条。

## 6. 没做的事

* 没改任何已存在的 `.lean`（只新增 `SliceFamilyNorm.lean` + 本文件）。
* 没 import `SliceFamilyBC2`（oleans 未建；§3 那行只是形状说明，不是 Lean 定理）。
* 没跑 `lake build` / `tools/gate.sh`；没碰 `SliceFamilyMv/CT/Hbr/UniversalEngineLift`。
* 没证机器级 `¬hspace`（缺 `space ≥ |encInput|` 下界引理，见 §4 边界）。
