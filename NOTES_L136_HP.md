# L136 · `hp` 补完：前端步数 `frontSteps` 的常数上界（切片线最后一条数值前提）

状态：`lake env lean PvsNP/SliceFamilyFrontSteps.lean` **EXIT=0**（零 sorry / 零假定理 /
未改任何已存在 `.lean`）。

## 1. 结论

`hp` **证成了**，而且**完全白捡**（纯闭式代数，全程无增长估计）：

```lean
theorem hp_v6b (l : List ℕ) {c1 csp ksp : ℕ} (q : ℕ[X])
    (hcoeffs : PvsNP.SliceFamilyCoeffs.coeffsOf q = [0, c1]) :
    1 + (l.sum + l.length)
      + frontSteps (coeffsOf q) (fun n => hHSteps 0 c1 n)
          (ctSteps (tabOf l).length) [] + 3
    ≤ dV6 c1 csp ksp (l.flatMap CodeBits.unary)
```

无 `W`（`hp` 里 `W ∈ OracleP A` 是虚位），无 `hl` / `hCTsp` 等其它前提，只要
`coeffsOf q = [0, c1]`。文件末尾有 `example` 把 `hp_v6b` 逐字喂进
`sliceFamilyCorrectOn_v6b` 的 `hp` 槽（含 `W` 量化），机检通过 —— 即
`hp := fun W _ q hq => hp_v6b l q hq` 即可替换那条前提。

## 2. 为什么是「白捡」：四个闭式

`hp` 只在**空输入** `x = []` 上求值，所有东西都退化成常数：

| 量 | 闭式 | 依据 |
|---|---|---|
| `frontSteps … []` | `4·t + 37`，`t = l.sum + l.length` | `frontSteps_eq` + `unarySteps [] = 4` |
| `hHSteps 0 c1 0` | `= 25`（与 `c1` 无关） | `mulSteps c1 0 = 2 + 0 + 4 = 6` |
| `ctSteps L 0` | `= 4L + 6` | `ctSteps` 定义 |
| `polyEval [0,c1] 0` | `= 0` | `polyEval_pair` |

所以 `hp` 左边 `= 5·t + 41`（**常数 + 5·|tab|**，连 `c1` 都没有）。

## 3. 右边怎么盖住

`dV6 = normE [0,c1] tab + PspE 0 c1 csp ksp + 1`。新证

```lean
normE_zero_ge : 5 * tab.length + 45 ≤ normE [0, c1] tab
```

`normE_of B L t = (2B+2+t)^((L+1)·dT5) + (L+1)·dT5 + dT5`，取 `B = c1+1`、`L = 2`：

- 底数 `2B+2+t ≥ t+2`，指数 `3·dT5 ≥ 2` ⇒ `(t+2)^2 ≤ 幂项`；
- 常数尾 `3·dT5 + dT5 = 4·16417 = 65668`；
- `(t+2)^2 + 65668 ≥ 5t+45` 对**所有** `t` 成立（`t²+4t+4+65668-(5t+45) = t²-t+65627 ≥ 0`）。

于是 `5t+41 ≤ 5t+45 ≤ normE ≤ dV6`（`PspE` 根本用不上，`omega` 直接收）。

`t = |tab|` 由已有 `SliceFamilyV6B.tab_length`（`|l.flatMap unary| = l.sum + l.length`）对齐。

## 4. 文件内容（`PvsNP/SliceFamilyFrontSteps.lean`，新文件）

| 定理 | 作用 |
|---|---|
| `frontSteps_nil_eq` | `frontSteps cs hs ct [] = 5 + (hs 0 + 1 + ct (polyEval cs 0))` |
| `mulRounds_zero` | `mulRounds c1 0 P = 0`（`rfl`） |
| `hHSteps_zero` | `hHSteps 0 c1 0 = 25` |
| `ctSteps_zero` | `ctSteps L 0 = 4L + 6` |
| `five_le_pow_add` | 纯算术：`t+2 ≤ a`、`2 ≤ E` ⇒ `5t+45 ≤ a^E + 65668` |
| `normE_of_ge_five` | `2 ≤ L` ⇒ `5t+45 ≤ normE_of B L t` |
| `normE_zero_ge` | `5·|tab| + 45 ≤ normE [0,c1] tab` |
| `hp_v6b` | **`hp` 本体** |
| `example` | 逐字对齐 `sliceFamilyCorrectOn_v6b` 的 `hp` 槽 |

## 5. 实现注记

- `set_option maxRecDepth 100000`：`T5.dT5_val`（`by decide`，`routeBd 0 0 13 1`）在
  类型检查里展开很深，本仓库既有文件普遍用 `maxRecDepth 200000`（见 `BridgeFull.lean`
  等），这里 100000 已够（编译 ~10s）。
- 先手工 `lake env lean -o .lake/build/lib/lean/PvsNP/SliceFamilyV6B.olean
  PvsNP/SliceFamilyV6B.lean` 补了 `V6B` 的 olean（之前缺失），未改其源码。

## 6. 剩余前提（诚实清单）

`hp` 从此**不再是前提**。`sliceFamilyCorrectOn_v6b` 剩下的前提就是它原有的那些
（`hCTsp` / `hblank` / `hne` / `hsA` / `hsR` / `hbrW` / `hclean` / `hb` / `hWit`），
**数值类的前提已清零**。切片线的前端步数账到此闭合。
