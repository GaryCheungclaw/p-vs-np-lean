# L78 · 装配 v2：`sliceFamilyCorrect_v2` + 真实剩余清单

文件：`PvsNP/SliceFamilyV2.lean`（405 行，新增；**未改动任何已存在 .lean**）
commit：`8720b1a`（首版 loeb 通过）、`80eefa5`（`sfun` 重构）
gate：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyV2.lean`

```
EXIT=0
'PvsNP.SliceFamilyV2.pow_add_const_le' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyV2.pow_add_pow_add_le' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyV2.seq_chain_halted_of_ideal' depends on axioms: [propext, Quot.sound]
'PvsNP.SliceFamilyV2.chainTM_hCsp_pad' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyV2.sliceMachineForAll_space_all_pad' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyV2.sliceFamilyCorrect_v2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

零 sorry / 零 admit（`grep -c sorry` = 0）。前置 olean：`SliceFamilyFinal`、`SliceFamilyPsp`
原本没建，已用 `lake env lean -o ...` 建好。

---

## 0. 一句话

**`sliceFamilyCorrect_v2` 成了。** 前提里**不再有** `hspace` / `hhalt` / `hchain0` /
`hfront0` / `hnil` / `hCsp` 这六个槽——它们现在全是本文件的定理。
剩下的真实前提只有 **3 条空间/停机槽 + 2 条语言半 + 8 条接口件**（见 §3）。

---

## 1. 换掉了什么（逐条对上 L69 的清单）

| L69 前提 | v2 里 | 由谁证 | 本文件定理 |
|---|---|---|---|
| `hchain0`（零预算链不接受） | **消失** | L67 `SliceFamilyChain0.chainFront0_no_accept` | 内联（§5 `hchain0`） |
| `hfront0`（零预算前端交接） | **消失** | L72 `SliceFamilyFront0.sliceChainFront_zero_hfront0` | 内联 |
| `hnil`（`[] ∉ W`） | **消失** | L69 `hnil_of_not_rejB_all` + `hbr` + `hnotRejB` | 内联 |
| `hhalt`（整链停机） | **消失** | **§2 桥** + L76 `chainTM_ideal_halted_budget'`（经槽 3） | `seq_chain_halted_of_ideal` |
| `hCsp`（链从交接带空间） | **消失** | **§3 桥** + L76 `chainTM_space_le_dT5'`（经槽 2） | `chainTM_hCsp_pad` |
| `hspace`（整链空间） | **消失** | §4 + 上述两条 | `sliceMachineForAll_space_all_pad` |

桥的形状（§2/§3 是本轮真正的「胶水」）：

* `seq_chain_halted_of_ideal`：`ChainFront B l mOf dom P p` + 理想入口整链在 `s` 步已停
  ⇒ 复合机 `P ▸ chainTM` 在 `p x + 1 + s` 已停。证明走 `seq_run_inl` → `seq_step_accept`
  → `seq_run_inr_any`，交接带与理想入口的 `PaddedTape` 由 `run_padded` 抬成「状态沿 run 一致」。
* `chainTM_hCsp_pad`：`chainTM_space_padded_entry` 给「理想空间 + 交接带格数」，
  格数差用前端空间（`hPsp`）兜住，再一个数值吸收。

---

## 2. 顺手找到并修掉的 L69 两个空洞（**这才是本轮最大价值**）

### 2.1 纯幂槽在 `x = []` 恒假 ⇒ `_of_slots` 是空定理

`SliceFamilySpace.sliceMachineForAll_space{,_all}` 与 `sliceFamilyCorrect_final_of_slots`
的 `hPsp`/`hCsp` 是**纯幂** `|x|^e`（`he : 1 ≤ e`）。于是 `x = []` 时 `0^e = 0`，
而任何真实前端（`unaryTM` 至少写一格）空间 ≥ 1：

```
x = []  ⇒  hPsp 要证  1 ≤ 0     （假）
```

`hPsp` 是 `∀ q x`，只要有一个 `q` 满足 `1 ≤ q.eval 0`（例如 `q = X + 1`）就整条前提塌掉
⇒ **`sliceFamilyCorrect_final_of_slots` 的结论是空的**（不是假，是「什么都没证」）。
`|x| = 1` 同理（`1^e = 1`，而空间通常 ≥ 2）。

**修法**：v2 全用 `|x|^e + e`（`e ≥ 1` ⇒ 在 `n = 0,1` 上右边 ≥ 1，可满足）。
数学上等价（`e + 2 ≤ D` 的算术还在，见 `pow_add_const_le`），但**前提可满足了**。

### 2.2 `s` 是全局常数 ⇒ `hhalt` 对泛 `q` 必假

`_of_slots` 的 `hhalt` 写在**固定** `s` 上的 `frontSteps + 1 + s`。整链停机步数随
`m = q.eval |x|` 增长（L76 的预算是 `(m+1)+(l.sum+l.length)+1+((2m+2)+1+2^m·C·m^D)`），
所以对**任意大**的 `q`，不存在一个统一的 `s` 让整链停机。

**修法**：v2 把步数参数改成 `sfun : ℕ[X] → List Bool → ℕ`（`hih`/`hideal` 都按
`sfun q x` 走）。这也正是 L76 定理的形状（它的 `s` 由 `m` 显式算出）——`_of_slots`
那个全局 `s` 是 L69 抽象时压扁的。

> 结论：**L69 的 `sliceFamilyCorrect_final_of_slots` 不能直接用**；要用就用 v2。

---

## 3. 真实剩余清单（一条不虚报）

记号：`m := q.eval |x|`，`n := |x|`，`F := dT5 + e + 1`。

### 3.1 空间/停机槽（3 条，全部带 `1 ≤ q.eval |x|` 守卫）

| # | 槽（v2 里的逐字形状） | 谁能填 | 缺多少行 |
|---|---|---|---|
| A | `hPsp : 前端跑完 frontSteps 步 ≤ n^e + e`（**泛 `q`**） | **没人填过**。L66 `SliceFamilyPsp.hPsp` 只给**两系数** `q`（`HTM c0 c1`） | **180–260 行** |
| B | `hideal : ∀ j ≤ sfun q x, 理想入口整链空间 ≤ n^dT5 + dT5` | L76 `chainTM_space_le_dT5'`（形状逐字对上） | **80–140 行**（见证搬运） |
| C | `hih : 理想入口整链在 sfun q x 步已停` | L76 `chainTM_ideal_halted_budget'` | **30–60 行** |

**A 的细节**（唯一真正没证的空间件）：泛 `q` 的前端 = `unaryTM ▸ (Hof (coeffsOf q) ▸ CT)`。
需要 `Station` 的通用实例（`SliceFamilyH`/`SliceFamilyHof`/`SliceFamilyCT` 已有单点件）
+ 空间账：一元物化 `≤ 2n+3` 格，交接 `≤ n + 1 + |l.flatMap unary|` 格，Horner `≤ polyEval m` 位，
`CT` 跑 `ctsteps m` 步 `≤ csp·m + ksp`，`m = q.eval n ≤ C·n^deg q`。最后统一到 `n^e + e`
（`e := max(1, deg q · something) + 2`，取决于 `CT` 的 `csp/ksp`）。
L66 的两系数版（`SliceFamilyPsp.frontTM_space`）可以整段抄，把 `HTM c0 c1` 换成
`Hof (coeffsOf q)`，成本主要在多项式增长 `q.eval n ≤ C·n^deg` 与 `Nat.pow` 对齐。

**B/C 的细节**（同一套见证，一次包好两处都用）：

```
hacc : ∀ bs, bs.length = m → ∃ t ≤ b, B.run t (homeAt B.start bs) = homeAt B.accept bs ∧
         ∀ i < t, (run i).state ≠ accept ∧ ≠ reject        -- 每候选 ≤ b 步干净停机
k₀ : ℕ,  hk₀ : k₀ < 2^m,  s₀,  hs₀ : Count.incN k₀ (replicate m false) = some s₀
hbody : B.run t (homeAt B.start s₀) = homeAt B.reject s₀,  hsafe : ∀ i < t, …
hb : b + 2*m + 7 ≤ C*m^D      （C,D 由 hacc 的多项式界给）
```

`k₀`/`s₀` 就是「存在一个被 `B` 拒的候选」，语言半（`RejB B y`）给；`hacc` 是
「`B` 是多项式判定器」那条线（`PolyRouteB`/`spaceDecider`）。
注意 L76 用 `homeAt B.start bs`，`hclean` 用 `CleanHaltsPTB`，两者口径不同，要一段
（约 20–40 行）的 `homeAt ↔ homeBlanks` 搬运（`EnumChainTM` 里 `homeAt_padded_homeBlanks_rep` 已有）。

`sfun q x := (m+1)+(l.sum+l.length)+1+((2*m+2)+1+(2^m*(C*m^D)))`（L76 的预算），
`C`,`D` 依赖 `q` ⇒ 也放进 `sfun` 的闭包里（对 `q` 取一个显式上界即可）。

### 3.2 语言半（2 条）

| 槽 | 内容 | 状态 |
|---|---|---|
| `hbr` | `∀ W ∈ OracleP A, ∀ m y, |y| = m → (RejB B y ↔ y ∈ W)` | L69 起就是「已知件」，**未动**；这是 `OracleP` ↔ `RejB` 的对齐，属 `FinalBGS` 线的真数学 |
| `hnotRejB` | `¬ RejB B []` | 由 `hbr`（`m = 0`）+ `[] ∈ W` 的已知性质给；若 `OracleP` 里 `[] ∉ W` 那 `⊢` 一行（`hnil_of_not_rejB` 反过来） |

### 3.3 接口件（8 条，全是可以直接接实例的）

`hH`（`Hof coeffs` 的 `Station`）· `hCT`（`CT` 的 `Station`，`entryTape` 口径）·
`hblank` · `hne` · `hsA` · `hsR` · `hl` · `b`+`hclean`。

- `hH`：`SliceFamilyH`（Horner 机）/`SliceFamilyHof` 给实例；
- `hCT`：`SliceFamilyCT` 给（计数器 ▸ 输出 `entryTape B l m`）；
- `b`+`hclean`：`EnumLoop.CleanHaltsPTB` 对具体 `B` 由 `InnerOK` 线给。

---

## 4. 与任务预期的对照

任务预期「三条量级：泛 q 前端 + `CT` 站 + `hbr`」。实测：

* **泛 q 前端**（3.1-A）—— 对，是最大的那块（180–260 行）；
* **`CT` 站** —— 比我预期的轻：`hCT` 只是接口件（`SliceFamilyCT` 已给实例），
  **真正没证的是 `hPsp` 里对 `CT` 空间的那一步**，已算进 A；
* **`hbr`** —— 对，语言半的真缺口，本文件照收不填；
* **新增发现**：`hideal`/`hih` 的 L76 包装（3.1-B/C）是**新的一层**，任务里没列——
  因为 L76 的输出形状和 v2 的槽形状差一个 `m := q.eval |x|` 的实例化 + 见证打包。

**v2 的诚实总数**：`SliceFamilyCorrect` 只差 **1 个空间定理（A）+ 1 个语义打包（B/C 共用）
+ 语言半（hbr/hnotRejB）**。不再有虚槽。

---

## 5. 本文件定理清单

| 定理 | 内容 |
|---|---|
| `pow_add_const_le` | `n^e + e ≤ n^D + D`（`1 ≤ e`, `e+2 ≤ D`） |
| `pow_add_le_pow_add` | `n^e + e ≤ n^F + F`（`e ≤ F`） |
| `pow_add_pow_add_le` | `n^d + d + (n^e + e) ≤ n^F + F`（`d+e+1 ≤ F`） |
| `seq_chain_halted_of_ideal` | **停机桥**：`ChainFront` + 理想停机 ⇒ 复合机停机（`p x + 1 + s`） |
| `chainTM_hCsp_pad` | **`hCsp` 桥**：理想空间 + 带格数 ≤ `n^e+e` ⇒ 链从交接带 ≤ `n^E+E` |
| `sliceMachineForAll_space_all_pad` | **`hspace`（`+e` 槽版）**：停机后空间冻结 ⇒ 任意 `T` |
| `sliceFamilyCorrect_v2` | **主定理**（`SliceFamilyCorrect A (selOf B l Hof CT d)`） |

全部公理 `[propext, Classical.choice, Quot.sound]`。
