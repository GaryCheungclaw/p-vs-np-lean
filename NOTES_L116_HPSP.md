# L116 · `hPsp` 是**证否**，不是「还没填」

**交付**：`PvsNP/SliceFamilyHPsp.lean`（`lake env lean` **EXIT=0**，零 sorry / 零 admit，
公理只有 `propext` / `Classical.choice` / `Quot.sound`；未改任何已存在 `.lean`，
未碰 `SliceFamilyMv.lean` / `UniversalStep6Final.lean`）。

---

## 0. 一句话

`SliceFamilyCspHalt.hspace_normE_filled` 的 `hPsp` 槽**不可能从它自己的假设推出来**：
在 `e = 1` 上它是**假命题**，本文件给了机检证否（`not_hPsp_e_one`）。
`mv_run` 帮不上 —— 它给的是「乘法子程序跑完长什么样」，是**步数 + 终格局**，
而 `hPsp` 要的是**泛 `q` 前端整机的空间**，且 `Hof` 的 `QH` 全自由。

**结论：`hspace_normE_closed`（零槽）产不出来；剩下的不是一条槽，是一个「空间假设」。**

---

## 1. `hPsp` 的逐字形状（`SliceFamilyCspHalt.lean:181`）

```lean
(hPsp : ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).run
  (SliceFamilyFront.frontSteps (coeffsOf q) hsteps ctsteps x)
  ((SliceFamilyFront.frontTM (Hof (coeffsOf q)) CT).init x)).space ≤ x.length ^ e + e)
```

自由量：`Hof`（任意 `List ℕ → TM QH (Option Bool)`）、`CT`、`hsteps`、`ctsteps`、`e`（只要求 `1 ≤ e`）。

## 2. 为什么「从 `Station` 推」必然失败 —— 算账

`Station`（`SliceFamilyFront.lean:76`）只有一个步数字段 `p : ℕ → ℕ`，四个投影是
`blank_none` / `exit`（`p n` 步到接受态 + 出口带是 `Out n` 的**远端空白加宽版**）/ `safe`。
**没有任何一条约束「用了多少格」。**

于是仅有的两条现成机器层事实都不够：

| 事实 | 形状 | 为什么不给 `hPsp` |
|---|---|---|
| `SpaceBoundTM.run_space_le_add` | `space(run t) ≤ space(init) + t` | 步数形状。`frontSteps = unarySteps + 1 + (hsteps + 1 + ctsteps (polyEval …))`，`hsteps`/`ctsteps` 是**自由参数**，可任意大 |
| `SpaceBoundTM.run_space_le_run`（单调） | `i ≤ t ⇒ space(run i) ≤ space(run t)` | 只把「逐时刻」压成「终点」，不产生数值界 |
| `mv_run`（`SliceFamilyMv.lean:2364`） | `mvTM.run (mvSteps a b) ⟨0,[],zz,1^a Z 1^b⟩ = ⟨44,[],zz,1^a Z 1^{ab}⟩` | `mvTM` 只是 `unaryTM ▸ (H ▸ CT)` 里 `H` 的**内部零件**；`H` 在 `hPsp` 里是任意 `Hof`。它给的是**终格局**（可读空间），但只在 `mvTM` 自己的入口形状上成立 |

`SpaceBoundTM.lean` 的 §0 早就把这件事钉死了：**「空间 ≤ 初值 + 步数」不是空间界**。

## 3. 证否（机检）

构造（全部合法，`Station` 假设**能被满足**）：

* `H := trivTM`（`start = accept`，零步停机）⇒ `hsteps := fun _ => 0`，
  且 `trivTM_station`：`Station trivTM (oneEntry ·) (oneEntry ∘ polyEval coeffs) (fun _ => 0)`，
  条件只有 `∀ n, polyEval coeffs n = n`（`coeffs = [0,1]`，即 `q = X`）；
* `ctsteps := fun _ => 0`；`e := 1`；`x` 任意、`|x| ≥ 1`。

小账（`frontSteps_zero`）：
`frontSteps coeffs (fun _⇒0) (fun _⇒0) x = unarySteps x + 2`。

`frontTM = unaryTM ▸ (H ▸ CT)`，第一阶段带子与 `unaryTM` **逐格相同**
（`TM.seq_space_run_inl`），而 `unaryTM_run x` 的终带是 `⟨4, [], some false, 1^{|x|} ++ [none]⟩`
⇒ `space = 0 + 1 + (|x|+1) = |x| + 2`。

`space` 单调不降（`run_space_le_run`，`unarySteps x ≤ unarySteps x + 2`）⇒

```
space(frontSteps 时刻) ≥ |x| + 2 > |x| + 1 = |x|^1 + 1
```

这就是 `not_hPsp_e_one`：**`¬ (space ≤ x.length^1 + 1)`，对任意 `CT` 成立**
（后面的段只会让空间更大）。

⚠️ 这条证否**只用到了 `unaryTM` 一段**。所以问题不在 `CT`，而在
「把 `e` 当成自由参数、`hsteps` 当成自由参数」这个**槽的形状本身**。

## 4. 差什么（要真的填，就必须换假设）

一个**可证**的替代形态（L66 `SliceFamilyPsp.hPsp` 是它的具体版，
`hPsp` 在 `(c0,c1)` 具体前端上 `e = PspE c0 c1 csp ksp` 已机检）需要**三条空间假设**：

1. `hHsp`：`H` 从 `oneEntry n` 起步、`≤ hsteps n` 步内，`space ≤ hB n`；
2. `hCTsp`：`CT` 从**加宽后的**入口（`H` 出口的远端空白版）起步、`≤ ctsteps m` 步内，`space ≤ cB m`；
   —— 或用 `SliceFamilyPsp.run_pad_space_le` 把「加宽入口」桥回理想入口 `+ (n+1)`；
3. **统一加宽界**：`Station.exit` 只给「逐 `n` 存在 `p q`」，两台机器可以在不同 `n` 上加宽无界多格。
   L66 用 `step_pad_gap`（加宽量不随时间增长）把它钉在交界处；泛情形必须把它写成假设。

三条齐了，`frontTM` 在 `frontSteps` 步内 `space ≤ max(hB, cB) + 加宽 + 段间字节`，
再取 `e` 足够大即可。**只给 `Station` 就是不够** —— 这不是工作量问题，是命题真假问题。

## 5. 现状（槽账）

`SliceFamilyCspHalt.hspace_normE_filled` 的前提里：

| 前提 | 状态 |
|---|---|
| `hCsp_perQ` | ✅ 已证（L94） |
| `hhalt_perQ` | ✅ 已证（L94） |
| `hideal` / `hih` | ✅ 由 L90 / L80 供给 |
| **`hPsp`** | ❌ **本条证否：`e = 1` 上为假，不可从 `Station` 推出** |

⇒ 「零槽 `hspace`」在当前形状下**不存在**。要么把 `hPsp` 换成上面 §4 的三条空间假设
（然后重新装配 `hspace`，L66 已有具体版的全部零件），要么把前端机**钉死**成
`unaryTM ▸ (HTM c0 c1 ▸ CT)` 并用 L66 的 `hPsp`（那样 `hspace` 只剩 `coeffsOf q = [c0,c1]`
一条数据条件 + `hCTsp` 一条空间假设）。

后者是**最短路径**：L66 的 `hPsp` 已经机检，只差把 `coeffsOf q = [c0,c1]` 与
`e := PspE c0 c1 csp ksp` 接进 `hspace_normE_filled` 的 `e`，外加 `e + 2 ≤ normE` 的算术。
