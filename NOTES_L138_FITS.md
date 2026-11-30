# L138 · `EngineFrameGenFits`：补上 `d0` 装得下的前提 + 帧引理装配（余两守卫未证）

新文件 `PvsNP/UniversalEngineFrameFits.lean`，不改任何已存在 `.lean`。
**零 `sorry` / 零 `admit` / 零 `native_decide` / 零假定理**；`#print axioms` 全部 ⊆
`[propext, Classical.choice, Quot.sound]`（见文件末）。

## 结论（一句话）

1. 定义了正确目标形 **`EngineFrameGenFits`** = `EngineFrameGen` 的结论 + 前提 `d0 + 1 < w`
   （逐字：`d0 + 1 < w → ∀ L g rest, 结论`）。这正是 L132 判「`EngineFrameGen` 为假」时缺的前提。
2. **完整装配证出来了**：`engineFrameGenFits_of_guards` —— 只要两条相 3b 守卫成立，
   就把「帧引理 `mapTM_run_frameS`（n = 7w）+ 7w 落点 `deltaEngine_run_at_7w` + 余 3 步
   `last_three_steps` + 簿记 `bitsList_reverse_map_eq`」拼成 `EngineFrameGenFits`。
3. **两条守卫本身没证**（诚实记账，见 §3）。它们是 `engineFrameGenFits_of_guards` 的两个假设
   `hgl`（左守卫）/ `hgr`（右守卫）——精确形式就写在定理签名里。

## §1 `d0` 前提的精确形式

`EntFits w e := (e.dst + 1 < w ∧ e.sym + 1 < w ∧ e.dir + 1 < w)`。
所以 `EntFits w ⟨q,a,d0⟩` 的第三分量就是 **`d0 + 1 < w`**（`entFits_d0_lt`）。
· L132 的机检反例 `w=3,d0=99` 正违反它；`padU_length_of_le : w ≤ n → (padU w n).length = n+1`
说明定宽失效的一般机制。

## §2 本轮证出的（全部零 sorry，已 gate）

| 名 | 内容 | 行数（约） |
|---|---|---|
| `EngineFrameGenFits` | 目标形（带 `d0+1<w` 前提） | 10 |
| `entFits_dir_lt` / `entFits_d0_lt` / `engineFrameGenFits_gives_conclusion` | `d0` 前提精确形式 + 桥接 | 12 |
| `headD_append_ne` / `mapTM6_blank` | 小工具 | 8 |
| **`deltaEngine_run_at_7w`** | 引擎在 `7w` 步的投影配置（pen-`3w-2` 版，逐字同构 L124 `deltaEngine_run_any_pen`） | 95 |
| `step6_wr_go` / `step6_wr_done` | `deltaEngine6` 的 `wr` 单步（左帧/头符号任意） | 40 |
| **`last_three_steps`** | 余 3 步显式走：写像右移 ×2 + `stay` 写 `f6(dec6 g)` 停机 | 18 |
| `bitsList_drop_last_two` / **`bitsList_reverse_map_eq`** | 簿记：`(new.map f6).reverse` 开头两项 | 30 |
| **`engineFrameGenFits_of_guards`** | 主装配（条件于两守卫） | 95 |

合计约 419 行。

## §3 相 3b 的两条守卫（唯一剩活，未证）

`engineFrameGenFits_of_guards` 的两个假设就是精确陈述（`n = 7w`、左帧 `L`、右帧 `g::rest`、
投影起点 `⟨go1 0, L.map dec6, some true, (bitsList w ⟨q,a,d0⟩).tail ++ (g::rest).map dec6⟩`）：

- **右守卫 `hgr`**：`∀ i ≤ 7w`, 若 `(run i c0).right.length = (g::rest).length` 则 `δ ≠ right`。
  等价 = 「`7w` 步内窗口右侧 `Y` 非空（`|Y| ≥ 1`）」，即头还没吃到右帧首格 `g`。
- **左守卫 `hgl`**：`∀ i ≤ 7w`, 若 `(run i c0).left.length = L.length` 则 `δ ≠ left`。
  等价 = 「`δ = left`（只发生在 `back` 相、`back q a r` 且 `r ≠ 0`）时窗口左侧非空（`|X| = r ≥ 1`）」。

### 为什么没证（卡哪）

两条守卫需要引擎的**逐相位置账**（`i ↦ 头在窗口内的位置`），本文件没有现成的「位置版」定理。
可行的两条路线（L132 建议里也提过）：

1. **按相分段**：把 `[0,7w]` 拆成 `go1/skip1/go2/skip2`（`[0,2w]` 全右移）、`skip2_true`（1 步 stay）、
   `back`（`[2w+1,4w+1]` 全左移，`|X| = 4w+1-i = r`）、`back_zero`（1 步 stay）、
   `wr`（`[4w+2,7w]` 右移，`|X| = i-(4w+2)`）。每相用 `go1_run_gen`/`skip1_run_gen`/
   `go2_run_gen`/`skip2_run_gen`/`back_run_gen`/`wr_run_any_mid` 的**部分版**给出 `|X|_i`、`|Y|_i`。
   - 右守卫：`|Y| = 3w-1-|X|`，需 `|X| ≤ 3w-2`（由上式逐相成立，`w ≥ 3`）。
   - 左守卫：`back` 相 `|X| = r`，`r ≠ 0 ⇒ |X| ≥ 1`。
   - 代价：需补 `field1`/`field2` 的**部分跑**引理（`go1_run_gen` 等已是一般步数，只差把
     `q+1`/`a` 分段点接出来），约 150–200 行、纯簿记无逻辑障碍（此即 L132 说的「一次完整的引擎轨迹位置账」）。
2. **和（`|X|+|Y| = 3w-1`）不变式 + 位置界**：也要同一份逐相 `|X|_i`。

两者都只是「量大」，不涉及新的数学障碍；(1)(2) 任一做通即可把 `hgl`/`hgr` 从假设里消掉，
得到无条件 `engineFrameGenFits_proof`。

## §4 为什么这样分解是对的（自检）

- 帧引理只能跑到 `7w`（**不能到 `7w+1`**）：在 `7w+1` 步头正在窗口第 `3w-2` 格、`Y = []`
  （右只剩右帧），而 `wr` 相此时 `δ = right` ⇒ 右守卫在 `i = 7w+1` 会**假**。故 `n = 7w`，
  余 3 步（`7w+1` 写 `3w-2` 右移、`7w+2` 写 `3w-1` 右移进帧首 `g`、`7w+3` `stay` 写 `f6(dec6 g)` 停机）显式走。
- `last_three_steps` 已机检给出这 3 步的精确落点；`bitsList_reverse_map_eq` 把左列表开头两项
  补成 `(new.map f6).reverse`。二者 + `deltaEngine_run_at_7w` + 帧引理 = 结论，全部在
  `engineFrameGenFits_of_guards` 里拼好。

## §5 gate（原始输出）

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalEngineFrameFits.lean
EXIT=0   （零 error；仅 mathlib local-changes / linter.unusedSimpArgs 提示）
# print axioms engineFrameGenFits_of_guards → [propext, Classical.choice, Quot.sound]
# print axioms deltaEngine_run_at_7w        → [propext, Classical.choice, Quot.sound]
# print axioms last_three_steps             → [propext, Classical.choice, Quot.sound]
# print axioms bitsList_reverse_map_eq      → [propext, Classical.choice, Quot.sound]
```
