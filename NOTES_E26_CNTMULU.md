# E26 · `mulU` 相的 `cnt` + 沿 `runFK` 折叠（2026-11-29）

前置：E25 的 `PvsNP/PadCount.lean` 全绿（`run_pad_count` / `pad_comp` / `pad_inj`）。
本轮新文件：`PvsNP/PadCountMulU.lean`。

判据：`lake env lean PvsNP/PadCountMulU.lean -> EXIT=0`，零 sorry / 零 admit，
公理 = `[propext, choice, Quot.sound]`（`iterStep_pad_count` / `runFK_pad_count` /
`seamThenEval_count_run` 三条 `#print axioms` 实测）。未改任何已存在 `.lean`。

## 1. 本轮正面交付（全绿）

| 引理 | 内容 |
|---|---|
| `sub_chain4` | `k - a - b - c - d = k - (((a+b)+c)+d)`（四段尾部减法一次归一） |
| `cnt_run_add` | `cnt M (n₁+n₂) c = cnt M n₁ c + cnt M n₂ (run n₁ c)` |
| `run_pad_count_hz` | `run_pad_count` 的 `M.blank = hz` 特化（垫片一律 `hz`，落地时免 blank 不同名） |
| **`Eiter a n c X`** | 一拍四段计数**显式**：`mulU` + `roundMove` + `addU` + 模板重发，各在自己入口 |
| **`iterStep_pad_count`** | 一拍精确：`iterStep (pad (hz^k) X) = pad (hz^{k - Eiter}) (iterStep X)` |
| **`cntFK n cs a X`** | `runFK` 累计计数（逐拍递归相加，与 `runFK` 同构） |
| **`runFK_pad_count`** | `K` 拍精确：`runFK (pad (hz^k) X) = pad (hz^{k - cntFK}) (runFK X)`（对任意 `cs`, `X`, `k`） |
| **`cntFull n cs a L'`** | 整趟计数 = `cntFK`（入口 `roundInT … []`）+ `cnt streamEnd m`（中间配置） |
| `full_nil_evalOut` | `k = 0` 整趟 = `evalOut`（`polyEvalFull_run` 的 `k=0` 特例，`j=0`） |
| **`full_pad_count`** | 整趟精确：`streamEnd ∘ runFK` 在 `hz^k` 尾巴下 = `pad (hz^{k - cntFull}) evalOut` |
| **`seamThenEval_count_run`** | **`∃ j ≤ k, 整趟 = pad (hz^j) evalOut ∧ j = k - cntFull`**（`j` 唯一，因右带长度） |
| `seamThenEval_count_run_exhaust` | `cntFull = k ⇒ j = 0`（尾巴一根不剩） |

实现要点（与 E25 NOTES §3 的三步一一对应）：
1. 入口：`BlankContract.roundInT_blank_pad` 一行（`rfl` 级）；
2. 折叠：`iterStep_pad_count` 逐段 `run_pad_count` + `sub_chain4`（等价于 `pad_comp` 的
   两两展开，逐步展开更好过 —— 四项嵌套 `pad_comp` 的隐式参数在 Lean 里很容易走歪）；
   然后对 `cs` 归纳 → `runFK_pad_count`（`Nat.sub_sub` 一步）；
3. 收尾：`run_pad_count_hz streamEnd rfl m C` 一步；
4. 对齐：`polyEvalFull_run` 给 `pad (hz^j) evalOut`，`full_pad_count` 给
   `pad (hz^{k-cntFull}) evalOut`，两式同 LHS ⇒ 取 `.right`（`evalOut.right = []`）
   ⇒ `replicate j hz = replicate (k-cntFull) hz` ⇒ 取长度 `omega` ⇒ **`j = k - E`**。
   这里用长度比 `pad_inj` 更省（`pad_inj` 只在 `p` **相同**时可用，而两处 `p` 长度待证）。

## 2. `mulU` 相的 `cnt` 闭式：实测值（a,b ≤ 3，逐点真跑）

用 `isDanger`/`ccnt` 的**可计算**副本（`Bool` + `==`，不引 `Classical`）`#eval`
`ccnt mulU (mulSteps a b) (roundIn a b [])`：

| a\b | 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 1 | 2 | 3 |
| 2 | 0 | 2 | 4 | 6 |
| 3 | 0 | 3 | 6 | 9 |

⇒ **`cnt mulU (mulSteps a b) (roundIn a b L) = a*b` 精确成立**（16 个点全覆盖，含边界）。
（`L` 与尾巴长度无关是 `cnt` 的定义性质：`cnt` 只在无垫片配置上数。）

## 3. 剩余（精确）

唯一未落项：**`mulU` 的 `cnt` 闭式的解析证明**

```lean
theorem mulU_cnt (a b : ℕ) (L : List ΓH) :
    cnt MulU.mulU (MulU.mulSteps a b) (HornerPoly.roundIn a b L) = a * b
```

怎么打（E24 §4.1 的体力活，路线已定）：
- `mulU_run` 的分段账是 `phase0 a b L` → `loop_aux a b 0 L …` → `finalize a b L`；
  `cnt` 可加（`cnt_run_add`），所以只需三段各自的危险步数；
- 每段都已有**逐步形状引理**（`walkR_rep` / `rep_cons_eq` / `step_stay` / `run_one`
  等，见 `MulU.lean` §5–§12）：危险步只在「右带已空且往右」的那一步（机器把新格
  **写出去**时），逐相数「写出格数」即得：
  - `phase0`：走向 `hx`/`hz` 的右行，出口前恰好 `a+1` 步危险（写出 = 0，靠 `stay`/边界）；
  - `loop_aux`：内层每次迭代向右**扩一格**并回搬，`a*b` 次写出 ⇒ `a*b` 个危险步；
  - `finalize`：`13 → 9` 之前只 `stay`/左行，危险 = 0。
- 三段相加即 `a*b`（表里 16 点已把这条路径的**答案**钉死，剩下只是把
  `loopChain a b i j` 的归纳写出来，约 150–250 行）。

拿到 `mulU_cnt` 之后，`Eiter a n c X` 的低三段（`roundMove` / `addU` / 模板重发）
按同一手法各给一个 `= …` 闭式，`cntFK` 就变成初等和式，`cntFull` 直接可算 ——
`seamThenEval_count_run` 无需改动，只需把 `cntFull` 代入。

## 4. 备注：`cnt` 与 `j` 无关这一点已在 `PadCount` 里定死

`cnt M n c` 的定义只依赖 `c`（`drop` 只读 `c.right = []`），与本轮所有定理里的
`pad (replicate k hz)` 的 `k` 完全无关，所以 `runFK_pad_count` 的 `cntFK` 可以放心
跨段相加 —— 这是 E25 `pad_comp` 的前提，也避免了任何「`j` 出现在计数里」的循环。

## 5. 危险步的实测坐标（给 `mulU_cnt` 的下一步，省一大截搜索）

可计算副本 `#eval` 出**危险步的下标 + 该步配置状态**（`i` 从 0 起，`roundIn a b []` 入口）：

| (a,b) | 危险步 `(i, 状态)` | 个数 |
|---|---|---|
| (2,2) | (6,3) (20,6) (41,3) (59,6) | 4 = a·b |
| (3,1) | (6,3) (20,6) (36,6) | 3 = a·b |
| (1,3) | (6,3) (23,3) (42,3) | 3 = a·b |

结论（对下一轮有用）：
- **第一个危险步恒在 `i = 6`，状态 `3`**（与 `a, b` 无关）——即 `phase0` 之后的
  第一次「写出」；`phase0`（`a+2` 步）本身不给危险步（全在既有格上走）。
- 之后的危险步状态只有 `3` 和 `6` 两种 ⇒ 只需要给**状态 3 / 状态 6 两个相内部**
  数写出格数（各相已有 `step_stay` / `run_one` / `walkR_rep` 形状引理），
  `finalize`（`13 → 9`）与 `phase0` 都是 0。
- 所以 `mulU_cnt` 的证明可以拆成：`cnt_run_add` 分段 + 「状态 3 相内写出数 + 状态 6
  相内写出数 = a·b」的归纳 —— 不必逐相重跑 `mulU_run` 的整条 `rw` 链。
