# NOTES D28：`ferryN` 串接 + 整趟 `crossAll_run` + `singleTM` 分相表

D27 的 `CrossMove.lean`（未改一字）：`ferry_run`（`2|P|+2|K|+7`）、`fin_run`（`2|P|+4`）、
`cross_run_c1`（`c=1` 任意距离）。本轮补两件一般定理 + 一台合并机。

验证：`lake env lean PvsNP/CrossAll.lean` → **0 error**；`lake env lean PvsNP/SinglePhase.lean`
→ **0 error**；零 sorry / 零 admit；未改任何已有 `.lean`（只 `git add` 新文件）。

## 1. `PvsNP/CrossAll.lean`（`ferryN` + `crossAll_run`，全绿）

* `ferryN`：`n` 条 ferry 串接。入口 `P ++ hz :: hz :: (K ++ (hw^n ++ L))`，
  出口 `(P ++ hk1^n) ++ hz :: hz :: (K ++ L)`；`P` 全 `hk1`、`K` 全 `hz`、`L ≠ []`。
  **步数 `n * (2|P| + 2|K| + n + 6)`**（= `2n|P| + 2n|K| + n² + 6n`）。
  证明结构：`ferry_run'`（把 `ferry_run` 的丑步数改写成 `2|P|+2|K|+7`）→
  「先一条 ferry（`Q := hw^n ++ L`），再用 `hz_shift` 把 `hz :: (K ++ hz :: X)` 归成
  `hz :: hz :: (K ++ X)`，然后归纳假设，最后 `append_rep` 收 `hk1` 的前缀」。
* `crossAll_run`（整趟）：`hz^d ++ hw^c ++ L` → `hw^c ++ hz^d ++ L`（`d = |K|+2`），
  形态 `run (2c+2) (enterFin (run (c*(2|K|+c+6)) ⟨0, …⟩))`；
  步数 `c*(2|K|+c+6) + (2c+2)`。
* `crossAll_steps`：上式 `= c² + 2cd + 4c + 2`（`ring`）——**D27 那组数字对上了**。
* 辅：`hz_shift`、`append_singleton`、`append_rep`、`rep_eq_cons`、`run_zero`、`ferry_run'`。

## 2. `PvsNP/SinglePhase.lean`（`singleTM` 分相表，编译通过）

δ 用「五相块 + 相内委派」：块内状态 `o+q'` 的 δ 直接取相机器 `M.δ q'` 并把输出状态平移 `o`；
平移越块（只有 `mulU`/`addU` 的 `reject = 99`）落全局停机。相接用 4 条显式规则。

| 相 | 状态块 | 相内状态（实测） | 相接 |
|---|---|---|---|
| `mulU` | `[0,10)` | 0–8 工作、9 accept | 9 → 19（rm1 起点） |
| `roundMove c` | `[10, 22+c)` | 起点 19、accept 11、reject 12、工作 `10+q'`（`q' ≤ 11+c`） | 11 → `22+c`；12 → 停机 |
| `addU` | `[22+c, 32+c)` | 起点 `22+c`、accept `31+c` | `31+c` → `41+c`（rm2 起点） |
| `roundMove n`（模板重发） | `[32+c, 44+c+n)` | 起点 `41+c`、accept `33+c`、reject `34+c` | `33+c` → `44+c+n`；`34+c` → 停机 |
| `crossTM` | `[44+c+n, 49+c+n)` | 0–4 | accept 5 永不产生（`delta_lt`） |
| 停机 | `49+c+n` | `accept = reject` | 兜底 |

单步引理 9 条（全部绿）：
`step_mulU` / `step_rm1` / `step_addU` / `step_rm2` / `step_crossN`（相内一步 = 相机器一步 + 平移）；
`switch_mulU` / `switch_rm1` / `switch_addU` / `switch_rm2`（相接，只改状态）；
`switch_rm1_rej` / `switch_rm2_rej`（拒绝侧 → 全局停机）。
每条都带**块内条件**（`q' < 12+c` 等）+ **目标在块内**（`hr`，即平移不越块）。

## 3. 新踩的坑（给下一棒）

1. **`++` 是左结合**（Lean 4）：`P ++ hz :: hz :: K ++ hw :: Q` 解析成
   `((P ++ [hz,hz]) ++ K) ++ (hw :: Q)`，和 `ferry_run` 语句里的
   `P ++ hz :: hz :: (K ++ hw :: Q)` **不是同一个项**，`rw` 匹配不上。
   ⇒ 本文件所有定理语句都写成**右嵌套显式括号**形态，跨形状一律用
   `show … = … from by simp [List.append_assoc]` 或 `hz_shift`/`append_singleton`。
2. `rw [show c = c-1+1 from …]` 会**误伤同一个 `c` 的其它出现**（`c-1` 变 `c-1+1-1`）
   ⇒ 用 `rep_eq_cons` 这类「只改目标子项」的引理，别原地换 `c`。
3. `rw`/`exact` 里的步数表达式必须**逐字**同一（`2*[].length` vs 直接写常数也不行）——
   `[] .length` 在 `rw` 里不化简，先 `show` 换掉。
4. `if_neg`/`if_pos` 已 deprecated（警告 70 条，不影响编译）；下一轮可换 `ite_eq_right/left`。

## 4. 剩下什么

1. **`singleTM` 的相间 run 定理**（真正的活）：现在只有单步；要证
   `singleTM.run (各相步数之和) ⟨0, 入口形⟩ = ⟨停机? 或下一轮入口形⟩`。
   配方：对每相用「块内不越界」归纳（形如 D27 `run_lt`）：
   `∀ n c, (singleTM n c).run k (⟨o+q', …⟩) = ⟨o + (M.run k ⟨q', …⟩).1, …⟩`，
   前提是**沿途状态都不落 accept/reject**（相机器的 `run` 不会中途 halt——`mulU`/`addU`
   各有 `_noHalt` 类引理可复用，`roundMove` 要补一条）。
2. 相四/相五之间还差**带形对账**：`roundMove n` 的出口形是否逐字等于 `crossTM` 的入口形
   `P ++ hz :: hz :: (K ++ hw :: Q)`（D27 §4 表已算过 `P = hk1^c`、`K = hz^{d-2}`，
   但 `roundMove` 出口的 `hx`/`hy` 残渣要核对）。
3. `d = 1` 变体省一步（`2j+4`）；`d = 0` 平凡。
