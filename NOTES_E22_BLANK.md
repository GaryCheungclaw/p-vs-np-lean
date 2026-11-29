# NOTES_E22_BLANK — 空白尾巴契约（`T = replicate k hz`）落地情况

日期 2026-11-29；HEAD 基 `fee7fa0`；新文件 `PvsNP/BlankContract.lean`。
验证：`lake env lean PvsNP/BlankContract.lean` → **EXIT=0**，零 sorry / 零 admit，
公理 ⊆ `{propext, Quot.sound, Classical.choice}`（机器层两条只用 `propext`）。

## 1. 转空白机 —— 绿

`blankHead`（`Q = BH = {run, done}`，`Γ = ΓH`，`blank := hz`）：
`δ _ _ = (done, hz, Dir.stay)` —— **只写读头格、不搬格、不进左右带**。

* `blankHead_step` / `blankHead_run`：`⟨run,l,a,r⟩ → ⟨done,l,hz,r⟩`；
* `blankHead_run_succ`：`run (m+1)` 同结果（`done` 是停机点）；
* `blankHead_noHalt`：入口不停机（`run 1` 真走一步）；
* `blankHead_step_pad`：**它和 `pad` 交换** —— 尾巴一字不动（不是搬格机）；
* `decide` 两例：`[hw],hw,[hw,hz] → [hw],hz,[hw,hz]`；对已 `hz` 幂等。

## 2. 安全性（对应任务第 4 件）—— 只在「相之间」安全，块内不安全

`blankHead` 改的正是 **`mulU` 要读的那格**（E21 反例就是它：`mulU` 把乘积块写进块尾
`hz` 右侧的格子）。所以：

* ✅ **安全用法**：作为**独立的预处理相**，跑在 `polyEval` 之前（`blankHead_step_pad`
  保证它不碰尾巴、不碰左带）；
* ❌ **不安全用法**：塞进迭代内部（例如每拍在块尾改一格）——那就是把工位提前擦掉，
  等价于 E21 §5 的 `decide` 反例。`blankHead` 本身不会撞上这层，因为它只跑一步、
  且只在阶段边界调用；**但不能中途插进 `mulU/roundMove/addU` 的步序里**。

## 3. `pad` 律（`iterStep` / `runFK`）—— 绿

* `iterStep_pad`：四台机串联，空白尾巴下出口 = 无尾出口 ++ 一串空白（`∃ j ≤ k`）；
* `runFK_pad`：`K` 拍同上（归纳只用 `iterStep_pad`，不重证机器闭式）。

## 4. `hIter` 空白尾巴版 —— 绿（但是 `pad` 松弛版，重要）

`hIter_blank_pad (n cs a L' k)`：
`runFK n cs a (roundInT a n L' (replicate k hz)) = pad (replicate j hz) (roundInT (accFK…) n (hzPrefixFK ++ L') [])`，`∃ j ≤ k`。

**为什么必须是 `∃ j ≤ k`**：`TailForms.run_pad_rep` 只保证「尾巴多一串空白」，
**不保证逐字**（读头右移越出右带末格时那格空白会被「吃掉」，`step_pad_rep` 的三分支）。
所以 E20 想要的**逐字** `hIter`（`T` 逐字进出）在空白尾巴下**仍不是**现成定理；
需要额外的「跑程不越出右带末格」不变量才拿得到 `j = k`。这是精确剩余。

## 5. `hIter` 全消 —— 绿（`polyEvalFull_run`）

`polyEvalFull_run (n cs a L' k)`，**零前提**：
`∃ j ≤ k, streamEnd.run (accFK+n+3) (runFK n cs a (roundInT a n L' (replicate k hz)))
 = pad (replicate j hz) (evalOut n cs a L') ∧ halted ∧ arbSteps = iterStepsFK + (accFK+n+3)`。

收尾相没走 `polyEvalTail_run`（它要逐字 `hIter`），改走 `EvalTail.streamEndTail_run`
（**无条件**：`streamEnd` 不看 `hz` 之后的格）。所以这条链完全绕开 `hIter`。
推论 `polyEvalFull_accept`：状态 `= 9`（accept）且 halted。`decide` 小例：`n=1, cs=[], a=1, k=1`
真跑 5 步到 `9`。

## 6. 接缝改造 `seamThenEval_blank_run` —— **没做**（精确卡点）

卡点不是「忘记证」，是**几何**：`seamSh` 的出口尾巴必然是 `hw :: r`
（`⟨0, L, hz, hw^{ns+1} ++ (hz^{mb+3} ++ (hw :: r))⟩`），`roundInT` 会把它写成
`… hz :: (hw :: r)` —— **尾巴首格是 `hw`，不是空白**。所以接缝之后必须先有一次
「把尾巴首格改成 blank」的相，才轮到 `polyEval`；否则就是 E21 已判死的假命题。

要补的只有一件：**走到尾巴首格**的机器。`blankHead` 只改读头格，所以还缺

> `walkToTail_blank`：从 `cfH 0` 出发，右扫 `hw/hx` 跳过数据块、跳过块尾 `hz`，
> 在「块尾 `hz` 右侧第一格」执行 `blankHead`，**再走回左端**（需要计数器或
> 「回来时只认 `hz` 边界」的记号机）。

「走回去」是唯一的真难点：左端 `L` 任意，`cfH` 没有左界记号。两条可行路线：
(a) 计数器机（`k` 由外部步数给，走 k 步再走回 k 步）；
(b) 让 `seamSh` 出口直接带一个「回头路标」（要改 `seamSh`，属已存在文件，本轮禁碰）。
建议 (a)，且步数 `2k` 显式，不影响 `arbSteps` 的加法结构。

有了它，
`seamSh (ns+2mb+9) ▸ walkToTail_blank (2·len) ▸ polyEvalFull_run`
就是 `seamThenEval_blank_run`，尾巴喂 `replicate k hz`。

## 7. 结论速览

| 件 | 状态 |
|---|---|
| 转空白机（原地、不搬、`noHalt`、`decide`） | ✅ 绿 |
| `iterStep_pad` / `runFK_pad` | ✅ 绿 |
| `hIter` 空白尾巴版 | ✅ 绿（`∃ j ≤ k` 松弛；逐字版仍缺「不越界」不变量） |
| `polyEvalFull_run`（`hIter` 全消、步数显式） | ✅ 绿 |
| `seamThenEval_blank_run` | ❌ 缺 `walkToTail_blank`（走回左端的计数器机） |

不需要再碰的：`hIter` 的 `T ≠ []`（非空白）支 —— E21 已判决为假，永不再证。
