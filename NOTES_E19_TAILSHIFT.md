# E19 · `tailShift`：尾巴右移一格（把 terminator 位空出来）

新文件：`PvsNP/TailShift.lean`（**不动**任何已存在 `.lean`）。
验证：`lake env lean PvsNP/TailShift.lean` → `EXIT=0`；零 sorry / 零 admit；
`#print axioms` 全部 ⊆ `[propext, Quot.sound, Classical.choice]`。

## 1. 任务与结论

E18（`NOTES_E18_TAIL.md` §3）把缺口钉成「差一台 `shiftRTM` 风格的搬格机」：
`mulU` 出口是 `block ++ T`（`T` 头一格顶掉 terminator 位），要变 `block ++ hz :: T`。

E19 交付的就是这台机，**做完了，不是形状**：

| 定理 | 内容 | 前提 |
|---|---|---|
| **`tailShift_run`** | `(tailShift T.length).run (2*T.length+1) (cfS 9 L T) = cfS 0 L (hz :: T)` —— 入口 `⟨9, blockL, t0, ts⟩`（读头停尾巴首格、块在左），出口 `⟨0, L, hz, T⟩`（带子 `block ++ hz :: T`，读头回**原相对位** = 新的 `hz`），**步数 2\|T\|+1** | **无附加前提**（`T` 任意、可含 `hz`） |
| `carry_run` | 携格相（右行边写边挪）：`run (rs.length+2) ⟨eC c (rs.length+2), Lc, x, rs⟩` 的闭式 | 无 |
| `back_run` | 左行相（回到首格）：`run (pre.length+1) ⟨eB pre.length, pre ++ Lt, h, r⟩` 的闭式 | 无 |
| **`noHalt`** | 从任何 `s ≠ 0`、`s ≠ eB 0` 的状态出发，一步后状态仍 `≠ 0`（只有 `eB 0` 那一步落 `0`） | `k ≥ 1` |
| **`tailFixThenAccept_run`** | mulU 出口形 `⟨9, blockL, t0, ts⟩` → `tailShift`（`2\|T\|+1` 步）→ `streamEnd`（**2 步**吃 `hz`）→ accept：`streamEnd.run 2 (tailShift… ) = cfH 9 (hz::blockL) T`，总 `2\|T\|+3` 步、出口带子逐字 | **无** |
| `tailFixThenAccept_halted` | 上式出口确实是 `streamEnd.halted`（`accept = 9`） | 无 |
| **`seamShiftThenEval_run`** | E 侧接缝入口 → 迭代（`hIter`）→ 收尾 → accept（E18 `seamThenEval_run` 的 E19 命名版） | 一条 `hIter`（见 §4） |

`decide` 小例（`T` 长 0/1/2）全部以 `tailShift_run` 直接 `exact`，`EXIT=0`。

## 2. 机器（`ℕ` 状态，可以直接跟主线 `TM ℕ ΓH` 拼）

状态码：`9` = `go`；`0` = halt（**正好是 `streamEnd.start`**，所以出口能直接接力收尾相）；
`eC c j = 2 + 11*j + c.val` = 「携符号 `c`、还剩 `j` 格要写」；`eB j = 2 + 11*j + 10` = 「左行 `j` 格」。

用 `11` 做基数是因为 `%11=10` 那一格空着当「左行相」标志（`ΓH = Fin 10`，`c.val ≤ 9`）。
解码：`j = (s-2)/11`、`r = (s-2)%11`，`r=10` → 左行相，否则写 `toΓH r`（`toΓH c.val = c`）。

三段：
1. `go`（1 步）：读尾巴首格 `t0`，原地写 `hz`、携 `t0` 右行；
2. `carry`（`|T|` 步）：**右行边写边挪** —— 每格先写手里的符号、再把读到的收进状态，右移一格；
   最后一格（`T` 尾之后的空白）写下手里的 `T` 尾格；
3. `back`（`k-1` 步 + 1 步 halt）：左行 `k-1` 格回到首格（新的 `hz` 上）后停。

**总步数 `1 + |T| + |T| = 2|T|+1`**。

### 为什么必须记长度 / 不能靠读符号找尾巴尽头
`T` 里可以有 `hz`（本线的 `T = hw :: r`，`r` 里就是 `(mb+3)` 个 `hz` 起头），
空白 `hz` 与「带子内容之后」无法区分 ⇒ 必须显式给 `|T| = k`（`shiftRTM (W)` 同款参数化；
`ShiftTM` 的 `NOTES_E2_SHIFT` 也说了「任意 `S` 右移不可能，必须哨兵/长度」）。
这正是本机取 `tailShift (k)` 而非「无参」的原因；**这不是省事，是硬限制**。

## 3. 零前提（不是形状）
`tailShift_run` 对 **任意** `T : List ΓH`（含 `hz`/任意杂符号）成立，证明按 `List` 归纳
（`carry_run` 归纳 `rs`、`back_run` 归纳 `pre`），没有 `hs ∉ T` 之类守卫——比 `shiftRTM`
的 `hs ∉ S` 还宽：因为长度显式给，不需要哨兵。

## 4. `hIter` 缺口封到什么程度
- **机器层已封**：`tailFixThenAccept_run` —— 从 mulU 的**实际出口形** `⟨9, blockL, t0, ts⟩`
  一路到 accept，`2|T|+3` 步，出口带子逐字 `hz :: blockL` + 尾巴 `T`，**零前提**。
  也就是说 E18 §2 的实测反例（`mulU.run` 出口 `⟨9, blockL, t0, ts⟩`）**逐字命中**本定理的入口。
- **主线串联**：`seamShiftThenEval_run` 仍以 `hIter` 为显式前提（未假装迭代段免费）。
  要真正消掉 `hIter`，剩下的只是把 `runFK` 的 `mulU` 相接到本机上：在 `mulU` 出口插
  `tailShift` ⟹ `⟨9, blockL, t0, ts⟩` 先变 `⟨0, blockL, hz, T⟩`，再补一拍进 `roundInT` 口径。
  工作量现在从「一台新机」缩到「接线 + 状态 `0→9` 的一拍跳」（`TM` 层一个 redirect 状态即可）。

## 5. 还剩什么（精确）
1. `hIter` 的最终缝合：`mulU` 出口 `⟨9, …⟩` → `tailShift` → `⟨0, L, hz, T⟩` → 一步 redirect 到 `roundInT`
   （`roundInT` 的入口状态是 `0`，`streamEnd.start`；`tailShift` 出口已经是 `0`，所以
   `block ++ hz :: T` 只要再对齐 `a/hx` 前缀的**块宽**口径即可 —— 那是 `runFK` 的 `n` 块宽 = `mb+1` 那条既有限制）。
2. 若主线要「块宽 ≠ 乘数」，仍需另一台迭代器（E18 §3.2 老账，未变）。

## 6. 环境备忘
* `ℕ` 状态编码不要用 `rw` 重写裸 `k`（会连 `tailShift k` 的机器参数一起改）→ 用 `set kk := … with hkk` 先钉变量。
* `List.length (a :: l)` 是 `rfl`（`l.length + 1`），但 `l.length + 2` 与 `1 + (l.length + 1)` 只是 defeq、**不是**同形；
  拆 `run` 用「`run (n+1) = run n (step ·)` 是 `rfl`」最省，别硬 `run_add` 凑数字。
* `List.dropLast_concat` / `List.getLast_concat` 是 simp 引理，`(A ++ [a]).dropLast = A`、`getLast = a` 直接 `simp`。
* `List.dropLast_cons` 不存在（核心叫 `dropLast_cons_cons`）。
