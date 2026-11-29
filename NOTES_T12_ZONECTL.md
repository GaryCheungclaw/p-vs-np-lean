# T12 · 候选区的接口契约 + `n = 0` 边角 + 严格 `noHalt`

日期：2026-11-29　文件：`PvsNP/ZoneControl.lean`（新增，不动任何已存在 `.lean`）
验证：`lake env lean PvsNP/ZoneControl.lean` → **EXIT=0**（零 sorry / 零 admit；
`CandidateZone` 缺 olean，先用 `lake env lean -o .lake/build/lib/lean/PvsNP/CandidateZone.olean PvsNP/CandidateZone.lean` 补单文件，也 EXIT=0）

## 一、判断：长度控制器**不做**，改写成接口契约（选了路 B）

`zoneTM` 是一族机器（轮数写死在 `g (t+1)`），宽度只加不减：`n → n+2(t+1)`。
「宽度停在恰好 `m`」有两种出处：

* 路 A：带上先算 `q.eval n` 当循环计数 —— 那是把 `HornerPoly` 求值机与 `Count` 二进制
  计数器接线，一整条新机器，属于下一层的活；
* **路 B（本轮采）**：契约层把轮数 `t` 当输入交出来，并用一句话绑定目标宽度。

之所以敢选 B：`zoneTM` 的轮数是常数参数、宽度线性增长、步数对 `(n+t)` 多项式，
所以「候选区生产者」的 spec 只要两半 —— **落点对**（方程）+ **代价是多项式**（上界），
不必由机内计数器背书。本文交付：

| 定理 | 内容 |
|---|---|
| **`zone_contract`** | `m = n + 2(t+1)（n ≥ 1）` ⇒ 跑 `2n+2tn+2t²+6t+4` 步，`init (1^n)` → `homeAt (Sum.inl q) (0^m)` |
| **`zone_steps_le`** | 同一条步数 `≤ 8(n+t+1)²`（多项式，`nlinarith` 一行） |
| **`zone_contract_rounds`** | 契约唯一的外部义务可反解：`m ≥ n+2` 且 `2 ∣ m-n` ⇒ `t := (m-n)/2 - 1` 满足 `m = n+2(t+1)` |

**外部义务只剩一句**：交出 `t`（或等价地：交给一个多项式求值的 `m`，且 `m-n` 为偶、
`m ≥ n+2`）。路 A 要交的也就是这一句，所以路径没有分叉，只是层次不同。

## 二、`n = 0`：空输入 **1 步 reject**（实测行为，钉成定理）

`init [] = ⟨g (t+1), [], none, []⟩`（`init_nil`），而 `zδ` 里 `(g _, none)` 落默认分支
`(rej, _, stay)` —— 空输入一格都没有，标记相位无从起步。于是：

* `zone_empty_rejects`：`run 1 (init []) = ⟨rej, [], none, []⟩`；
* `zone_empty_halts_reject`：`run 1` 已 halt 且状态是 `reject`（**不受**）。

（原先 NOTES_T11 猜「7 步首轮」，实测不成立：`1` 步就 reject。补法写在这里而不动
`CandidateZone.lean`：给 `zδ` 添一条 `(g (j+1), none) => (w (j+1), some false, right)`，
空输入即可和普通首轮同路 —— 但那是别人的文件，本轮不碰。）

## 三、严格 `noHalt`：全三级绿（`round` / `all` / `zone`）

定义：`NH M c n := ∀ k < n, ¬ M.halted (M.run k c)`（`n` = 步数，**终点那拍不算**：
终点正是 `homeAt (Sum.inl q)` = 按受态，语义就是「跑完才停」）。

技术要点 —— 唯一的坑是**终点是 accept**，`noHaltG_of_run_not_halted` 那套用不上；
出路是「拆到**倒数一步**」：

| 定理 | 内容 |
|---|---|
| `bwd_run_pre` | 回程差一步：`k+1` 步后停在 `b (j+1)`、头在 `-1` 那格空白 |
| `round_run_pre` | 一轮差一步：`2|cs|+5` 步后停在 `b (j+1)`（`round_run` 的精确前影） |
| `round_nh` | 一轮：`NH ... (2|cs|+6)`（前 `2|cs|+5` 步段段不停机 + `NH.succ` 补最后一拍） |
| **`all_nh`** | `j ≥ 1` 轮：`NH ... (2j(|cs|+1)+2j²+2j)`（步数与 `all_run` 同） |
| **`zone_nh`** | **整机：`NH (init (1^n)) (2n+2tn+2t²+6t+4)`（`n ≥ 1`）** |

小件（本文件自带，`Option Bool` 带，不依赖 `PhaseNoHalt` 的 `ΓH` 版）：
`NH.of_eq_not_halted`（终点不停机 ⇒ 沿途不停机）、`NH.one`、`NH.add`（分段拼接）、
`NH.cat`（第二段入口用运行方程给出）、`NH.succ`（补一拍）、
`zone_not_halted_inr`（`Sum.inr x`（`x ≠ rej`）永不是停机态）。

## 四、公理（实测 `#print axioms`）

`round_run_pre` / `round_nh` → `[propext, Quot.sound]`；
`all_nh` / `zone_nh` / `zone_contract` / `zone_contract_rounds` →
`[propext, Classical.choice, Quot.sound]`；`zone_empty_rejects` → `[propext]`。全在允许集内。

## 五、还剩什么（精确）

1. **路 A 的接线**（可选、非阻塞）：若真要在机内自己数，就把 `PolyEval`/`HornerPoly`
   的 `q.eval n` 结果（二进制）接到 `Count` 的自增计数器当外循环——契约已把接口收窄到
   「给 `t`」，这条是优化不是缺口。
2. **`n = 0` 的正式支持**：需改 `CandidateZone.zδ` 加一条空白转移（1 行）+ 重跑它的
   6 条定理；本轮按规不碰别人文件，行为已钉成 `zone_empty_rejects`。
3. **`zone_enough` 的宽度奇偶**：`q.eval n = n+2(t+1)` 只在 `q.eval n - n` 为偶时可行；
   `zone_contract_rounds` 已写明这个外部义务，真正的 `q` 实例化时要么挑偶差的 `q`，
   要么把一轮改成 +1（改机，另一件事）。
