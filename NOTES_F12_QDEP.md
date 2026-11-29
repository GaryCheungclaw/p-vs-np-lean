# NOTES_F12_QDEP — 子机**真读查询**，结论随查询变

> 文件：`PvsNP/AskQueryDep.lean`（`namespace PvsNP.AskQueryDep`，`import PvsNP.AskBranch`）
> 验证：`lake env lean PvsNP/AskQueryDep.lean` ⇒ **EXIT=0**（零 sorry / 零 admit）
> 公理实测：`qSub_run_yes/no` ⇒ `{propext}`；`qAsk_run_yes/no`、`askRoundB_depends_real`、
> `qAsk_answer` ⇒ `{propext, Quot.sound}`；`qAns_not_const` ⇒ `{propext}`。未用 `Classical.choice`。

## 1. 为什么 F11 留了这一环

`AskSingle.hangHalt_run*` 的前提是 `hbacc : ∀ r' : List Γ, (S.run b ⟨S.start,[],blank,r'⟩).state = S.accept`
（拒绝版 `hbrej : ∀ r'` 同理）：**子机结论写成「对所有查询块同一结论」**。
于是 `askRoundB_run_accept/reject` 只能表达「换一台子机 ⇒ 换结论」，
表达不了「同一条机器、答案随查询块内容变」。补齐要两件事：
(a) 一台**真扫查询块**的子机；(b) 逐查询（而非 ∀）的结论定理。

## 2. 最小真子机 `qSub`

```
QS = st | go | acc | rej          qSub : TM QS Bool, blank = false, inp = id
δ st a = (go, a, right)           -- 第一步：右移，扫进查询块（头压块首格）
δ go a = if a = true then (acc, a, stay) else (rej, a, stay)
其它   = 原地不动
```

判定性质：**查询块首符号是不是 `true`**（`Bool` 字母表里就把 `true` 当 `hw`）。
空块（头格是空白 `false`）落 `rej`。带子只读不写，左带只多一格 `[false]`。

| 定理 | 内容 | 步数 |
|---|---|---|
| `qSub_step_st` / `_nil` / `_go_true` / `_go_false` | 四步级引理 | — |
| `qSub_run_yes` | `r' = true :: rest` ⇒ `⟨acc, [false], true, rest⟩` | 2 |
| `qSub_run_no` | `r' = c :: rest`、`c ≠ true` ⇒ `⟨rej, [false], c, rest⟩` | 2 |
| `qSub_run_nil` | `r' = []` ⇒ `⟨rej, [false], false, []⟩` | 2 |

**结论真的依赖 `r'`**：`qSub.run 2 …` 的出口态随块首符号是 `acc` 还是 `rej`。

## 3. 读查询一问 `qAsk` + 依赖定理

```
qAsk tru fal = seqBranch qSub (writeAnsB tru fal false) WB.entryT WB.entryF
```

复用 F11 的 `seqBranch_run_bridgeA`（接受 ⇒ entryT ⇒ 写 `tru`）与
`seqBranch_run_bridgeR`（拒绝 ⇒ entryF ⇒ 写 `fal`），前段「两步不停机」由
`qSub_early_yes/_no/_nil` 直接喂（`j = 0 ⇒ st`、`j = 1 ⇒ go`）。

| 定理 | 内容 | 步数 |
|---|---|---|
| `qAsk_run_yes` | 块首 `true` ⇒ 出口 `⟨done, [false], tru, rest⟩` | 4 = 2+1+1 |
| `qAsk_run_no` | 块首 `c ≠ true` ⇒ 出口 `⟨done, [false], fal, rest⟩` | 4 |
| `qAsk_run_nil` | 空块 ⇒ 写 `fal` | 4 |
| **`askRoundB_depends_real`** | 同一台 `qAsk true false`、同一内层机 `qSub`：查询 `true::rest₁` 与 `c::rest₂`（`c ≠ true`）⇒ 出口头格 `true` / `false` **且不相等** | 4 |
| `dep_demo`（`example ×3`） | `by decide` 内核直算：`[true,false] ⇒ true`、`[false,false] ⇒ false`、`[] ⇒ false` | 4 |

这是 F10 `constOracle` 硬否定的正面解：答案**不是固定符号**，而是查询块的可判性质。

## 4. 接口：`qSub` 实现的是哪个答案函数

* `qAns z = match z with [] => false | b::_ => b`（写回符号 = 块首符号）。
* `qAsk_answer`：**∀ `z``，`qAsk true false` 4 步后 `∃ l r, run … = ⟨done, l, qAns z, r⟩` —— 闭式答案通道。
* `qAns_not_const`：`¬ ∃ c, ∀ z, qAns z = c` —— 正是 F10 里 `constOracle` 挡掉的那类函数，
  `qSub` 越过了它（这条是「接口」一级能拿到的正面结论）。

## 3.5 **字面**接上 `AskBranch.askRoundB`（`Fin 3` 版，`decide` 内核直算）

⚠️ 扫描方向：`Ctl.scan` 往**左**扫，所以子机看到的查询块 = `原头格 :: 原右带`（头格被退到右栈最前）。
即**查块首格 = 原头格**。所以内层机的 `inp` 必须把两个输入符号映到不同带符号
（`Fin 3`：`blank = 0`、`hw = 1`、其余 `2`）。

```
skel3 : TM (Fin 3) (Fin 3)   start = 0 = ask，一步到 ask；inp b = if b then 1 else 2
qSub3 : TM QS (Fin 3)        查块首格 = 1 ⇒ acc，否则 rej
```

| 定理 | 内容 |
|---|---|
| `askRoundB_depends_real_literal` | **同一台 `askRoundB skel3 0 qSub3 1 2`**、同一内层 `qSub3`：输入 `[true,true]` ⇒ 9 步后头格 `1`；输入 `[false,true]` ⇒ 9 步后头格 `2`（`by decide`，整链 3+2+2+1+1 = 9 步） |

公理：`{propext}`。这是 F11 §6.2 说的「最后一环」在**实例级**的闭环：
真 `askRoundB` + 真读查询的子机 ⇒ 答案随查询变。

## 5. 与 `askRoundB`/`SubAnswerSpec` 的**精确缺口**（下一棒照这个接）

0. ~~字面接 `askRoundB`~~：**实例级已闭环**（§3.5，`decide`）。一般形还需下条。
1. **`hangHalt_run*` 的逐 `r'` 版（一般形）**：
   - `AskSingle.hangHalt_pre_run` 与 `run_dispatch_sub` 已经只吃 `hb r'`（**单点**），
     `hangHalt_noHalt` 吃 `∀ r'`（`qSub` 满足：两步内不是停机态，`qSub_early_*` 就是这个）；
   - 唯一阻碍：`hangHalt_pre_run` 给的是 `∃ r'`，要把它与「带子上实际的查询块」对上。
     做法：把 `hangHalt_run` 抄成 `hangHalt_run_at (z : List Γ)`，前提加
     `hblk : (pre 态的 right) = z`（或用 `hangHalt_pre_run` 的 `∃` 反推 `= z`）。
     约 40 行，证明骨架与 `hangHalt_run` 逐字同构，只需把 `hbacc` 换成 `hbacc z`。
2. **`SubAnswerSpec` 实例**：接口正文是 `∃ s : SpaceDecider, ∀ z, acceptsInSpace s.M z (|z|^D + D) = A z`，
   其中 `acceptsInSpace` 走 `runInSpace`（带子空间计数）+ `configCount`。要做需要：
   - 把 `qSub` 移植到 `TM (Fin 4) (Fin 2)`（`Bool ≡ Fin 2`，`blank = 0`）；
   - 空间界引理：`∀ i ≤ configCount 4 2 S, (M.run i (M.init z)).space ≤ |z| + 2`（`D = 2` 够：
     `|z| + 2 ≤ |z|^2 + 2`）；靠 `TM.run_stable`（2 步就停）+ `Cfg.space` 直算；
   - 于是 `TM.runInSpace_eq_run` ⇒ `acceptsInSpaceBound = decide (run 2 态 = accept)` = `qAns z`。
   这三步约 60–90 行，本棒**没做**（时间预算内先保真机 + 依赖 + 闭式接口）。

## 6. 文件纪律

- 只新增 `PvsNP/AskQueryDep.lean`（+ 本 NOTES + `scratch/audit_F.txt` 追加）。
  `AskBranch.lean` / `AskSingle.lean` / `AskLoop.lean` / `BridgeDet.lean` 一字未改。
- 踩坑记账：`TM.step` 带 `[DecidableEq Q]` 实例参数，`show`/`simp [TM.step, hnh]` 匹配不上
  （hnh 与展开后的 `{...}.halted` 不同形）；**用 `unfold TM.step` 再 `simp [TM.halted, M, TM.move]`**。
- 另踩：`seqBranch_run_bridgeR` 的显式参数序是 `(eA) (eR) (hne) (hblank) (c0) (k) …`，
  `hne` 在 `eA/eR` **之后**（bridgeA 的 `heA1/heA2` 在 `c0,k,h1,hacc` 之后，两处不对称）。
- 验证只跑 `lake env lean PvsNP/AskQueryDep.lean`；未跑 `lake build` / `tools/gate.sh`。
  （`PvsNP/AskBranch.olean` 缺失时，先 `lake env lean -o .lake/build/lib/lean/PvsNP/AskBranch.olean PvsNP/AskBranch.lean` 生成依赖的 olean。）
