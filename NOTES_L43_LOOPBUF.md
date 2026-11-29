# NOTES · L43 `oreInv` 加缓冲分量（消掉 `hloopB`）

文件：`PvsNP/EnumLoopBufInv.lean`（394 行，`EXIT=0`，零 sorry / 零新公理 / 不改任何已存在 `.lean`）
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文件尾 `#print axioms`）。

## 0 结论先行

| 交付项 | 状态 |
|---|---|
| 1 `oreInvB`（`oreInv` + 缓冲分量） | ✅ |
| 2 `oreInvB_zero` / `oreInvB_step` | ✅ **成**（结构镜像 + 缓冲分量） |
| 3 `oreInvB_exit_accepted` / `oreInvB_exit_overflow` / `oreInvB_exit` | ✅ |
| 4 `hloopB_proof` / `hloopB_all` / `hloopB_reach_end` | ✅ **`hloopB` 填掉** |

**`b` = `CleanHaltsB_O B A m b` 里那个 `b`，一位不加。`Bb = b`。没有反例。**

## 1 `b` 是显式的、且不加任何项

`B : OTM Qb (Option Bool)`，`A : List Bool → Bool`，`m : ℕ`（候选长度），
`b : ℕ`（`CleanHaltsB_O B A m b`：每个长度 `m` 的候选在 `b` 步内干净停机）。

`oreInvB B A m b c` 的定义（`oreInv` 四形态逐字不动，只加两条记录）：

```
c.buf.length ≤ b                          -- (全局) 缓冲长度 ≤ b
∧ ( 形态 1：∃ bs t i, bs.length = m ∧ i ≤ t ∧ **t ≤ b** ∧ 停机见证 ∧ 安全 ∧
                    c = wrapOCfg (B.orun A i (ohomeAt B.start bs []))
   ∨ 形态 2：计数器段（c = ⟨run j …, []⟩，缓冲空）
   ∨ 形态 3：c.cfg = homeAt (inr 4) bs（接受出口）
   ∨ 形态 4：c.cfg.state = inr 2（溢出出口） )
```

与 `oreInv` 的**唯一**两处差别：

1. 全局分量 `c.buf.length ≤ b`；
2. 形态 1 额外记 `t ≤ b`（`t` = 首次停机时刻；`oreInv` 里这个 `t` 是「随便一个停机时刻」，
   `oreInv_step` 形态 2 → 形态 1 时会从 `hc` 现取一个新的 `t'`，所以 `t ≤ b` 一直可得）。

投影：`oreInvB_imp_oreInv : oreInvB … c → oreInv … c`（只丢记录分量，形态逐字相同）。
⇒ 所有基于 `oreInv` 的下游结论（如 `loopOTM_accepts_only_on_reject`）仍可直接复用。

## 2 `oreInvB_step` 的缓冲账（逐形态）

唯一实质引理是**任意 `OTM` 单步缓冲增量 ≤ 1**（`buf_ostep_le`）及其整跑形
（`buf_orun_le`：`buf.length ≤ 初缓冲 + 步数`）。与 L41 条目 2 同证；本文件自带一份
（`buf_wr_len_le_one` / `buf_plain_len` / `buf_ostep_le` / `buf_orun_le`），因为
`SliceFamilyBudget.olean` 目前没落盘（`lake env lean` 只检查不产 olean），
不想为 20 行依赖去动别人的文件。

| 形态转移 | 缓冲长度 | 用到什么 |
|---|---|---|
| 1 → 1（`i < t`） | `(B.orun A (i+1) …).buf ≤ 0 + (i+1) ≤ t ≤ b` | `buf_orun_le` + `t ≤ b` + `i < t` |
| 1 → 2（内层接受） | `0`（`hacc` 把 `buf` 钉成 `[]`） | `loopOTM_ostep_accept` 保 `buf` |
| 1 → 3（内层拒绝） | `0`（`hrej` 把 `buf` 钉成 `[]`） | `loopOTM_ostep_reject` 保 `buf` |
| 2 → 2（计数中） | `0`（形态 2 自带 `[]`） | `loopOTM_ostep_inr`（`wr_inr ≡ none`） |
| 2 → 1（进位，下一轮） | `0`；新 `t' ≤ b` 从 `hc bs'` 现取 | `home_OCfg_eq_wrap` |
| 2 → 4（溢出） | `0` | `hstepc` 的 `[]` |
| 3 → 3 / 4 → 4（已停机） | 不变 ⇒ 用假设里的 `hbuf` | `ostep_of_halted` |

`ask` 分支（`OTM.answer`）把缓冲**清空**，所以跨候选不累积——这是「`Bb = b` 而不是 `2^m · b`」
的全部理由。

## 3 出口 / 整段

* `oreInvB_exit_accepted`：`c.cfg.state = inr 4` ⇒ `c.buf.length ≤ b` **且**形态 3 的见证
  （某个长度 `m` 的候选被内层机拒绝）。形态 1/2 与「状态 `inr 4`」冲突的两条小消解也一并证了。
* `oreInvB_exit_overflow`：`inr 2` ⇒ 缓冲 ≤ `b`。
* `hloopB_proof … K`：**枚举段跑任意 `K` 步，缓冲 ≤ `b`**（`oreInvB_all` 的全局分量）。
* `hloopB_all`：同一句的 `∀ K` 形（`chainOTMRaw` 组装要的「这段所有时刻」）。
* `hloopB_reach_end`：跑到接受出口（`⟨homeAt (inr 4) s, []⟩`）时，缓冲 ≤ `b` **且**给出见证候选
  `bs`（`s = bs`，`b` 步内被拒）——`loopOTM` 找到见证那一步要的联合形状。

## 4 与 L41 §4 的关系

L41 把 `hloopB`（枚举段缓冲 ≤ `Bb`）留作前提，`Bb = b`。本文件把这条前提**证掉**：

```
hloopB_proof … : ((loopOTM B).orun A K ⟨homeAt (inl B.start) (replicate m false), []⟩).buf.length ≤ b
```

于是 `sliceMachineOracle_bufBudget_of_segments` 里那个 `hloopB` 槽可以直接填
`hloopB_proof`（`Bb := b`），不用再加前提；`hpre` / `hloopS` 仍是 L41 的两个假设（不在本文件范围）。

**为什么这不是「自动」的**：`BufMon.not_bufBudgetRun_spamOTM` 说明 `BufBudgetRun` 不会从
「空间有界」白送；这里能拿下 `Bb = b` 靠的是 `loopOTM` 的具体结构
（`ask` 清空缓冲、计数段 `wr ≡ none`、交接保 `buf`、出口空缓冲），不是一般性原理。

## 5 坑（给后续）

* `oreInv_step` 里 `refine Or.inr (Or.inl ⟨…, ?_, …⟩)` 这种「外层构造子里嵌洞」的写法，
  在加了外层 `⟨?_, …⟩` 之后**洞的顺序不可靠**（我踩了一次：`rw` 报 `No goals`、
  实际洞落在另一个分量）。**含多个洞时改成 `exact ⟨…, …⟩` 一次填完，或用 `have` 先把分量证好。**
* 本文件的 `have hstep : … = ⟨homeAt …, []⟩ := by rw [hstep₀]` 里，**两边都是结构字面量时
  `rw` 会直接把目标关掉**，后面再接 `rfl` 就报 `No goals to be solved`。写 `rw` 收尾即可。
* `simp [h]`（把等式当 simp 引理）在 `OCfg` 上会 `maxRecDepth` 炸；用 `rw [h]` 再 `simp`。
