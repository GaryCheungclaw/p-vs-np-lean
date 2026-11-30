# L242 · `encU` 的 L 符号机 — 收尾两步的**修正**（accept 缺口 = 3 步，非 2 步）

新文件：`PvsNP/MvFrontEncStack.lean`（不改任何已存在 `.lean`）。零 `sorry`/`admit`，
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（实测：`propext, Quot.sound`）。
Gate：`lake env lean PvsNP/MvFrontEncStack.lean` → EXIT=0。

## 1. 交付

| # | 名字 | 内容 | 公理 |
|---|---|---|---|
| 1 | `finTM` | 收尾机：与 `exStepTM` 逐字一致，**只在 `StPh.done` 多一个分支**——`e.a ≠ blank` 时一步把 `e.a := blank` | — |
| 2 | `finTM_blank` | `blank = blank` | 无 |
| 3 | **`fin_step_eq`** | `ph ≠ StPh.done` ⇒ `finTM.step = exStepTM.step`（逐字委托） | propext, Quot.sound |
| 4 | **`fin_run_eq_of_never_done`** | 前 `n` 步都不进 `StPh.done` ⇒ `finTM.run n = exStepTM.run n`（把 `exStep_run` 搬进 `finTM`） | 同上 |
| 5 | `exStep_ins_done_step` | `ins` 相 + `s.ph=done` ⇒ 一步翻 `StPh.done`，纸带原样 | 同上 |
| 6 | `exStep_ins_flush_done` | `ins` 相 + 延迟线 `⊥⊥⊥` + 当前格空白 ⇒ 一步把 `s.ph` 翻 `done`，原地 | 同上 |
| 7 | `fin_done_step` | `StPh.done` + `e.a ≠ blank` ⇒ 一步 `e.a:=blank`，正好撞 `accept` | 同上 |
| 8 | **`expandOneDone_tail3`** | 从 `expandOne_run` 出口 **3 步** 达 `accept`（`c ≠ none`） | 同上 |
| 9 | **`expandOneDone_run`** | 整段 `S+3` 步闭式（`S=4+1+(\|R\|+1+3)`）：出口 = `accept` + `(g::R)ᵣ ++ ⊥⊥⊥ ++ encLeft4 quad [c] ++ L` | 同上 |

`expandOneDone_run` 的 `hnd`（前 `S` 步不进 `done`）是**显式假设**，不是残留自由参数：
它就是 `Station.safe` 的逐点版（`exStep_run` 的相位轨迹 `ex→ins` 保证成立）。

## 2. 🔴 对 L237 §4 的修正（新发现）

L237 说「再 1 步进 `done`、再 1 步让 `exStepTM` 翻 `StPh.done`」= 收尾 2 步。**机检发现这不够**：

* `exStepTM.accept = ⟨⟨blank, EPh.done⟩, ⟨…,ShPh.done⟩, StPh.done⟩`，它的 `e` 槽要求 **`e.a = blank`**；
* 但 `exOne` 跑完把**读到的符号 `c` 留在 `e.a`**（`e = ⟨c, EPh.done⟩`）；
* ⇒ 即使相位翻到 `StPh.done`，只要 `c ≠ blank`，状态 **既不是 accept 也不是 reject**，
  而 `δ` 在 `StPh.done` 是恒等 ⇒ **原地空转、永不停机**。

所以：(a) 收尾是 **2 + 1 = 3 步**；(b) 第 3 步**不能**由 `exStepTM` 做——它没有清 `e.a` 的分支，
必须换机。`finTM` 就是这台机（第 1 项），且与 `exStepTM` 在一切非 `done` 相位**逐字一致**
（第 3/4 项），故已证的 `exStep_run` 原样可用（第 9 项）。

这也解释了 L237 观察到的现象「停在 `StPh.ins` 从不进 `StPh.done`」的真正原因不止 `s.ph`
（`ins3` 收尾把 `s.ph` 留在 `run`），还有 `e.a` 残留符号**导致 accept 恒不可达**这一层。

## 3. 未做（诚实口径）

1. **两趟栈机外层胶水**（读进左带 / 反向搬回）仍未做。L237 §3 的判定经本卡复核**成立**：
   `exStep` 出口 `Done ++ ⊥⊥⊥ ++ Undone ++ [⊥head]`（gap 在未处理段**左侧**、头在最右空白），
   而 `exStep` 前置要「符号右侧紧 3 空白」⇒ 单趟链不成立。本卡另外试了「正反交替 `M`/`M'`」：
   `M` 把 gap 留在 `Undone` 左侧，`M'`（镜像）把 gap 插在 `Done` 与 `blk c` **之间**，
   两趟 gap 位置不同 ⇒ 交替亦不闭合。真正的两趟须**物理反序**后正向处理（O(n²) 或带标记 O(n)），
   是 `SliceFamilyCT` 量级的构造，本卡时间盒（45 min）内未做。
2. **`Station.safe` 的完整兑现**（`hnd` 的无条件版）：需要 `ex` 相 5 步逐相 + `ins` 相
   「`run` 期间 `s.ph = run`」的加强归纳（与 `exStep_ins_run` 同构、多一个 `ph = ins ∧ s.ph = run` 合取项）。
   未做。
3. `EncFamily` 无残留参数版：其出口 `encIn` 的字母表是 `ΓH`（`encBlk`/`hornerPolyTM`/`cInF`），
   本文件只在 `Option Bool` 上做单符号件，**未触及** `ΓH` 层。

## 4. 下一步（建议）

1. 加强归纳 `exStep_ins_run_ph`（`∀ j ≤ |R|+1+3, ph = ins ∧ s.ph = run`）+ `ex` 相 5 步逐相
   ⇒ `hnd` 无条件化 ⇒ 单符号 `Station` 完整（`blank_none`/`exit`/`safe` 三字段齐）。
2. 两趟：先做 `reverseTM`（左右各一趟 `seekTM` + 写回，`run` 闭式 `2n+1` 量级），
   再拼 `expandOneDoneTM` 的逐符号链。
