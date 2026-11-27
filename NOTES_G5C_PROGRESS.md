# G5c 进度（HeadTM2，2026-11-27）

分支 `g5c_261127`，起点 `ba2e497`。新文件 `PvsNP/HeadTM2.lean`（1219 行）。

## 做法：先通用件，再套用

**通用件**（`PvsNP/HeadTM2.lean` §15）：对**任意** `M : TM ℕ ΓH`、状态 `q q'`、标记 `μ`、哨兵 `σ`：

* `stepGen` / `stepGen_o` / `stepGen_stop`：机器无关的单步引理（只需 `q ≠ accept/reject`、`blank = hz`）。
* **`scanGen`**：`M.run (j+1+1) ⟨q, L, ho, o^j ++ z :: t⟩ = cfH q' (σ :: (μ^j ++ μ :: L)) t`。
  一次证明，三处套用：`scan1_gen`（状态 0 = `S` 段）、`scanK`（状态 9 = `k` 段）、`scanM`（状态 10 = `m` 段）。
  证明骨架就是原 `scan1`（对 `j` 归纳 + `rep_cons_append` 收口）。

**套用**：`headTM2 = headTM` 的 δ 原样保留（状态 0..8 一个字节没改，所以 `HeadTM.lean` 的
全部运行级引理**逐字搬迁**：`walk_*`、`eat_run`、`bk_run`、`mark_run`、`loop_iter`、`final_*`、
`loop_main`、`headTM2_read3`），只改三处：

1. `accept := 11`、`reject := 11`（老的停机态 `9` 变成「扫 `k`」状态，不再是停机态）；
2. δ 增加 `9`（`o ↦ hk1`，撞非 `o` 右移转 10）、`10`（`o ↦ hk2`，转 11）两支；
3. 新符号 `hk1 = 2`、`hk2 = 4`（`ΓH = Fin 10` 里原本没用的两个值）。

这是本轮最省的路：**老证明 900 行原样复用**，只有 `step_run` 的停机假设从 `st ≠ 9` 改成 `st ≠ 11`。

## 交付

* `headTM2_spec`（`headSteps2 S n k m` 步）：输入 `o^(S+1) z o^(n+1) z (Z ++ o^(k+1) z o^(m+1) z R)`、
  `|Z| = n+1`、`Z++R` 无 `hm` → 停机左带（右→左）
  `hk2^(m+1) z hk1^(k+1) z hm^(n+1) z hw^(n+1) hs y^(S+1)`，读头在 `R` 首格。
* `rev_left2` + `tapeBits`：左→右带子 = `y^(S+1) hs hw^(n+1) z hm^(n+1) hk1^(k+1) z hk2^(m+1) z | R`。
* `decHead2`（`decY → decW → skipM → decK → decM`）与 `decHead2_spec`、`headTM2_decodes`：
  读回 `(S, n+1, k, m, R)`（`k`/`m` 的计数块长 `k+1`/`m+1`，解码时减 1，与 `S` 的 `y^(S+1)` 同一惯例）。

## 踩的坑

1. 复制 `HeadTM.lean` 做基底时，`namespace HeadTM` 改名了但结尾的 `end HeadTM` 没改 →
   `Invalid name after end`。改名要首尾一起。
2. `scanGen` 的「撞非 `o`」前提一开始写成 `∀ g ≠ ho, δ q g = (q', σ, right)`，
   但 `headTM2` 的 9/10 状态写回的是 `g` 本身（`d9_other`），不是固定 `σ`，统一失败。
   收紧成「只需要 `δ q hz = (q', σ, right)`」（段终止符永远是 `hz`）即可，三处都能套。
3. `ne_hm_cons` 只能吃**语法上** `a :: l`，`rep (k+1) ho ++ …` 是 append，推不出来 →
   必须 `ne_hm_rep`（整块）+ `ne_hm_cons`（头一格）分步 `have` 再 `ne_hm_append` 拼。
4. `rw` 链里 `cfH_cons` 要求右带语法上是 `a :: r`：`rep (k+1) ho ++ …` 要先
   `rep_succ_append k ho …` 变成 `ho :: …`，再 `cfH_cons`，顺序不能反。
5. `decK`/`decM` 的 `if c = hk1 … else if c = hz` 的零例需要 `hz ≠ hk1`
   （`hk1 ≠ hz` 的反向要显式 `.symm` 引一条）。

## 状态

零 `sorry` / 零 `admit`；`#print axioms` 全部落在 `[propext, Quot.sound, Classical.choice]`。
阶段 B（`d, start, accept, reject, blank, inpF, inpT` 七段）**未做** —— 但它们全是纯一元段、
没有 `z` 块要跳，可以直接串 `scanGen`（每段 `j+2` 步，一个状态一对），套路同上，预计再加 ~200 行。
