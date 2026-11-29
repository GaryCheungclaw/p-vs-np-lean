# T38 · 具体 M 上的 codec（simx / hstep / hpre / hacc）—— **完成**

`PvsNP/GradedCodec.lean`（新文件，535 行，零 sorry/admit，公理 ⊆ {propext, Quot.sound, Classical.choice}）。
不改任何已存在 `.lean`。

## 1. 具体机器 `eraseTM q`（擦写前缀机）
状态 `Q ⊕ ES`，`ES = {p1, bk, rej}`：

| 相位 | 行为 |
|---|---|
| `p1` | 右扫，经过每格写 `some false`（输入内容全丢） |
| 接缝 | 第一个空白 ⇒ 再写一个 `some false` 并**左转** |
| `bk` | 左行（保持内容）；遇左侧空白 ⇒ 右移一格、进 `Sum.inl q`（accept） |

已证（`namespace PvsNP.DevMachine`）：
- `erase_run`：`run (2|x|+2) (init x) = homeAt (inl q) (0^(|x|+1))` —— **与内容无关**
- `erase_nonhalt`：`∀ j < 2|x|+2` 不停机（供 `three_run` 的 `h1`）
- 相位件：`p1_run` / `bk_walk` / `p1_then_entry` / `p1_state` / `bk_state`
- 单步件：`p1_step_some_{nil,cons}` / `p1_step_none_{nil,cons}` / `bk_step_some_{nil,cons}` / `bk_step_none_{nil,cons}`
- 拼接：`zrep_succ` / `zrep_append` / `zrep_append_cons` / `homeZ_succ`

## 2. 设备机与三件义务（`namespace PvsNP.Codec`）
`devTM := threeTM (eraseTM q) trivTM (loopTM (B 0))`（`trivTM` 立刻停机 ⇒ `n₂ = n₃ = 0`，2 个接缝）
`cq := X + 1`（`q.eval n = n+1` = 擦写输出宽度）、`Tp x := 2|x|+4`、`tp := 2X+4`、`TpCodec_le`。

- `dev_run_three` / `dev_run`：`run (Tp x) (init x) = encR (homeAt loop.start 0^(q.eval|x|))`
  （`erase_run` + `DevFour.three_run` + `DevTM_init`）
- `simx eQ eΓ x c c' := c = finEnc eQ eΓ (encR c')`
- **`codec_hpre`**：`Tp x` 步后 `M` 的格局 = 环在家形的编码像（`finEnc_run` + `dev_run` + `hB`）
- **`codec_hstep`**：`M.step` 的编码像 = 环的一步（`finTM_step` + `segment_step_inr`，**无前提**）
- **`codec_hacc`**：`M.accept` ↔ 环 accept（`eQ.injective.eq_iff` + `Sum.inr.injEq`）
- **`hsem_graded_full`**：`hB : ∀ m, B m = B 0` 下**无条件**收口
  `SelfRefSem.HSem j cq M (x ↦ Tp x + LoopBudget (bb (q.eval|x|)) (q.eval|x|))`
  （走 T37 的 `hsemGraded_from_stepsync`；余下假设只有 `hG : HFlipGraded B j`、`hInner : ∀m, InnerOK (B m) m (bb m)`，
  都是关于内层机 `B` 的语义内容，不是 codec 的义务）

## 3. 为什么 `hB`（同 δ 族）是本质的
`M` 是**一台固定机**，而 `simx x` 要对的环是 `loopTM (B (q.eval |x|))` —— `m` 随 `|x|` 变。
`hstep` 要求 `M.step c = enc (loopTM (B m).step c')`，即第三步的 `δ` 必须与被对的环一致；
`m` 变化时只有 `B m` 的 `δ` 全同才可能。故 `hB` 不是偷懒，是这台固定 `M` 的**必要条件**。
（若要去掉 `hB`，得让 `M` 自己按输入长度选 `B m` —— 那是另一台机、另一份工程。）

## 4. 三个工程坑
1. `List.headD / tailD` 在本仓库 Mathlib 版本**不按定义归约**（实现走 `head?/tail?`）⇒ 单步引理一律写
   `[]` / `x :: xs` 两种形状，别用 headD/tailD。
2. `List.replicate (n+1) x` 与 `x :: List.replicate n x` 定义等，但 `rw` 不认 ⇒ 用 `zrep_succ`；
   拼接律（`zrep m ++ x :: P = zrep (m+1) ++ P`）要自己写（`zrep_append_cons`、`zrep_append`）。
3. `devTM` 必须是 `abbrev`（不是 `def`）：否则 `show`/`rw` 展不开 `threeTM` 形，`rw [hmain]` 找不到 occurrence。
   `(devTM).init x ≠ encL (encL ((eraseTM q).init x))` 在 `x` 是变量时也证不出（rfl 只在 `cases x` 后成立）⇒ 单列 `devTM_init` 并用 `rw [← ...]`。

## 5. 剩余（可选，非 codec）
- 若想要 `q := X + C(2(t+1)+1)` 那种带 `t` 的形态：把 `eraseTM` 的宽度从 `n+1` 加厚到 `n+1+2(t+1)`，
  即在 `bk` 前多写 `2(t+1)` 个 `some false`（同一个 `zrep` 机制，~30 行）。
- 语义侧（`hG` / `hInner`）本来就不是本任务的活。
