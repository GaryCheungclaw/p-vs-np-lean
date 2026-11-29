# T38 · 具体 M 上的 codec（simx / hstep / hpre / hacc）

## 进度（第一段已绿）
`PvsNP/GradedCodec.lean`（新文件）：

### 具体机器 `eraseTM q`
状态 `Q ⊕ ES`，`ES = {p1, bk, rej}`（两相位 + 死态）：
- `p1` 右扫，经过每格写 `some false`（输入内容全丢）；
- 第一个空白 ⇒ 再写 `some false` 并左转入 `bk`；
- `bk` 左行（保持内容）；左空白 ⇒ 右移一格、进 `Sum.inl q`（accept）。

**主运行定理**：`erase_run` — `run (2|x|+2) (init x) = homeAt (inl q) (0^(|x|+1))`，**与内容无关**。
配套：`p1_run` / `bk_walk` / `p1_then_entry` / `p1_state` / `bk_state` / `erase_nonhalt`
（`∀ j < 2|x|+2` 不停机，供 `three_run` 的 `h1`）。

### 待写（第二段）
- `trivTM`（立刻停机）+ `devTM := threeTM (eraseTM q) trivTM (loopTM (B 0))`
- `cq := X + 1`（`q.eval n = n+1`，正是 `eraseTM` 吐的宽度）；`Tp x = 2|x|+4`、`tp := 2X+4`
- `dev_run`：`Tp x = (2|x|+2) + 0 + 0 + 2` 走 `DevFour.three_run` ⇒ `encR (homeAt loop.start (0^(n+1)))`
- `codec_hpre` / `codec_hstep` / `codec_hacc`（`simx x c c' := c = finEnc (encR c')`）
- `hsem_graded_full`：`hB : ∀ m, B m = B 0` 下无条件收口 `HSem j (X+1) M T`

## 关键类型（T37 给的义务，逐字）
```
simx : List Bool → Cfg (Fin k) (Fin K) → Cfg (Qb ⊕ Fin 6) (Option Bool) → Prop
hpre : ∀ x, simx x (M.run (Tp x) (M.init x)) (homeAt (loopTM (B (q.eval|x|))).start (0^(q.eval|x|)))
hstep: ∀ x c c', simx x c c' → simx x (M.step c) ((loopTM (B (q.eval|x|))).step c')
hacc : ∀ x c c', simx x c c' → (c.state = M.accept ↔ c'.state = (loopTM (B 0)).accept)
```

## 两个工程坑（已踩，记下来）
1. `List.headD/tailD` 在本仓库 Mathlib 版本里**不按定义归约**（走 `head?/tail?`）⇒ 单步引理一律写成
   `[]` / `x :: xs` 两种形状（`p1_step_some_nil` / `p1_step_some_cons` …），别用 headD/tailD。
2. `List.replicate (n+1) x` 与 `x :: List.replicate n x` 是定义等，但 `rw` 需要 `zrep_succ`；
   拼接律（`zrep m ++ x :: P = zrep (m+1) ++ P`）得自己写（`zrep_append_cons`、`zrep_append`）。
