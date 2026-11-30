# NOTES_L182 — 闭合 `COk`（`hornerTM` 唯一的未闭合前提）

文件：`PvsNP/MulVarHornerTMOk.lean`（新文件；**未改动任何已存在 `.lean`**）。

## 结论

`COk b c K a L` 对一切参数**真成立**，已证；`hornerTM_runK` 的无条件版：

```
hornerTM_runK_uncond (b c K : ℕ) (a : ℕ) (L : List ΓH) :
  (hornerTM b c (K+1)).run (runLenC b c (K+1) a) (cfS (running (K+1) mulEntry) L (hw^a ++ hx::hw^b::[hz]))
    = cfS (running 0 (Sum.inr 0)) (hz^{blankC} ++ L) (hw^{accC} ++ hx::hw^b::[hz])
```

即 `hornerTM b c (K+1)` 跑 `K+1` 轮 `n ↦ n*b+c` 精确 `runLenC` 步到接受态，**无前提**。
证明就是 `hornerTM_runK b c K a L (COk_all b c (K+1) a L)`，不复制任何证明。

## 路线（选的是「倒数第二态法」，NOTES_L177 给的第 1 条）

1. `cfH_state_eq` / `rmδ_zero` / **`step_state_zero`** / **`run_state_zero`**：
   `rmδ c 0 g = (0,g,stay)`，故态 `0` 是**吸收态**（`0 ∉ {1,2}`，不停机、stay 不动带子）。
2. **`rmδ_zero_or_ge9`** / **`step_zero_or_ge9`**：态 `≥ 9` 时一步后态 `∈ {0} ∪ [9,∞)`
   （直接 `simp only [rmδ]; repeat (first | split | omega)`；`0` 是工作终态且唯一出口）。
3. **`back_state`**：回程相（态 `11+c`）从 `hx`/`hw` 读头左行，`j ≤ m+1` 步内态恒 `11+c`。
   归纳时把读头类型参数化成 `h = hx ∨ h = hw`（第一步 `hx→hw`，之后一直 `hw`），
   避免「第一步后右带形状变了」的匹配麻烦。
4. **`penult_ge9`**（关键）：`roundMove` 跑 `roundMoveSteps m c - 1` 步时态 `= 11+c ≥ 9`。
   做法是四相端点拼接：`scan_phase ▸ emit_run ▸ approach_pos/approach_zero ▸ back_state(m+1)`
   （`c = 0` 与 `c ≥ 1` 两支，`approach_zero` / `approach_pos` 各接一次）。
   ⇒ `0` 只在**最后一步**出现。
5. **`roundMove_ge9`**：`∀ i < roundMoveSteps m c, 9 ≤ 态_i`。对 `i` 归纳：
   `i+1` 若出 `0`，由吸收（`run_state_zero` + `run_add`）得倒数第二态也 `0`，与 4 的 `11+c` 矛盾。
6. **`COk_all`**：对 `K` 归纳，每轮 `roundMove_ge9` + 尾段 `COk` 直接 `⟨·,·⟩`。

## 备注

- `dupT b = tmplReemit b = RoundMove.roundMove b`（三者定义相等），故全部引理写 `roundMove`，
  只在 `COk_all` 里 `simpa only [dupT, tmplReemit, dupTSteps, tmplReemitSteps]` 转名。
- NOTES_L177 里「`no_halt_of_endpoint` 只给 `≠1,2`、给不出 `≠0`」的卡点被绕开：不去证「不停机」，
  而是证「`0` 若出现则吸收到倒数第二态」，用定量端点 `11+c` 反证。
- 步数账不变：每轮 `mulRoundSteps a b c + 1 + dupTSteps (a*b+c) b + 1`，与 L177 一致。

## 判据

- `lake env lean PvsNP/MulVarHornerTMOk.lean` **EXIT=0**，零 `sorry` / 零 `admit`。
- `#print axioms`：`roundMove_ge9` / `COk_all` / `hornerTM_runK_uncond`
  ⊆ `[propext, Classical.choice, Quot.sound]`；`penult_ge9` ⊆ `[propext, Quot.sound]`。
- 未改任何已存在 `.lean`；未 `lake build`。
