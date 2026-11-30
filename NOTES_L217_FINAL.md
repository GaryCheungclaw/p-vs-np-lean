# L217 · 收尾：纯列表代数 + 终机装配（`hland` 单点收口）

**文件**：`PvsNP/MulVarPolyFinal3.lean`（新，未改任何已存在 `.lean`）
**Gate**：`lake env lean PvsNP/MulVarPolyFinal3.lean` → EXIT=0，零 sorry/admit。
**公理**：6 条全部 ⊆ `{propext, Classical.choice, Quot.sound}`（逐条 `#print axioms` 已写进文件尾）。

前置：`MulVarPolyFinal2.olean` 原先缺失，本卡先用
`lake env lean -o .lake/build/lib/lean/PvsNP/MulVarPolyFinal2.olean PvsNP/MulVarPolyFinal2.lean`
补齐（EXIT=0，仅有 linter 警告，无错）。

## 交付（6 条，全真定理）

| 定理 | 内容 |
|---|---|
| `cfS_right_rep` | `(cfS q L (hw^m ++ hx::rest)).right = if m=0 then rest else hw^(m-1) ++ hx::rest`（`cases m <;> rfl`） |
| `align_left` | 左带逐字对齐（纯列表代数，见下） |
| `hornerPoly_front_station_land` | 前段 `Station`，`Out := tap (bz … (padCfg … iF jF))`，**`hout` 用 `paddedTape_refl` 填死**，只剩 `hland` |
| `mvEraseFin_back_station_land` | 后段同上，只剩 `hland` |
| `mulPolyPolyEraseFin` | 终机 `mulPolyTM (hornerPolyTM (c::cs') b) (mvEraseFin b) encBlk decBlk` |
| `mulPolyPolyEraseFin_station` | 两段 `Station` ⇒ 终机 `Station`，步数 `p n + 1 + q n`（`mulPoly_station_block`） |
| `mulVarPoly_final` | 终机整条 `run` 等式 + 出口 `PaddedTape`（`mulPoly_run`） |

## `align_left` 的口径（接手卡直接用）

```
theorem align_left (L : List ΓH) (k iF NB : ℕ) (hNB : NB ≤ iF) :
    hz :: ((List.replicate k hz ++ L ++ List.replicate (iF - NB) hz)
        ++ List.replicate NB hz)
      = List.replicate (k + 1) hz ++ L ++ List.replicate iF hz
```
即「前段出口左带 `hz^{k+1} ++ L`，再右端陪补 `iF`」= 「后段入口 `cfH 0 (hz :: P')`，
其中 `P' = hz^k ++ L ++ hz^{iF-NB}`，再右端陪补 `NB`」。需要 `blankR = k+1`（**非空**，
从 `blockSim_run_aux … (N+NB+1) N` 的 `iF,jF ≥ NB+1` 与 `blankR ≥ 1` 拿）与 `NB ≤ iF`。
证明：`List.replicate_succ + cons_append + append_assoc + replicate_add`（`hNB'`）。

## 仍剩的唯一实质义务：`hland`（两边各一条）

前 / 后 `Station` 现在只剩 `hland` 一个假设，形状已在两个 `_land` 定理里逐字写死。
下一卡要证的正是：

1. **前段 `hland`**：`run (11*nF) (bz H (padCfg H (cInF …) (P n) (P n))) = bz H (padCfg H (run nF (cInF …)) (iF n) (jF n))`。
   前提 `P n = nF + NB + 1`（§8 第 2 点），由 `blockSim_run_aux` 逐块不变式给出
   `iF, jF ≥ NB+1`，再用 `runF_shape` 的出口带 + `cfS_right_rep` / `cfS_head_rep` /
   `align_left` 拼出**逐字相等**（`p=q=0`）。
2. **后段 `hland`**：`cInB` 入口左 `hz :: P'`，`P' := hz^k ++ L ++ hz^{iF-NB}`；
   右带 `hw^{valR} ++ hx :: hw^b ++ hz^{cc}`（`cc := jF+1-NB`，需 `jF ≥ NB`），
   右端再陪补 `NB` 与 `align_left` 同法收口；`m := valR`、`NB := mvEraseSteps (m n) b`。
   `iFB, jFB` 由 `blockSim_run_full`（后段）的 `Classical.choose` 取。

**注意**：`hland` 的左侧相等还要经过 `encLeft4`/`encList4` 的块编码重排
（`bz` 结构里 `left = encLeft4 e c.left`），这是 L205–L209 的块不变式，不是纯列表代数；
`align_left` 只解决「去掉编码层之后」的那一步。下一卡若时间紧，先证**编码层恒等**
`encLeft4 e (X ++ replicate i none) = encLeft4 e X ++ replicate (4*i) none` 一类小引理再拼。

## 不复用/未做

- 四次步数界（`meSteps_le_four` 那类）未并入本文件的 `mulVarPoly_final`：
  需要系数上界（`pc` 无约束），与 `meSteps_le_four` 不同源（§8 第 4 点已记）。保持「不写三次/四次假界」。
- `mulVarPoly_final` 目前是**条件版**（两条 `Station` 作假设），不是无条件闭合；这是诚实口径。
