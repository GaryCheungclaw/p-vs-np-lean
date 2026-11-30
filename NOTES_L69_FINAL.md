# NOTES_L69_FINAL — `SliceFamilyCorrect`（第 4 条前提）总装

日期：2026-11-30 · 交付：`PvsNP/SliceFamilyFinal.lean`（新文件，未改任何已存在 .lean）

## 0. 结论一句话

`SliceFamilyCorrect A (selOf B l Hof CT d)` 已**逐字**实例化并机检通过（`EXIT=0`，
公理只有 `propext / Classical.choice / Quot.sound`，零 sorry）。**但空间半 `hspace`
没有被证出来**——它在 `sliceFamilyCorrect_final` 里是显式前提，在
`sliceFamilyCorrect_final_of_slots` 里被切成 4 个机器级 slot。**没有把待填槽写成已填。**

## 1. 交付物

| 定理 | 结论 | 前提 |
|---|---|---|
| `sliceFamilyCorrect_pointwise` | 固定 `W`，逐 `q x`：`x ∈ sliceOf W q ↔ OAcceptsInSpace …` | 鸽笼零版前提集 + `hspace` |
| **`sliceFamilyCorrect_final`** | **`SliceFamilyCorrect A (selOf B l Hof CT d)` 逐字** | 同上，但 `hbr`/`hnil` 对每个 `W ∈ OracleP A` |
| **`sliceFamilyCorrect_final_of_slots`** | 同上 | `hspace` → `hPsp`+`hCsp`+`he,hD`+`hhalt` |
| `hnil_of_not_rejB` / `_all` | `¬ RejB B [] ⇒ [] ∉ W` | 只需 `hbr` |
| `sliceFamilyCorrect_final_of_notRejB` | 同 `_final`，`hnil` 换成 `¬ RejB B []` | — |

⚠️ **`W` 的绑定点（重要，容易踩）**：`SliceFamilyCorrect` 的 `W` 是**结论里绑定的**，
所以 `hbr : (RejB B y ↔ y ∈ W)`、`hnil : [] ∉ W` 这类「关于 `W` 的前提」必须写成
`∀ W, W ∈ OracleP A → …`。若按单 `W` 写，定理就变成「对一个 `W` 成立却声称对所有 `W`
成立」——**假定理**。第一版就是这么写错的，已改。`sel` 本身不依赖 `W`（纯 TM，不询 oracle），
所以逐 `W` 的差别**只在 `hbr`/`hnil` 这两个前提上**。

## 2. 已消掉的槽（对比 L54 `sliceFamilyCorrect_all`）

* `hT0`（接受见证压进 `configCount`）：`SliceFamilyPigeon.sliceFamilyCorrect_all_pigeon`（:294）鸽笼消掉；
* `hzero` 的**语言半**：`SliceFamilyZero.lean` §1（`mem_sliceOf_eval_zero`、`evalZero_lang_iff`），
  换成 `hnil : [] ∉ W`；
* 打包层：`sliceMachineForAll` 的 `sel W q` 与 `W` 无关（`mem_sliceOf_of_OAccepts` 侧全 `q` 通用）。

## 3. 还剩几条？每条谁能填（精确到定理名）

### A. `hspace`（空间半，一条 ∀q∀x∀t 陈述）
**不是缺口的未知**：`SliceFamilySpace.sliceMachineForAll_space_all`（:368）已把它
**逐字**化成 6 个 slot：

| slot | 填它的定理 | 它自己还欠什么（诚实） |
|---|---|---|
| `hPsp` | `SliceFamilyPsp.hPsp`（:359）／`hPsp_pow`（:377） | ① **`Hof (coeffsOf q) ≡ HTM c₀ c₁`**——仓里 `HTM` 只带 `[c₀,c₁]` 两个系数，`hH` 只在 `q = c₀+c₁X` 上可满足；**泛 `q` 的前端机还没有**（这是比空间账更硬的缺口）② `hCT.blank_none`（`Station` 自带）③ **`hCTsp`：窄带子界 `∀ m j ≤ ctsteps m, space ≤ csp·m+ksp`** ④ `hPsp` 给的是 `≤ \|x\|^PspE + PspE`，要转成 `≤ \|x\|^e`：取 `e := PspE+1` 走 `hPsp_pow` 需 `\|x\| ≥ 2`，`\|x\| ∈ {0,1}` 另算 |
| `hCsp` | `SliceFamilyAssembly2.wholeChain_space_le_handoff`（:299）← `SliceFamilyChainSpace.frontChain_space_le_handoff`（:217）；或 `wholeChain_space_le_max_psp`（Psp :406） | `hideal`：链**理想入口**账。候选供给 `EnumChainTM.chainTM_space_le`（:247）——但要 `1 ≤ m`、`l.flatMap unary` 分解成 `a::as`、`cs.length = m`，还要 `closeTM` 的理想入口**终点账**（机器 slot） |
| `hhalt` | `EnumChainTM` 的步数账（`stripClose_run` 给出 `(m+1)+(l.sum+l.length)+1+N`） | 取 `s := (m+1)+(l.sum+l.length)+1+N`，并要 `closeTM` 段 `N` 步内停机（`CleanHaltsPTB` 的机器版） |
| `he : 1 ≤ e`、`hD : e+2 ≤ d` | 纯算术 | `d` 是自由参数 ⇒ 要求 `d ≥ e+2` 即可（`SliceFamilySpace.three_mul_pow_le_of_le`） |

### B. `¬ RejB B []`（一条语义前提，喂两处）
* `hnil : [] ∉ W` ← `SliceFamilyZero.rejB_nil_iff`（本文件 `hnil_of_not_rejB` 已机检）；
* `hchain0`（零预算链不接受）← `SliceFamilyChain0.loop_zero_decides`（:402）+ `chain0_handoff`（:444）
  + `closeTM_step_pad`（:458）；`SliceFamilyZero` 文件头已判：机器半大概率**等价于**
  `¬ RejB B []`（`m = 0` 唯一候选是 `[]`）。⚠️ 这条线归 `SliceFamilyChain0.lean`，本文件没碰。

### C. `hbr`（逐 `W ∈ OracleP A`：`RejB B y ↔ y ∈ W`）
L16 证书枚举器/verifier 的构造职责（`W` 就是「被 `B` 干净拒绝的串」集合）。不是本文件能造的。

### 不是缺口的部分（语言半已知件，9 条）
`hH / hCT / hblank / hne / hsA / hsR / hl / hbr / hclean` — 与
`SliceFamilyCoeffs.sliceMachineForAll_accepts_iff` 逐字同一套前提，来源已有专门线。

## 4. 空间账为什么不能在本文件里就地封

三条独立阻塞，任一条都要开新线：

1. **泛多项式前端机不存在**：`hH` 要 `Hof coeffs` 对**所有** `coeffs` 算 `polyEval coeffs`，
   而空间端 `hPsp` 只对 `HTM c₀ c₁` 证过。要么补一台「按系数表跑的 Horner 机族」，
   要么接受 `q` 只到一次多项式（那 `SliceFamilyCorrect` 的 `∀ q` 就变弱，需要明说）。
2. **`hideal` 的 `closeTM` 终点账**：`chainTM_space_le` 把枚举段空间**当参数**收（`hspace`），
   那台 `closeTM` 的终点账没有现成定理。
3. **`hhalt`**：链在 `frontSteps+1+s` 步内停机的账，依赖 `hclean` 的机器轨迹版（`CleanHaltsPTB`
   只是语义版）。

## 5. gate 原始输出

```
$ export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/SliceFamilyFinal.lean > /tmp/l69.log 2>&1; echo EXIT=$?
EXIT=0
（/tmp/l69.log 只有 mathlib 仓库 dirty 的 warning）
'PvsNP.SliceFamilyFinal.sliceFamilyCorrect_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final_of_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyFinal.hnil_of_not_rejB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyFinal.hnil_of_not_rejB_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SliceFamilyFinal.sliceFamilyCorrect_final_of_notRejB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. 下一步（建议给主线的两句话）

1. 先定 `hPsp` 那条路：**要么**造系数表 Horner 机族（`hH` 泛 `q` 才成立），
   **要么**把目标降成 `q ∈ {c₀+c₁X}`（写明「一次切片族」）——这决定 `SliceFamilyCorrect`
   的 `∀ q` 能有多强。
2. `¬ RejB B []` 一旦到手，`hnil` 与 `hchain0` **同时**落地（前者已机检，后者靠 Chain0 线合体）。
