# L221 · 改判：拼接**不需要** `iF = nB` 精确，只需 `nB ≤ iF`（+ 自由参数吸收）

文件：`PvsNP/MulVarPadExact.lean`（**新增，不改任何已存在 `.lean`**）
基线：L219 `b349b03`。gate：`lake env lean PvsNP/MulVarPadExact.lean` → `EXIT=0`，
公理 ⊆ `{propext, Quot.sound}`（`left_seam` 仅 `propext`）。零 sorry。

## 核心结论（相对 L219 NOTES 的改判）

L219 判定「卡点 = 精确空白消耗 `iF = nB`」，这个判断**是过度约束**。真正的接缝只需要
**不等式** `nB ≤ iF`，因为后段有两个**自由参数**可以把差额吃掉：

1. **左带**：后段入口左带（`cInB` + 补白 `nB`）是
   `encLeft4 (hz :: (P' ++ hz^{nB}))`，`P' : ℕ → List ΓH` **是自由参数**。
   取 `P' n := hz^{blankR n - 1} ++ L n ++ hz^{iF n - nB n}`，则左带逐字相等
   `hz :: (P' ++ hz^{nB}) = hz^{blankR} ++ L ++ hz^{iF}`（=`left_seam`，
   前提恰是 `nB ≤ iF`）。
2. **右带**：后段 `cc` 是自由参数（约束只有 `1 ≤ cc`）。前段末尾 `jF` 格剩余补白
   在编码层是 `(sf)^{4·jF}`；取 `cc n := 1 + jF n` 即被吸收
   （=`right_seam`：`encList4 (X++[hz]) ++ (sf)^{4j} = encList4 (X ++ hz^{1+j})`）。
   故右侧**不需要** `jF = 0`，任何 `jF` 都行。
3. **`nB ≤ iF` 从哪来**：把前段左补白抬到 `P n := nF n + nB n`（`hP` 只要 `nF ≤ P`，
   现成成立）。`blockSim_run_aux` 的不变式 `iF + nF ≥ P` 直接给
   `iF ≥ P − nF = nB`（=`leftover_ge_nB`，纯 omega）。
   —— 这正好绕开 L219 说的「`blockSim_run_aux` 只给区间、推不出精确值」。

**所以 `pad_count_det` 说明的只是「若坚持 `Mid` 是某个固定补白宽度的 `tap(bz …)`，则必须
`iF = nB`」；一旦允许 `P'`/`cc` 依赖 `iF`/`jF`（它们本就是自由参数），精确性变成不等式即可。**
这也与 L217 `align_left`（`hNB : NB ≤ iF`）一致——L217 的接缝本来就是不等式，不是等号。

## 本文件交付（全部真证）

| 定理 | 内容 | 公理 |
|---|---|---|
| `leftover_ge_nB` | `iF + nF ≥ nF + nB ⇒ nB ≤ iF` | propext, Quot.sound |
| `encList4_hz_rep` | `encList4 encBlk (hz^i) = (sf)^{4i}` | propext, Quot.sound |
| `encList4_pad_local` | `encList4 encBlk (X++hz^i) = encList4 encBlk X ++ (sf)^{4i}` | propext, Quot.sound |
| `left_seam` | `hz :: ((hz^k ++ L ++ hz^{iF-nB}) ++ hz^{nB}) = hz^{k+1} ++ L ++ hz^{iF}`（`nB≤iF`） | propext |
| `right_seam` | `encList4 (X++[hz]) ++ (sf)^{4j} = encList4 (X ++ hz^{1+j})` | propext, Quot.sound |

## 未做（诚实口径）

`mulPolyPolyEraseFin_station_closed` / `mulVarPoly_final_closed` 的**无条件拼装**本文件
**未落地**（时间到点）。上面的配方是完整的，剩余全是「把参数按配方填进去 + push 定义展开」：

- 前段 `P n := nF n + nB n`，`iF,jF := Classical.choose (front_land_of_aux … P)`；
- `iF ≥ nB` 由 `leftover_ge_nB` + `blockSim_run_aux` 的 `iF + nF ≥ P`；
- 后段 `P' n := hz^{blankR(c::cs') b (c::cs').length (an n) - 1} ++ L n ++ hz^{iF n - nB n}`，
  `m n := valR …`，`cc n := 1 + jF n`；`hcc` 由 `1 + jF ≥ 1`；
- `Mid n := tap (bz (cInB b m cc P' n) (padCfg … (nB n) (nB n)))`，前后共用；
- 左/右带相等分别用 `left_seam` / `right_seam`，`PaddedTape` 两侧取 `p=q=0`（逐字相等）；
- 前提 `blankR ≥ 1`（前段左空白前缀非空）需一条 `blankR_pos`（`a,b≥? ` 情形，`a+b+2 ≥ 1` 平凡）。
  **注意**：`left_seam` 用 `k = blankR - 1`，故需 `1 ≤ blankR`；若 `blankR = 0` 则前段左带无
  `hz^{k+1}` 前缀，需另开 `blankR=0` 分支（此时 `iF ≤ P`、左带更短，需单独核）。
- 四次步数界仍未证（需系数上界，`pc` 无约束），与 L217/L219 同。

**没有把「精确空白消耗 = nB」写成定理**：它不是必需的，且对任意机器为假（反例：恒左移机器
`P=5`、跑 3 步剩 `2`，而后段步数可任意），故不应作为拼接引理。
