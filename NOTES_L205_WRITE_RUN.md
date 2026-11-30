# NOTES L205 · 6′ 写回相的 `run` 等式（补齐 L201 的缺口）

**结果：完整交付。** 零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；`EXIT=0`。
新文件只有 `PvsNP/InterpBMachineWriteRun.lean`（**未改任何已存在 `.lean`**；只额外编了
`InterpBMachineWrite.olean`，那是 `-o` 产物，不改源码）。

## 交付（全部真证）

| 名字 | 内容 |
|---|---|
| `scanR_w` | 右扫穿越，**通用左上下文** `l`（`InterpBSeg2d.scanR` 的 `Fin (stateCount …)` 版） |
| `scanL_w` | 左扫返回，**保留 `mL` 右侧的 `L₀`**（`scanL` 只是 `L₀ = []` 特例） |
| `leftPhase_w` | 撞 `mR` → 左扫 → 进接受，`L₀` 版（`leftPhase` 的泛化） |
| `writePhase_run` | **真 `run` 等式**：`2·|pack t| + 4` 步落到 `writePhaseOut` |
| `writePhase_decode` | 区段 `unpack (readRegion mR ·) = some t` + 答案格 `left.head? = some wAns` + `stateDecode = Sum.inl (p, ans)` |
| `writePhase_space` | `Cfg.space` **精确 `=`**（不是 `≤`） |
| `writePhaseRunPending_holds` | **兑现 L201 的 `WritePhaseRunPending`**（缺口现为定理） |
| `WritebackPhaseObligation` / `writebackPhaseObligation_holds` | 一条拿全（内容版加强，一台机管所有 `c`、步数 `= 2·|pack t|+4`、空间精确） |

步数核对：`1`（写答案位）+ `(|pack t|+1)`（右扫）+ `(|pack t|+2)`（左相位）= `2·|pack t| + 4`。
左相位里 `sr = (pack t).reverse`，故两个 `|·|` 相等（`List.length_reverse`）。

## 这次踩到 / 复用的 Lean 坑（给下一卡）

1. **`a :: as ++ l` 解析成 `(a :: as) ++ l`**（`::` 67 > `++` 65）：`writePhaseIn` 的右段字面量
   就是 `(wmL :: pack t) ++ (wmR :: tl)`。凡要喂 `step_*`（模式 `b :: r`）的地方，得先
   `have hIn : writePhaseIn … = ⟨q3, L₀, a, wmL :: (pack t ++ wmR :: tl)⟩ := rfl`
   再 `rw [hIn]`——`(a::as)++l = a::(as++l)` 是 `rfl`（`append` 按首参递归）。
2. **`cases sr with | cons …` 别多写 `ih`**（用 `cases` 就没有归纳假设，多给一个名字直接报
   “Too many variable names”）。
3. **`writePhaseIn` / `writePhaseOut` 的隐式 `k P ki` 在 `(…).space` 这类纯投影处推不出来**
   （`Type` 级 metavar），要在**语句里**显式给 `(k := k) (P := P) (ki := ki) (ctrl := ctrl)`。
   报错长相：「don't know how to synthesize implicit argument `Q` / `ki`」，且提示 header 的洞
   在 proof 之前就定了。
4. 空间账最后一步 `simp [Cfg.space]` 只化到算术等式、不自动收尾：后面接 `omega`（两行写，
   别写成 `simp; omega` 一行以免 `simp` 万一收尾后 `omega` 报 no goals——本次是留给 `omega` 的）。
5. `run_add` 可以只给 `m n` 两个参数，`c` 交给 `rw` 按匹配实例化（`(M).run_add 1 X` 即可）。
6. `show … from rfl` + `rw` 的匹配失败坑（L201 记过）：本次全程用 Seg2d 的
   「连续 `show` 逐层剥 `run 1 → step`」写法，没再踩。

## 口径

* 空间**精确 `=`**：入口 `space` = 出口 `space`（答案格是预留外层格、原地覆写；`ansBit :: L₀`
  与 `L₀` 换一格不多不少）。
* 单带上「把内容搬去另一物理位置」仍是 `Θ(L·n)`（`NOTES_L181_SEG2D.md`），本文件**不**声称做到。
