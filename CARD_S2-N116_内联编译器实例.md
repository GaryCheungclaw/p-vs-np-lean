# CARD S2-N116 · `InlineSimSpec` 的一个实例（内联编译器，A = `codeOracle2`）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`74927bf`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）
纪律：零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`；**不改任何已存在 `.lean`**；单文件 gate，不跑全库 build。

## 1. 目标（一句话）

交一台**具体的**通用机 `U : TM (Fin k) (Fin m)` 和一个固定指数 `d`，机检

```lean
theorem inlineSimSpec_codeOracle2 :
    ∃ (k m : ℕ) (U : TM (Fin k) (Fin m)) (d : ℕ), InlineSimSpec k m U d
```

再套现成的 `codeQuerySim_of_inline`（`CollapseCodeQuerySim.lean:140`）得到 `CodeQuerySim`。

**只做 `A = codeOracle2` 这一支。禁止写成 `∀ A`**：`OracleInline.lean:98` 已机检「对任意 A 不可能」，必须带「A 可解析」前提；`codeOracle2` 的查询串自带机器代码，所以可解析。

## 2. 输入（只给必要文件，不许通读仓库）

- `PvsNP/CollapseCodeQuerySim.lean:122` —— `InlineSimSpec k m U d` 的逐字定义（三条义务：accept / reject / 非像串）与 `codeQuerySim_of_inline`
- `PvsNP/CodeOracleRoute.lean:63` —— `codeQuery` 编码：`unary |z| ++ z ++ unary S ++ codeTail s`
  - `codeTail`（`:48`）：`unary k ++ unary m ++ unary d ++ unary start ++ unary accept ++ unary reject ++ unary blank ++ unary (inp false) ++ unary (inp true) ++ encNats (tableFlat s)`
  - `codeQuery_inj`（`:86`）：同串不会解成两台不同机器（解码唯一性已有）
- `PvsNP/CollapseFinal.lean:173` —— `exists_fin_form`：把内层循环机压到 `Fin k` / `Fin 3`
- `PvsNP/ReadSymbolTM.lean` —— `readSymM`（2 步精确读带符号、带子逐字不动）
- `PvsNP/StateMoveTM.lean` / `PvsNP/InterpStepTM.lean` / `PvsNP/SimStepBridge.lean` —— 五段链与单步桥（可复用，别重写）
- `NOTES_G7_INLINE.md §0` —— 仓库自己的估账：编译器 400–700 行 + 接线 150–250 行

## 3. 做法（按顺序，不许跳）

1. **解码器**：写一台确定性机器，从 `List Bool` 用一元解码出 `(k, m, d, start, accept, reject, blank, inp false, inp true, tableFlat, z, S)`；非像串（不是任何 `codeQuery`）必须能判出来（返回 `none` 或等价标记）。编码唯一性直接用 `codeQuery_inj`，不要自己另证一套。
2. **有限仿真**：解码后按 `tableFlat` 的转移表跑 `S` 步（`S < |w|`，见 `codeQuery_budget_lt_length`），固定 `d`（例如 6 或 8），保证步数与空间都 ≤ `|w|^d + d`。状态数用 `Fin k`、字母表用 `Fin m`，用 `exists_fin_form` 那套 `reindex` / `mapSym` 手法收口。
3. **三条 `InlineSimSpec` 义务逐条证**：
   - accept：解码机在 `S` 内接受 ⇒ `U` 在 `|w|^d+d` 步内到 `accept`，全程空间合规；
   - reject：解码机拒绝 ⇒ `U` 在 `configCount` 步内永不 `accept`；
   - 非像串 ⇒ 永不 `accept`。
4. **接线**：`inlineSimSpec_codeOracle2` + `codeQuerySim_of_inline` ⇒ `CodeQuerySim`（另写一条 `theorem codeQuerySim_codeOracle2 : CodeQuerySim`）。
5. 若确实做不完，**按解码器 / 仿真器 / 接线三段拆开交**，每段单独编译绿、单独 commit；没做的段明写「未完成」，不许用占位定理糊过去。

## 4. 验收

- 新文件 `PvsNP/InlineCertCompiler.lean`（400–700 行；接线另开一个文件 150–250 行也可以）
- `lake env lean PvsNP/InlineCertCompiler.lean` → **EXIT=0，零 error**
- 文末 `#print axioms` 覆盖主定理，公理集 ⊆ `{propext, Classical.choice, Quot.sound}`
- 一次 commit（信息写清：文件 + 行数 + 主定理名 + 三段完成度）
- 不改任何已存在文件；不引用不存在文件（尤其 `SliceFinal` 不存在，收口在 `CollapseFinal.lean` 与 `SliceGapCert.lean`）

## 5. 禁区

- 不写 `∀ A` 版本（对任意 A 不可能，已机检）
- 不把「解码失败」当成「未定义行为」跳过：非像串那一条必须真证
- 不跑 `lake build` 全库；只跑本卡文件的 `lake env lean`
- 不顺手改别的文件、不顺手补文档

## 6. 汇报格式（一条消息）

1. commit hash + 文件 + 行数
2. `inlineSimSpec_codeOracle2` 的逐字签名
3. 三条义务：各一行（已证 / 未完成）
4. gate：EXIT 码 + error 数 + 公理集
5. 卡在哪里（如果有），下一步需要什么
