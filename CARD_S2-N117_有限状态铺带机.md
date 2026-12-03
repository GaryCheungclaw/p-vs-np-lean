# CARD S2-N117 · 有限状态铺带机（九段一元 + 表段）

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`e764131`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）
上一段：`PvsNP/InlineCertCompiler.lean`（452 行，解码器**函数级**规格已绿，见其 §6 诚实清单）
纪律：零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`；不改已存在 `.lean`；单文件 gate。

## 1. 目标

把 `decodeQueryCert` 的**函数级**解码，落成**一台有限状态机器**：

```lean
-- 新文件 PvsNP/FiniteDeckTM.lean
def deckTM : TM (Fin k) (Fin m)   -- k、m 用具体小数（建议 k ≤ 60，m = 4）
```

行为：输入带上是 `w`；跑完后带子上留下 `decodeQueryCert w` 的编码（成功）或显式 fail 标记（非像串），**不做仿真**，只做「铺带 + 解码」。

## 2. 必须解决的三个点（来自 N116 §6）

1. **状态数无界**：现有 `HeadTM4` / `TabTM` 是 `TM ℕ ΓH`（状态里塞计数器）。本卡要求 `Fin k`：
   - 段索引（0..9）放状态里，常数个状态；
   - 表段 `3km` 项的计数器**放带子上**（一元计数器），不许用无界状态；
   - 可复用 `DecodeTM.unaryScanTM : TM (Fin 3) (Fin 4)` 的单段扫描。
2. **步数不是线性**：单带 `{1ⁿ0z}` 匹配有 `Ω(n²/log n)` 下界（`CollapseInlineDecodeTM.lean` 头注已记）。**禁止**写「`c·|w|+c` 步」；目标给**二次界**（`≤ C·|w|²` 或 `|w|^3`），并显式引用那条下界说明为什么不能更快。
3. **语义对齐**：证一条桥：
   ```lean
   theorem deckTM_spec (w : List Bool) :
     -- 跑 ≤ C·|w|² 步后停机，且
     -- 成功时带子内容 = encodeCert (decodeQueryCert w 的结果)，失败时 = fail 标记
   ```
   与 `decodeQueryCert`（`InlineCertCompiler.lean`）逐字对齐，不许另起一套编码。

## 3. 做法建议

- 先做「九段一元 + 分隔符」的逐段扫描（每段走一遍带子，段间用空白/标记隔开），段索引放状态；
- 表段单独做：每项一个一元数，读完一项用带尾计数器计一项，直到 `3km` 项；
- 全程单带、双向、固定字母表；允许带子左侧增长（用 `ΓH` 那套左右标记的思路可以抄，但状态必须是 `Fin k`）；
- 分两段交也可以：先「前九段」后「表段」，每段单独编译绿、单独 commit。

## 4. 验收

- `lake env lean PvsNP/FiniteDeckTM.lean` → EXIT=0，零 error / 零 warning / 零 sorryAx
- `#print axioms` 覆盖 `deckTM_spec`，公理 ⊆ `{propext, Classical.choice, Quot.sound}`
- 一次 commit
- 不改已存在文件；不写 `SliceFinal`（不存在）；不跑全库 build

## 5. 汇报（一条消息）

1. commit + 文件 + 行数
2. `deckTM` 的 k、m 具体值 + 步数界（闭式）
3. `deckTM_spec` 逐字签名
4. gate：EXIT / error 数 / 公理集
5. 哪一段没做完、卡在哪
