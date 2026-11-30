# L257 · P2：打印机 `decides` 定理 —— 结论与那条缝

> 2026-11-30 · 新文件 `PvsNP/CollapsePrinterDecides.lean`（8 条真引理全绿，EXIT=0，零 sorry/admit，
> 公理 ⊆ `{propext, Classical.choice, Quot.sound}`）。**未改任何既有 `.lean`**，只 `lake env lean` 单文件。
> 只读：`NOTES_L255_REDUCTION.md` + `grep` 骨架 + 顺藤摸到 `CodeOracleStrict.lean`（G6，已提交 `0d82b2a`）。

## 0 一句话

**打印机这一半彻底做完了。** `codePrinterOTM s` 判定什么，现在是定理：
它对每个 `x` 问 `codeOracle2 (codeQuery s x S_x)`（`S_x = 链吐出的预算 ≥ |x|^d + d`），
接受 ⟺ `acceptsInSpace s.M x S_x`。**只要 `s.M` 在口径预算内停机**，`S_x` 可换回 `|x|^d+d`，
于是它判定**恰好** `deciderLang s` ⇒ `deciderLang s ∈ P^{codeOracle2}`。

## 1 ⚠️ 关键发现：`PrinterObligation` 原样**不可证**（不是难，是假）

`CodePrinter.lean` 的链吐出预算 `blkL.length ≥ |x|^(d+1)`（`codePrinterInner_run`），
而 `PrinterObligation` / `deciderLang` 用的是 `|x|^d + d`。两者要靠
`acceptsInSpace_eq_of_le_of_halts`（`SpaceMono2.lean`）打通，**而它要的关键前提是「小预算下停机」
（`HaltsInSpace`）**——`acceptsInSpace` 在「超空间」和「超时间」两种情况下都返回 `false`，
所以存在机器：`x` 在 `|x|^d+d` 内没跑完（`false`），但在更大的 `S_x` 内**停机接受**（`true`）。

⇒ 打印机接受 `x` 而 `x ∉ deciderLang s`。**所以「无条件判定 `deciderLang s`」是假命题，不能硬证。**
这与 `CodeOracleStrict` 的取向一致：它证的是 `DSPACEStrict ⊆ OracleP codeOracle2`，
`DSPACEStrict` 的定义（`InSpaceStrictly`）第一条就是「整台机在预算内停机」。

## 2 交付（全部真定理）

| 定理 | 内容 | 条件 |
|---|---|---|
| `codePrinterOTM_orun_pad` | 停机后 `orun` 可补步到更大时间界 | 无 |
| `printer_decides_nil` | 空输入：接受 ⟺ `acceptsInSpace s.M [] (0^d+d)` | **无条件** |
| `printer_decides_cons` | 非空：∃ `S ≥ |x|^d+d`，多项式步内停机，接受 ⟺ `acceptsInSpace s.M x S` | **无条件** |
| `printer_decides_cons_of_halts` | 非空 + 停机假设：⟺ `codeOracle2 (codeQuery s x (|x|^d+d))` | 停机 |
| `printerFin` | 换成 `Fin (card (QP s))` 状态名（`PrinterObligation` 要 `Fin k`） | — |
| `printerObligation_of_halts` | **`PrinterObligation s (printerFin s) codePrinterPoly`** | 停机 |
| `printer_halts` / `printerFin_halts` | 打印机对所有 `x` 多项式步内必停 | **无条件** |
| `deciderLang_mem_OracleP_of_halting` | `deciderLang s ∈ P^{codeOracle2}` | 停机 |
| `pspace_subset_OracleP_of_all_halting` | **`PSPACE ⊆ P^{codeOracle2}`** | 每台 decider 都停机 |

后两条是纯组装：`deciderLang_mem_OracleP_of_printer` / `pspace_subset_OracleP_of_printers`（L255 已证）
直接吃 `printerFin` + 上面两条。**没有新造任何归约理论 / 完全性 / TQBF。**

## 3 剩下的唯一缺口（精确）

```
PSPACE ⊆ P^{codeOracle2}   ⟸  「弱 PSPACE = 强 PSPACE」
即  ∀ s : SpaceDecider, ∀ x, HaltsInSpace s.M x (|x|^s.d + s.d)
```

这不是关于打印机的（打印机已 100% 完成：停机无条件、义务在停机下成立），
而是**空间类定义的缝**：仓库 `PSPACE`（`SpaceSim.acceptsInSpace`，弱）没写停机承诺。
标准教科书 PSPACE 默认「空间有界机器必停」（配置数 `configCount` 卡死 ⇒ 不停即死循环 ⇒ 永远 false），
所以这条缝**应当可补**，但要证「弱 = 强」需要：
把 `s.M` 改成「跑满 `configCount` 步或提前停机都行」的规范机 `s'`，并证
`deciderLang s = deciderLang s'` + `HaltsInSpace s'.M ...`。
这是**下一张卡（P3/P4）**的活，与 `codeOracle2` 选型无关；L255 §0 的判断「不需要归约理论」保持成立。

## 4 复用提示（下一张卡）

- 机器层的所有脏活已在 `CodeOracleStrict`（`codePrinterOTM_halts_cons` 给出 `K,S,halted,hiff,S≥|x|^d+d`）；
  本卡只是把它桥到 `PrinterObligation`/`deciderLang`。
- `HaltsInSpace` 只要**单侧**（接受侧自然成立：`acceptsInSpace = true` ⇒ 已停机接受）。
  所以补缝的另一条更省的路：只证「`x ∉ deciderLang s ⇒ acceptsInSpace s.M x S_x = false`」，
  用「若在更小空间内必死循环则更大空间内同样死循环」的轨迹单调性，可绕开整台机的 `HaltsInSpace`。
