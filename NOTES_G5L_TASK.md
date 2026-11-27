# G5L：ΓH 版配置编码 `CfgH`（纯语法件，不含新机器）

## 为什么是这件

解释器的单步要在配置上动刀（改格值、挪头标、换状态段），现在这些编码全在 **ΓL**（7 符号）里，
主线机器全在 **ΓH**（10 符号）里。先把这个「两套字母表」的桥搭好，后面写机才有话可说。

## 交付（新文件 `PvsNP/CfgH.lean`）

1. **符号嵌入** `embSH : ΓL → ΓH`，逐条定义：
   `z ↦ hz(0)`、`o ↦ ho(1)`、`s ↦ hs(9)`、`x ↦ hx(3)`、`w ↦ 2`、`y ↦ 4`、`t ↦ 6`
   以及 `embSH_inj : Function.Injective embSH`（`decide` 或 `fin_cases`）。
   顺带给 `embSH` 在 2/4/6 上的取值起名字（`embW`/`embY`/`embT`），后面要引用。

2. **ΓH 版一元段**：
   `encCellH (v : ℕ) : List ΓH := List.replicate (v+1) ho ++ [hz]`
   `encHeadH (v : ℕ) : List ΓH := List.replicate (v+1) ho ++ [hx]`
   以及解码器 `decCellH : List ΓH → Option (ℕ × Bool × List ΓH)`（`Bool` 表示这一格是否带头标）。

3. **往返定理**（照 `PvsNP/CfgCodec.lean` 的 `decCellC_encCell` / `decCellC_encHead` 逐条仿写）：
   - `decCellH_encCellH (v) (r) : decCellH (encCellH v ++ r) = some (v, false, r)`
   - `decCellH_encHeadH (v) (r) : decCellH (encHeadH v ++ r) = some (v, true, r)`

4. **整配置**：
   `encCfgH (q : ℕ) (vs : List (ℕ × Bool)) : List ΓH`（状态段 + 各格，头标格用 `encHeadH`）
   和 `encCfgH_state`（状态段就是 `encCellH q` 的形态）之类拆解引理；
   再加 `encCfgH_length`（长度闭式，供后面空间记账用）。

5. **与 ΓL 的对齐**（一条，能证就证，证不了就写注释说明差在哪）：
   `embSH_encU (n) : List.map embSH (LookupTM.encU n) = encCellH n`
   —— 这条打通「ΓL 件经 mapSym 提升后仍吃 ΓH 的编码」。
   同理若 `List.map embSH (CfgCodec.encHead v)` 与 `encHeadH v` 相等，也给一条。

6. `PvsNP.lean` 追加 import，`Audit.lean` 追加 `#print axioms`（3 条足够）。

## 硬规矩

- 零 `sorry` / 零 `admit`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
- 只跑 `lake build PvsNP.CfgH`，不跑全量；编译输出只看前 3 条 error。
- 新文件 ≤ 300 行；不许改既有文件（除 `PvsNP.lean` / `Audit.lean` 的追加）。
- 先 `grep -n "CfgH\|embSH\|decCellH" PvsNP/*.lean` 确认没有重复件；有就停手报告。
- **「回复不是交付」**：15 分钟内第一个 commit。
- 符号定义位置：`PvsNP/HeadTM3.lean`（`abbrev ΓH : Type := Fin 10` 及其附近的 `hz/ho/hx/hy/hm/hw/hs`）、
  `PvsNP/LookupTM.lean:45-60`（`ΓL` 与 `z/o/s/x/w/y/t`）、`PvsNP/CfgCodec.lean`（要仿写的 ΓL 版）、
  `PvsNP/SymMap.lean`（`mapSym_run`，看单射前提即可，不用动）。

## 报告（≤8 行）

commit / build 最后两行 / 主定理原文两句 / `#print axioms` / 卡点。
