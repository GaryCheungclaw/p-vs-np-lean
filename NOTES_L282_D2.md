# L282 · 工单 L-D2：`d = 2` 的精确预算打印机（**已闭合**）

目标：`ExactGapD2 : ∀ s : SpaceDecider, s.d = 2 → PrintsExactQuery s`
（预算 `g n = n ^ s.d + s.d`，`d = 2` 即 `n² + 2`）。

文件：`PvsNP/CollapseExactD2.lean`（新文件，唯一 `.lean` 改动，1303 行）。上游只读、未改。
gate：`lake env lean PvsNP/CollapseExactD2.lean` → **EXIT=0**，零 error，零 sorry/admit。

## 交付定理（`PvsNP` 命名空间）

| 定理 | 一句话 |
|---|---|
| `D2Proof.blkOf_ne_cH` | `blkOf x` 的格子都不是标记符 `cH` |
| `D2Proof.d2_run_nil` | 空输入：5 步停在 ask，缓冲 `unary 0 ++ [] ++ unary 2` |
| `D2Proof.d2_run_pos` | `n ≥ 1`：`2n²+8n+10` 步停在 ask，缓冲 `unary n ++ x ++ unary(n²+2)` |
| `D2Proof.d2T` | 步数函数 `if n = 0 then 5 else 2n²+8n+10` |
| `D2Proof.d2_run` | 整段核机器：`d2T |x|` 步到 ask，缓冲 = `unary|x| ++ x ++ unary(|x|²+2)` |
| `D2Proof.d2OTM` | 复合机 `d2Core.oseq (codeEmitOTM (codeTail s))` |
| `D2Proof.oseqD2_ask_ne_{accept,reject}` / `accept_ne_reject` | 复合机三态互异 |
| `D2Proof.d2OTM_run` | 复合机 `d2T|x| + 1 + |tail|` 步到 ask，缓冲 = `codeQuery s x (n²+2)` |
| `D2Proof.printsExactQueryAt_sq` | **`PrintsExactQueryAt s (fun n => n*n+2)`**（`T` 取 `C=20+|tail|, D=2`） |
| `ExactGapD2` | **`s.d = 2 ⇒ PrintsExactQuery s`**（义务 A 的 d=2 分支） |
| `ExactGapSmallD_d2` | 同上别名（喂 `Or.inr h2` 用） |

`#print axioms`：`d2_run_nil` = `[propext]`；其余（含 `ExactGapD2`）= `[propext, Classical.choice, Quot.sound]`。

## 机器 `d2Core : OTM (Fin 21) Γ₅`

主路径（`n = |x| ≥ 1`）：

| 段 | 状态 | 动作 | 步数 |
|---|---|---|---|
| 1 | `0,1` | 右扫发 `1`，撞空白发 `0` | `n+1` |
| 2a | `2,3` | 回卷到块左 | `n+2` |
| 2b | `4,5` | 右扫发 `bitOf`（= `x`） | `n+2` |
| 3 | `6..10` | 标记循环（下详） | `n(2n+4)` |
| 3' | `6,7,11` | 收尾左扫（全标记） | `n+2` |
| 4 | `11..13` | `1,1,0` | `3` |

空输入支（`n = 0`）：状态 `17..20` 发 `0,1,1,0`（`unary 0 ++ unary 2`），5 步。

### 标记循环（段 3）——为什么每轮恰好 `2n+4` 步

**不变量**：纸带最左是长度 `n` 的连续非空白块，头部停在其右端空白，状态 `6`；
块**从右往左**已标记 `j` 个 `cH`，其余未标（`c1/cX`）。

一轮：
1. `6`：左移进块（1 步）；
2. `7`：向左跳过 `j` 个标记（`j` 步），到最右未标记格 → 写 `cH`、左移（1 步）；
3. `8`：继续左走到块左端空白（`n-j` 步：`n-j-1` 次左移 + 1 次撞空白）；
4. `9`：右移进块（1 步）；
5. `10`：整块右扫，每格发 `true`（`n` 步），撞空白回 `6`（1 步）。

合计 `1 + j + 1 + (n-j) + 1 + (n+1) = 2n+4`，**与 `j` 无关**（`n` 不变）。
`n` 轮后共发 `n²` 个 `true`，块全标记。再收尾：`6`（1）+ 左扫 `n` 个标记（`n`）+ 撞空白（1）
→ 状态 `11`，然后 `1,1,0` 三步进 ask。

总（`n ≥ 1`）：`(n+1) + (2n+4) + (n(2n+4) + n + 5) = 2n² + 8n + 10`；
串 `codeEmitOTM (codeTail s)` 后 `T n = 2n² + 8n + 11 + |codeTail s|`；
`n = 0`：`T 0 = 6 + |codeTail s|`。

### 缓冲核对（关键：顺序与 `codeQuery` 一致）

`codeQuery s x S = unary|x| ++ x ++ unary S ++ codeTail s`，`S = n²+2`。

机器发：`1ⁿ 0`（段 1）→ `x`（段 2b）→ `1^{n²}`（段 3）→ `1 1 0`（段 4）
= `unary n ++ x ++ 1^{n²}11 0 = unary n ++ x ++ unary (n²+2)` ✓
（`unary (n²+2) = replicate (n²+2) true ++ [false] = replicate n² true ++ [true,true] ++ [false]`）。
`n = 0`：`0 1 1 0` = `unary 0 ++ unary 2` ✓。

## 进度

- [x] §1 机器定义 `d2Core`；§2 停机/询问态小事实；§3 单步分解与三种模板；§4 δ/wr 的 `rfl` 表
- [x] §5 逐格单步引理（段 1/2/3/收尾/空输入各状态）
- [x] §6 段 run 引理（段 1 / 2a / 2b / 扫 `sweep_run` / 找 `find_run` / 回左端 `goback_aux`）
- [x] §7 标记循环 `iter_run` + `loop_run` + 收尾 `finish_run`
- [x] §8 核机器 `core_run`（`n ≥ 1`）
- [x] §9 `d2_run_nil` / `d2_run_pos` / `d2_run`（含 `|x| ≤ 1` 单独分支）
- [x] §10 `oseq` 拼接（`d2OTM`、`d2OTM_run`）+ reindex 打包 `printsExactQueryAt_sq` + `ExactGapD2`

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}` ✓ 已验。

## 与 `d = 1`、`d ≥ 3` 两条线的接口

- `CollapsePrinterExact.ExactGapSmallD` 的 `Or.inr h2` 分支直接用 `ExactGapSmallD_d2 s h2`（或 `ExactGapD2 s h2`）；
  `Or.inl h0` 仍需 `d = 0` 的机器（`CollapseExactD0`，本工单未动）。
- 未复用 `odoTM d`：`printsExactQueryAt_odo` 要求 `d ≥ 3` 且 `|x| ≥ 2`，`d = 2` 走不通。

## 遗留 / 诚实说明

- 本文件未闭合项：**无**（`#print axioms` 全部合规，无 `sorryAx`）。
- 未把 `ExactGapSmallD` 整体改写（禁止改既有 `.lean`）；拼接留给上层一条 `exact hA s (Or.inr h2)`。
- 弃用告警（`if_neg`）沿用仓库既有风格，不影响正确性。
