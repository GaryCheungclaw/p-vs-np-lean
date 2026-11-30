# L97 · 非均匀锚移位机（左 `mkA` / 右 `mkB`）+ 段间 `seq` 串联样板

日期：2026-11-30 · 交付：`PvsNP/UniversalShiftAsym.lean`（**471 行**，`EXIT=0`）
`import PvsNP.UniversalShiftCfg`，**不改任何已存在 `.lean`**。
gate：`lake env lean PvsNP/UniversalShiftAsym.lean` → `EXIT=0`
（仅 `if_neg`/`if_pos` 弃用 warning，与 L83/L88/L92 同款；无 `unusedVariables` warning）。
`#print axioms`：`asymShift_run` / `asymShiftFill_run` / `asymCycle4_run` 都只依赖
`[propext, Classical.choice, Quot.sound]`。

---

## §0 出口判词

| 任务条目 | 状态 | 名字 / 步数 |
|---|---|---|
| **1. 非均匀锚移位机**（左 `mkA`、右 `mkB`，两处终止判据不同符号） | ✅ **成** | `asymShift`（10 状态）+ `asymShift_run`：**`2\|bs\|+4` 步** |
| **2. 段间 `seq` 串联**（移位 → 填充 → 导航 → 回锚，一条 `run` 链） | ✅ **成** | `asymShiftFill_run`（`3\|bs\|+5`）→ `asymShiftFillNav_run` → `asymCycle4_run`（四段） |
| `step6TM_run` 总装 / δ 引擎 | ❌ 不在本卡范围（见 §5） | —— |

**一句话**：`shiftTM6` 只在「扫停左锚、搬也停左锚」时成立；本文件造了**扫停 `mkB`、搬停 `mkA`**
的新机，`2|bs|+4` 步（与同符号版 `shiftLeft_gen_cfg` **同一步数**），并把
「移位 → 任意填充 → 导航 → 写回锚」拼成一条跨 `Fin 10 → ℕ → ℕ → ℕ` 的 `run` 链。

---

## §1 新机 `asymShift`（10 状态）

| 状态 | 作用 | 与 `shiftTM` 的差别 |
|---|---|---|
| `0` | 右扫：`a = mkB` 则进 `1` 左移，否则写原符号右移 | 停的锚是 **`mkB`**（不是 `mk4`/`mkA`） |
| `1` | 写垫符号 `z0`、携带原符号左移 | 同 `shiftTM`（垫 `sym0 → z0`） |
| `2..7` | 携带 `v`：`a = mkA` 则**接受**（8），否则写 `v`、携带 `a`、左移 | 停的锚是 **`mkA`** |
| `8` / `9` | 接受 / 拒绝 | —— |

关键：`shiftTM` 的**两处**终止判据都是 `mk4`（`scan_run` 停锚、`carry_run_cfg` 停锚），
所以只对同符号锚成立；本机把它们**拆成 `mkB`（扫）与 `mkA`（搬）**。
代价：块内格子必需**同时 `≠ mkA`、`≠ mkB`**（`R` 段 = `R.map f6`，
`map_f6_no_mkA`/`map_f6_no_mkB`（FinS10 §1）已保证）。

主定理：

```
asymShift.run (2|bs|+4) ⟨0, mkA :: p0, b, bs ++ (mkB :: rest)⟩
  = ⟨8, mkA :: p0, (bs ++ [z0]).headD z0, (bs ++ [z0]).tailD [] ++ (mkB :: rest)⟩
  （要求 b、bs 全体 ≠ mkB 且 ≠ mkA）
```

语义 = 「`mkA … mkB` 夹住的块 `b :: bs` **左移一格**、最右垫 `z0`」——
与 `shiftTM6`（`mk4 … mk4` 夹住的块左移、最右垫 `sym0`）逐字同构（`mk4 → {mkB 扫, mkA 搬}`）。

**诚实的两条**：

1. **状态数 10**（2 + 6 携带 + 2），比 L53 §2 的「≈ 8 + 4」估的 **12 少 2**。
   若只要求 `R.map f6` 那种块（格子在 `{0,1,2,3}`，**4 个符号**），携带态可压到 4 个
   ⇒ **8 状态**，正好对上 L53 的 `K6` 里给 `shiftTM6` 留的 8。
   本文件取**通用 6 符号携带**（对**任意**避开两锚的 `Sym6` 块都成立，更可复用），
   代价是 `K6` 账里这一项 `+2`（仍 `O(d)`，不影响量级）。这一取舍要如实记进 `K6`。
2. **方向**：本机是 `shiftTM6` 的**同向**类比（块左移、右端垫）。若 `dir = left` 的引擎
   实际要的是**镜像**（块右移、左端垫 `z0`），那是另一台 `asymShiftR`
   （扫左停 `mkA`、搬右停 `mkB`），**本卡未建**——它是本机的逐字镜像，5 条 step 引理
   方向互换即可，但没有现成证明，不能声称已有。

配套（`Sym4`/`Sym6` 同构版重证，因为 `UniversalShiftCfg` 里的都是 `Sym4` 专用）：

| 定理 | 内容 | 步数 |
|---|---|---|
| `asymScan_run` | 右扫到 `mkB`（`scan_run` 的 `mkB` 版） | `\|xs\|+1` |
| `asymCarry_run` | 携带回搬、停 `mkA`（`carry_run_cfg` 的 `mkA` 版） | `\|cells\|+2` |
| `asymBack_run` | 右锚回身 + 左搬（`back_run_gen_cfg` 的 `mkB`/`mkA` 版） | `\|bs\|+3` |
| `asymShift_run` | **主定理** = `asymScan_run` + `asymBack_run` | `2\|bs\|+4` |

配角：`headD_tail_cons6` / `tailD_tail_cons6`（块尾两格账）、`shiftContent6`（左搬内容账）。

**独立数值校验**（`#eval`，不依赖证明）：

```
asymShift.run 6 ⟨0,[mkA],1,[2,mkB]⟩ = {state 8, left [4], head 2, right [0,5]}   ✅（块 [1,2] → [2,0]）
asymShift.run 4 ⟨0,[mkA],1,[mkB]⟩   = {state 8, left [4], head 0, right [5]}     ✅（块 [1] → [0]）
```

---

## §2 任务 2：段间 `seq` 串联（四段全链，三次 `recast` 全显式）

`asymShift` 落在 `Fin 10` 状态；后面三段都是 `ℕ` 状态（`fillR`/`walkR`/`fillR mkA`）。
串联手法与 L92 `shiftFill6_run` 同款：`recast q' c`（带子一字不动、只换状态标号）+ `TM.run_add`。

| 定理 | 段 | 步数 |
|---|---|---|
| `asymFillTail` | `fillR` 的 **`A`/`P`/`B` 三元解耦**版：左锚 `A`、垫格旧值 `P`、垫格之后的锚 `B`（L92 `fillR_after_shift` 只允许 `P = B`） | `\|bs\|+1` |
| `asymShiftFill_run` | 移位 + 任意填充（`Fin 10 → ℕ`） | **`3\|bs\|+5`**（与 `shiftFill6_run` 同账） |
| `asymShiftFillNav_run` | + 导航（`walkR_walk`，`mkB :: k` 起走） | `+ \|k\|+2` |
| `asymCycle4_run` | + 回锚（`restore_right_mkA` = `fillR mkA` 实例） | `+ \|k'\|+2` |

`asymFillTail` 的存在理由（与 L92 的差异）：L92 的 `fillR_after_shift` 里
「垫格符号」与「垫格之后的锚」是**同一个参数**（`F`）——因为同符号锚时两者都是 `mkA`。
异锚情形下垫格是 `z0`、垫格之后是 `mkB`，两者必须分开，否则 `headD` 账对不上
（第一版就被 Lean 的 type mismatch 抓到了）。

`asymCycle4_run` 的结论（头/带子）：

```
⟨0, k'.reverse ++ x :: ((mkB :: k).reverse ++ s :: (bs.reverse ++ mkA :: p0)), mkA, rest3⟩
```

组装口径：取 `k = replicate (3d+3) z0` 即得 L92 的 `3d+5` 导航账
（`3|bs|+5 + (3d+4)`）；`k'` 取对应段长。

---

## §3 步数总账（本卡新增部分）

| 段 | 步数 | 与 L92 对照 |
|---|---|---|
| 非均匀锚左移 | `2\|bs\|+4` | **同** `shiftLeft_gen_cfg`（`2\|bs\|+4`）|
| + 任意填充 | `3\|bs\|+5` | **同** `shiftFill6_run`（`3\|bs\|+5`）|
| + 导航 | `+ \|k\|+2` | L92 `walkR_walk`（`\|k\|+1`，`k` 含 `mkB` 故 +1）|
| + 回锚 | `+ \|k'\|+2` | 同 L92 `restore_right_mkA` |

⇒ 换用非均匀锚**不额外花步数**（只是多 `+2` 个状态：10 vs 8）。

---

## §4 已证清单（本文件全部定理）

`z0` · `carryA` · `carryA_val` · `asymShift` · `carryA_ne_accept` · `carryA_ne_reject` ·
`asymShift_not_halted` · `asymShift_delta_carry` · `asymShift_delta_zero` · `asymShift_delta_one` ·
`asymShift_step_of` · `asymShift_step0_sym` · `asymShift_step0_mark` · `asymShift_step1` ·
`asymShift_step_carry_sym` · `asymShift_step_carry_mark` · `asymScan_run` ·
`headD_tail_cons6` · `tailD_tail_cons6` · `asymCarry_run` · `shiftContent6` · `asymBack_run` ·
`asymShift_run` · `asymShift_steps` · `asymFillTail` · `asymShiftFill_run` · `asymShiftFill_steps` ·
`asymShiftFillNav_run` · `asymShiftFillNav_steps` · `asymCycle4_run`。

---

## §5 拼 `step6TM_run` 还差什么（L92 §5 的更新）

1. ✅ ~~Cfg 级 shift~~（L92）。
2. ✅ ~~Cfg 级导航~~（L92）。
3. ✅ ~~多锚回绕模板~~（L92）。
4. ✅ ~~非均匀锚移位机~~（**本卡**：`asymShift` + `asymShift_run`）。
5. ⚠️ **镜像机 `asymShiftR`**（若 `dir = left` 要的是块右移）：**未建**，是本机的逐字镜像（§1 诚实条目 2）。
6. ❌ **δ 引擎**（`NOTES_L53_SYM6.md` §3.1）：`q'`/`s`/`dir` 不在带子上，必须由机器求值。
   **这仍是 `step6TM_run` 唯一真正的机器级缺口**（`3k + 2w+8` 状态账）。
7. ❌ **总装**（`step6TM_run` 本身；不在本卡/上卡范围）。
8. 账：`K6` 的状态项要用 **10**（或限定 4 符号块时用 8），其余不变；`K6 = O(d)` 不变。

## §6 交叉引用

* `PvsNP/UniversalShiftCfg.lean`（L92）：`shiftFill6_run`、`walkR_walk`、`restore_right_mkA`、`fillR_after_shift`、`recast`。
* `PvsNP/UniversalFinS6.lean`：`shiftTM`、`scan_run`、`carry_run_cfg` 的**模板**（`shiftTM_step_*`、`shiftContent`、`back_run_gen_cfg`）。
* `PvsNP/UniversalFinS10.lean`：`Sym6`、`mkA`、`mkB`、`f6`、`map_f6_no_mkA(_mkB)`。
* `PvsNP/UniversalStep6BC.lean`：`fillR`、`fillR_walk`、`fillR_step_write`、`recast`。
* `NOTES_L92_SHIFTCFG.md` §5、`NOTES_L53_SYM6.md` §2/§3.1。
