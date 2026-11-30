# L234 · 地标机收尾（`ins1TM` + 单符号整步合成 + 逐轮总账）

**文件**：`PvsNP/InterpBTranscribeFin4LandmarkRun.lean`（新；不改任何已存在 `.lean`）
**import**：`InterpBTranscribeFin4Step`（`exStepTM`/`exStep_run`）+ `InterpBTranscribeFin4Landmark`（L229 的 `landTM` 那套）。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（逐条 `#print axioms` 已跑）。

## 1. `ins1TM`：插 1 格、后缀右移 1

状态 `⟨a, ph⟩`（一格延迟线）。`run` 相位：`a = ⊥ ∧ 当前格 = ⊥` ⇒ `done`；否则写 `a`、右移、延迟线吞当前格。
与 L223 的 `ins3TM` 同型但窄两格（地标方案里 `▷` 与下一符号之间只隔 1 格，所以只需挪 1）。

| 定理 | 内容 |
|---|---|
| `ins1_not_halted` | 非 `done` 不停机 |
| `ins1_step_cons` / `_nil` / `_blank` | 单步三种情形 |
| **`ins1_run`** | `\|R\|+1+1` 步把 `a` 与 `g::R` 原序写出（整体右移 1 格），头落其后空白，延迟线清空 |
| `ins1_allCells` / `ins1_allCells₀` | 纸带效果 `L.reverse ++ [a] ++ (g::R) ++ [⊥]`；`a := ⊥` 即插 1 空白 |
| `ins1_cost` | `\|R\|+1+1 ≤ 2(\|R\|+1)` |

> 用途：地标机每轮结束时把 `▷` 挪到新块右侧 ⇒ 就是 `ins1_allCells` 取 `a := mark`（**无需新机**，
> `a` 是泛型参数，直接实例化）。

## 2. `landStepTM`：`landTM` 相 + `exStepTM` 单符号整步（合成一台机）

状态 `⟨ph, es⟩`：`ph : sc | ad | ck | es | ht`（地标相位），`es : ESSt Γ`（`exStepTM` 子状态）。

* `sc/ad/ck` 与 L229 `landTM` 同相（`ck` 判空：`⊥` ⇒ `ht`；否则 **一步**重置 `es` 到起点并进 `es` 相）；
* **`es` 相位无条件把一步委托给 `exStepTM`**：`δ ⟨es⟩ g := let ⟨es',a',d⟩ := (exStepTM …).δ es g; (⟨LxPh.es,es'⟩,a',d)`。
  `exStepTM` 停机（`es.ph = done`）时其 `δ` 本就是恒等，所以**不需要任何「未停机」前提**——这是本卡的关键简化。

| 定理 | 内容 |
|---|---|
| `lx_not_halted` | `ht` 以外不停机 |
| `exStep_halt_ph` | `exStepTM` 停在停机态 ⇒ 子状态相位 `= done` |
| `move_lx` | 两台机 `blank` 相同时，`TM.move` 的纸带部分逐格一致（只状态上抬） |
| **`lx_step_es`** | 委托模拟单步：`es` 相一步 = `exStepTM` 一步的状态上抬（**无条件**） |
| **`lx_sim`** | 委托模拟 `n` 步（**无条件**，归纳） |
| `lx_step_ck_go` | 判空遇非空白 ⇒ 1 步进 `es`、子状态重置到 `lxStart pad` |
| **`land_step_run`** | **单符号整步**：`1 + (4+1+(\|R\|+1+3))` 步 = 判空 1 步 + `exStep_run`；纸带效果 = 写出 `(blk c)` 4 格、后缀 `g::R` 右移 3 格、头落其后空白 |

> 步数与 L226 `exStep_cost` 一致（每符号 `≤ 2(\|R\|+1)+8`），故三件套（`ins1` + `land` 扫描 + `exStep`）
> 每符号总账仍 ≤ `4s+10` 量级，落在 `transcribeCost` 的二次预算内。

## 3. 逐轮总账（算术闭合）

`land_suffix_sum_le`：`Σ_{i<L}(2(L−i)+8) ≤ L(2L+8)`（每项 ≤ `2L+8`）。
`land_multi_cost`：`Σ_{s≤L}(2s+8) ≤ transcribeCost L`（接 L229 `land_total_cost`）。

## 4. 剩余缺口（诚实交接）

`land_multi_run`（`L` 个符号的**整机** `run`，出口 = 展开完成带形）**仍未写**。缺的不是想法，是
**两段胶水**，都要在 `LxSt` 上重证 L229 的扫描段（状态上抬，纯机械）：

1. **扫描段上抬**：`land_scan_run` / `land_reach_next` / `land_progress` 在 `LxSt` 上的版本
   （`sc/ad/ck` 与 `landTM` 完全同相，纸带步相同；可仿本卡 `lx_step_es` 写一个 `lx_step_sc/ad/ck` + `run` 闭式）。
2. **整轮回位**：`exStep` 完事后头停在插入段后的空白上，要**回扫到 `▷`**（左走，判据 `g = mark`；
   即 L229 `land_scan_run` 的复用）再 `ins1_allCells (a := mark)` 把 `▷` 挪到新块右侧，回到 `sc` 相。
   单轮步数 `≤ 2s+8`，对 `s = L..1` 求和即 `land_multi_cost`。

⚠️ 不要退回「无地标的 `backTM`」（L226 §2）：它停在最右空白，正是障碍 B。
