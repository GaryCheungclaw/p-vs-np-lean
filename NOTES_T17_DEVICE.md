# T17 · `DeviceLayer` 实例：进度与精确剩余

日期：2026-11-29 · 基线 HEAD `b2da708`（+T17 三次提交）· 新文件 `PvsNP/DeviceLayerInst.lean`
（零 sorry / admit；公理 ⊆ {propext, Classical.choice, Quot.sound} + `Quot.sound`/`propext` 的小件）

## 0. 结论（一句话）

缺口 `DeviceLayer` 的**三小件已拆成可验收的成品**：

* **(a) 内容无关前缀**：✅ 完成（`prefixTM`，`init x → homeAt (Sum.inl q) 1^n`，`2n+1` 步）；
* **(c) 分段 δ + 轨迹同步引擎**：✅ 完成（`segmentTM` 两相位 + `encode_run`/`sim_run`）；
* **(b) 数值拟合**：➡ 仍是**显式参数**（`t` + `q.eval n = n+2(t+1)`），通吃需 `EvalPolyTM`
  的 materialize（已有 NOTES_T7 记的缺件 1），本文件不改写它的地位。

**但 `DeviceLayer` 的实例还没落地**：还差「把 4 段机嵌进 `TM (Fin k) (Fin K)`」这一步
（状态/字母表用 `Fintype.equivFin` 编到 `Fin _`），见 §4。

## 1. (a) 前缀机 `prefixTM`（`DevPrefix`）

状态 `PS = p1 | w | back | rej`，字母表 `Option Bool`，`Q ⊕ PS` 里 `Sum.inl q` 是「在家」态。

| 定理 | 内容 | 步数 |
|---|---|---|
| `p1_step_nil/end/cons` | 第 0 格擦成空白、右移 | 1 |
| `w_run` | 右扫：`⟨w, P, some ub, pack fr⟩` → 左文全 `some true`、头在右端空白 | `\|fr\|+1` |
| `w_finish_cons` | 右端空白写 `true`、左移 | 1 |
| `back_run` | 左回：`⟨back, L ++ [none], some hb, r⟩`（`L` 无空白）→ 头落在唯一空白上 | `\|L\|+1` |
| `home_step` | 唯一空白上右移一格 → 在家形 | 1 |
| **`prefix_run`** | **`run (if x=[] then 1 else 2\|x\|+1) (init x) = homeAt (Sum.inl q) (replicate \|x\| true)`** | — |
| `homeCfg_eq` | 落点逐字形：`⟨inl q, [none], some true, pack 1^{n-1}⟩`（`n ≥ 1`） | 0 |
| `prefix_zone_entry` | 落点带子 + 状态重贴 = `zoneTM2` 的入口 `⟨inr (g (t+1)), [none], some true, pack 1^{n-1}⟩` | 0 |

（`homeCfg` 是把落点格局的类型钉死的 `def`，方便投影。）

## 2. (b) 时间多项式（`DevTime`）

* `prefix_time_poly`：`(if x=[] then 1 else 2|x|+1) ≤ (2X+3).eval |x|`；
* `chainSteps_poly`：`chainSteps n t ≤ ((2t²+6t+6) + (4+2t)·X).eval n`。

即：**（b）一旦给出固定的 `t` 与 `q.eval n = n+2(t+1)`，链段的段长确实被一个多项式压住**。
通吃所有 `q`（`t` 随 `n` 变）仍需 `EvalPolyTM` 的 materialize。

## 3. (c) 分段 δ + codec 引擎

### 3.1 `DevCodec`：轨迹同步（`DeviceLayer` 第 3/4 字段的引擎）

| 定理 | 内容 |
|---|---|
| `encode_run` | `N.step (enc c) = enc (M.step c)` ⇒ `N.run n (enc c) = enc (M.run n c)`（**零公理**） |
| `encode_run_init` | 再加 `enc (M.init x) = N.init x` ⇒ 初始形同步 |
| `sim_run` | 关系版：单步保 `sim` ⇒ 任意步保 `sim`（**零公理**） |
| `sim_accept_run` | 接管「接受保持」从单步升到 `n` 步 |

### 3.2 `DevStage`：两相位机 `segmentTM`（真·分段 δ）

状态空间 `Q₁ ⊕ Q₂`；左段态 `Sum.inl`、右段 `Sum.inr`；δ 在左段**停机态**
（`M₁.accept`/`M₁.reject`）上不跑 `M₁.δ`，而是 **1 步**重贴到 `Sum.inr M₂.start`（`Dir.stay`）。

| 定理 | 内容 |
|---|---|
| `step_of_not_halted` / `step_mk` | `step` 的显式展开（未停机 / 字面格局，无投影版） |
| `move_encL` / `move_encR` | `move` 的编码像（只需 `M₂.blank = M₁.blank`） |
| `segment_step_inl` | 左段未停机：`step` = `M₁.step` 的编码像 |
| `segment_step_inr` | 右段：`step` = `M₂.step` 的编码像 |
| `segment_seam` | 左段停机态：**1 步**到 `⟨inr M₂.start, l, a, r⟩`（带子逐字） |
| `segment_run_left` | 沿途不停机 ⇒ `run n (encL c) = encL (M₁.run n c)` |
| `segment_run_right` | 右段 `run n (encR c) = encR (M₂.run n c)`（`encode_run`） |
| `segment_run_to_M₂` | `run (n+1) (encL c) = encR ⟨M₂.start, 带子(M₁.run n c)⟩` |

## 4. 参数版装配（`DevLayer`）

* `deviceLayer_param`：`DeviceLayer` 九个字段逐条对上（`(b)` 的 `t`/`hfit` 不进 `DeviceLayer`，
  它进的是 `Tp`/`tp` 的构造）；
* `hsem_from_param`：`deviceLayer_param` + `HSemAssembly.hsem_of_device` ⇒ `SelfRefSem.HSem j q M T`。

## 5. 精确剩余（下一棒直接照做）

1. **Fin 嵌入**（~150 行）：给定 `[Fintype Qb]`，`e := (Fintype.equivFin Qb).symm` 之类，
   把 `TM Qb (Option Bool)` 搬到 `TM (Fin k) (Fin K)`（`k := Fintype.card Qb + c`、
   `K := 3`），用 `DevCodec.encode_run` 证 `sim`（`sim c c' := c' = enc c`）。
   注意：`DeviceLayer` 的 `Qb` 是**已被 `Q ⊕ WS` 形式定死**的（链的出口），
   实际做法是把 4 段机的状态空间当作一个 `Fintype`，一次编到 `Fin k`。
2. **嵌套 4 段**：`segment(segment(segment(prefixTM, shiftOne), zoneTM2), loopTM)`
   （`DevStage.segmentTM` 可嵌套，状态是嵌套的 `⊕`，最后一步编 `Fin`）。
3. **非停机事实**（每段 ~10-20 行）：`prefixTM`：`p1/w/back ≠ Sum.inl q`；
   `shiftOneTM`：`p1/c v/back ≠ Sum.inl q`；`zoneTM2` 已有 `ChainWire.zone2_not_halted_inr`。
4. **（b）通吃**：`q` 任意 ⇒ 需 `EvalPolyTM.materialize`（`NOTES_T7` 缺件 1）；
   若只做「固定 `t`」的实例，用 `DevTime.chainSteps_poly` + `prefix_time_poly` 即可。
5. 接缝步数 +1/段（`segment_seam` 是 1 步不是 0 步）：`DeviceLayer` 的 `Tp` 要加 3 步
   （3 个接缝），`hT` 照抄。

## 6. 验证

```
lake env lean -o .lake/build/lib/lean/PvsNP/HSemAssembly.olean PvsNP/HSemAssembly.lean   # 补 olean
lake env lean PvsNP/DeviceLayerInst.lean                                                # EXIT=0
```

零 sorry/admit；未改任何已存在 `.lean`（只新增本文件 + 本 NOTES + `scratch/audit_F.txt` 追加）。
