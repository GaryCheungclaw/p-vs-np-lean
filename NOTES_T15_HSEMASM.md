# T15 · `hsem` 骨架装配（`PvsNP/HSemAssembly.lean`）

日期：2026-11-29 · 基线 HEAD `76f1214` · 新文件 `PvsNP/HSemAssembly.lean`（零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}）

## 0. 结论

`hsem` **装配完了**，但带两条显式假设：

```
hsem_of_device : DeviceLayer M T B q bb → hflip → SelfRefSem.HSem j q M T
```

* `DeviceLayer` = 机器层唯一缺口（一台 `M` + 编码关系 `sim` + 时间账），钉成可验收 `Prop`；
* `hflip` = 语义层唯一前提（内层机 ∎ 证书判定器，符号翻转），`SelfRefSem` 已有此说法。

`SelfRefSem.hsem_of_loop_layer` 的三条义务，逐条对账：

| 义务 | 内容 | 本文件状态 |
|---|---|---|
| `hdev` | `M` 接受 ⟺ `LoopSem B (q.eval|x|)` | ✅ `hdev_of_device_layer`（引 `LoopBudget` 有界判定 + `sim`） |
| `hbnd` | `∀m, ∃b, InnerOK B m b` | ✅ 由 `DeviceLayer` 的 `bb` 直接给出 |
| `hflip` | 内层机拒绝 ⟺ `OtmAccept j` | ➡ 原文假设（语义前提，非机器构造） |

## 1. 新证的四条（全是绿的）

| 引理 | 内容 | 备注 |
|---|---|---|
| `run_succ_eq_step` | `run (n+1) c = step (run n c)` | 零公理 |
| `run_eq_of_step_eq` | 逐点 `step` 相等 ⇒ `run` 相等（拼接工具） | 零公理 |
| `seam_chain_loop` | 链落点带子 + 状态重贴 = 枚举环起点（0 步，带子不动） | `EnumLoop.homeT_state`，只 propext |
| `loop_state_at_budget` | `LoopBudget b m` 步时 `state = accept ⟺ LoopSem B m` | 引 `loop_some_reject_accepts` + `loop_none` + `run_of_halted` |

`LoopBudget b m := (2^m - 1)*(b + 2m + 7) + b + 1 + (m + 1)` —— 环的**统一**时间界
（`loop_decides` 原本只有存在式，没有统一界；这是本文件补的）。

## 2. 链的两条硬限制（形式化反例）

链 B 段只给 `m = n + 2(t+1)`（严格 `> n`、同奇偶）。故：

* `chainFits_X_false`：`q = X`（`m = n`）链造不出；
* `chainFits_X_add_one_false`：`q = X + 1`（`m = n+1`）链造不出。

⇒ `ChainWire.chain_run` **只覆盖 `q.eval n ≡ n (mod 2)` 且 `≥ n+2`** 的那类 `q`
（如 `q = 2X + (2t+3)`）。一条模板链不可能通吃所有 `q`。

## 3. 唯一缺口：`DeviceLayer`（精确）

```lean
def DeviceLayer (M : TM (Fin k) (Fin K)) (T) (B : TM Qb (Option Bool)) (q) (bb) : Prop :=
  (∀ m, InnerOK B m (bb m)) ∧
  ∃ Tp tp sim,
    (∀ x, Tp x ≤ tp.eval x.length) ∧
    (∀ x, sim (M.run (Tp x) (M.init x)) (loopTM.start 在家 0^{q.eval|x|})) ∧
    (∀ x j, sim (M.run (Tp x + j) (M.init x)) ((loopTM B).run j 在家 0^{q.eval|x|})) ∧
    (∀ c c', sim c c' → (c.state = M.accept ↔ c'.state = loopTM.accept)) ∧
    (∀ x, T x = Tp x + LoopBudget (bb (q.eval x.length)) (q.eval x.length))
```

**类型硬事实**：`M : TM (Fin k) (Fin K)`，环的格局是 `Cfg (Qb ⊕ Fin 6) (Option Bool)` ——
逐字相等**不可能**，必须有编码关系 `sim`（仓库 `CfgCodec` 家族就是干这个的）。
所以缺口 = 「一台 `M` + 一份 codec」，拆成三小件：

| 小件 | 需要什么 | 估计 |
|---|---|---|
| (a) 内容无关前缀 | `x`（任意位）→ 链入口 `⟨inr (g (t+1)), [none], some true, pack 1^{n-1}⟩`，即擦 `x` 写 `1^n` | ~80–120 行（3 态扫描机 + `run` 归纳） |
| (b) 数值拟合 | `q.eval n = n + 2(t+1)`（§2 已证死 `q = X, X+1`）；通吃要靠 `EvalPolyTM` 的「materialize m」 | 已有 `NOTES_T7_HSEM` 记的缺件 1 |
| (c) 分段 δ + codec | `M` 在 zone 段按 `zδ2`、环段按 `loopTM.δ`；`sim` 的进/出与接受保持 | ~80–100 行（通用分段机 + 投影引理；可仿 `CfgCodec`） |

**验收形式**：假设 `DeviceLayer M T B q bb`（+ `hflip`）即得 `HSem` —— 已由 `hsem_of_device` 证死；
故任何人补上 `DeviceLayer` 的一个实例，`hsem` 立刻落地。

## 4. 判据

* 零 sorry / admit（`lake env lean PvsNP/HSemAssembly.lean` → EXIT=0）；
* 公理：`run_succ_eq_step` / `run_eq_of_step_eq` 零公理，`seam_chain_loop` 只 `propext`，
  其余 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）；
* 未改任何已存在 `.lean`。
