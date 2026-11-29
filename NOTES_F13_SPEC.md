# NOTES_F13_SPEC — `SubAnswerSpec` 实例（`qSub` 落到 `Fin 4 × Fin 2` 空间版）

> 文件：`PvsNP/AskSubSpec.lean`（`namespace PvsNP.AskSubSpec`，`import PvsNP.AskQueryDep`）
> 验证：`lake env lean PvsNP/AskSubSpec.lean` ⇒ **EXIT=0**（零 sorry / 零 admit）

## 1. 做了什么（F12 §5.2 第 2 条）

`qSubF : TM (Fin 4) (Fin 2)`：`0` 起 / `1` 中转 / `2` accept / `3` reject，
`blank = 0`、`hw = 1`、`inp b = if b then 1 else 0`。

⚠️ 与 F12 的 `qSub` 的差别（必须说清）：`TM.init` 把头**放在首符号上**，不是空白左邻，
所以不右移；`δ 0 a = (1,a,stay)`、`δ 1 a = (if a = 1 then 2 else 3, a, stay)`。
语义仍是「查询块首符号」（`[]` 时头格 = 空白 `0 ≠ 1 ⇒ reject`），与 F12 `qSub` 逐字一致。

| 定理 | 内容 |
|---|---|
| `qSubF_step0` / `qSubF_step1` | 两步级引理（带子逐字） |
| `qSubF_run2_nil` / `qSubF_run2_cons` | 2 步闭式（`[] ⇒ 3`；`b::bs ⇒ if b then 2 else 3`） |
| `qSubF_halts` | `haltsWithin z 2` |
| `qSubF_run2_space` | `space(run 2) ≤ |z|+2` |
| `qSubF_space_run` | **任意** `i`：`space(run i) ≤ |z|+2`（`interval_cases` + `run_stable`） |
| `acceptsInSpaceBound_eq_of_run` | 机器层小引理：全程装得下 + 第 `t` 步格局 = 第 `tmax` 步 ⇒ `acceptsInSpaceBound = decide(第 t 步 = accept)` |
| `two_le_configCount` | `2 ≤ configCount 4 2 S` |
| **`qSubF_acceptsInSpace`** | `acceptsInSpace qSubF z (|z|^2+2) = qAns z` |
| **`qSub_spec`** | `AskDevice.SubAnswerSpec qAns 2`（`{k:=4, m:=2, M:=qSubF, d:=0}`） |

空间链：`|z|+2 ≤ |z|^2+2`（`Nat.le_mul_self` + `pow_two`）；`D = 2` 因此够。

## 2. 踩坑

- `Cfg.space` 只吃长度，但 `simp [Cfg.space]` 后常剩 `1 + bs.length ≤ bs.length + 1 + 2` →
  统一补 `omega`。
- `run 0 c` 不会自动约掉（`rw` 匹配不上）→ 先 `show (qSubF.init z).space ≤ _`。
- `haltsWithin` 的 disjunction 分支用 `decide` 不行（有自由变量 `bs`）→ `cases b` 后
  分别 `exact Or.inr rfl` / `Or.inl rfl`（`if false then ..` 有 defeq 约简）。
- `two_le_configCount`：`omega` 遇 `3^S` 乘积会误判 → 用 `calc` 分三段。

## 3. 逐 `r'` 版（`hangHalt_run` 的瓶颈拆掉）

| 定理 | 内容 |
|---|---|
| `hang_scan_run_exact` | 扫描段**闭式**：`run (l+2) ⟨scan,l,g,r⟩ = ⟨pending,[],blank,l.reverse ++ g::r⟩`（`AskHang.hang`） |
| `hangHalt_pre_run_exact` | 检测段闭式：`t+1+(k+2)` 步后右带**恰为** `left.reverse ++ head :: right`（检测前内层格局） |
| `hangHalt_run_at` | 主定理：前提 `hblk` 把检测出口与**具体块** `z` 对上，子机结论只吃 `hbacc z`（不再 `∀ r'`），结论带子 = `S.run b …z` 的带子、真停机 `Ctl.acc` |

关键：`hangHalt_run` 的 `∃ r'` 一旦换成闭式，`∀ r'` 前提自然塌缩到一个点。

## 4. 一般形字面闭环（一条，附带一个诚实说明）

`qSubR`：右移版子机（`0` 上右移扫进块、`1` 上判块首），`Fin 4 × Fin 2`，2 步落 `acc/rej`。

`hangHalt_run_qSubR_yes`：外机 `M : TM Q (Fin 2)` 任意、子机 `qSubR`、检测出口块 = `1 :: rest`
⇒ 整机 `t+1+(k+2)+4` 步真停机在 `Ctl.acc`，带子 `[0] / 1 / rest`。

⚠️ **诚实说清**：在 `Fin 2` 上这条**没有拒绝侧**——检测段保证块首格 `head ≠ M.blank`，
`blank = 0` ⇒ 块首只能是 `1` ⇒ 恒接受。「答案随查询变」要在 `hangHalt` 层表达，
字母表至少 3 个符号（`blank / 0 / 1`），子机认 `1` 才接受、认 `2` 就拒绝。
F12 §3.5 的 `askRoundB_depends_real_literal` 已在 `decide` 层给出实例级依赖；一般形要再起一台
`Fin 3` 子机 + 同款 `run_at`，本棒没做（预算）。

## 5. 公理实测（`#print axioms`）

- `qSub_spec`、`qSubF_acceptsInSpace` ⇒ `{propext, Classical.choice, Quot.sound}`
- `hangHalt_run_at`、`hangHalt_pre_run_exact` ⇒ `{propext, Quot.sound}`

零 sorry / 零 admit；未改任何已存在的 `.lean`。
