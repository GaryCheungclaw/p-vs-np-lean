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
