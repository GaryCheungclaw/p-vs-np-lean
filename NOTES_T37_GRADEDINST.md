# T37 · 分级设备层的机器级装配（`PvsNP/DeviceGradedInst.lean`）

承接 T35（`HsemGraded.lean`）NOTES §6 的唯一剩余缺口：`DeviceLayerGraded` 的
`sim` / `Tp` / `LoopBudget` 三件。本文件把老 `DeviceLayer` 的三段装配（前缀 / 编码 / 分段）
照搬到分级版上（内层机 `B (q.eval|x|)`）。HEAD `a367a42`。零 sorry/admit、未改任何已存在 `.lean`。

## 1. 三段各搬成没搬成

| 段 | 老件 | 分级版 | 结果 |
|---|---|---|---|
| 前缀 | `DevPrefix.prefix_run`（`2n+1` 步） | `TpPrefix` + `TpPrefix_spec`（`run (TpPrefix x) → homeAt (inl q) 1^{|x|}`）+ `TpPrefix_poly`（`TpPrefix x ≤ (2X+3).eval|x|`） | ✅ 搬成。前缀只吐「位置 0 空白、1 起全 true」，**不碰枚举环** ⇒ 与 `m` 无关，「位置不变」就是同名同式 |
| 编码 | `DevCodec.sim_run`（单步 ⇒ 每 `j` 步） | `graded_sim_run`（`N := loopTM (B m)`）+ `graded_sim_accept_run` | ✅ 一行套用。`sim_run` 的 `N` 是任意 `TM Q' Γ'` ⇒ **对内层机通用**，分级只换 `N` 的实例 |
| 分段 | `DevStage.segmentTM` / `DevFour.threeTM` / `three_run` | `graded_three_run`（`M₃ := loopTM (B m)`，`n₁+n₂+n₃+2` 步） | ✅ 直接套。`segmentTM` 是两台机的通用组合子；前提只多一条 `(loopTM (B m)).blank = M₂.blank`（`rfl` 级，`blank = none`） |
| 收口 | `DevLayer.deviceLayer_param` | `deviceLayerGraded_of_stepsync` / `hsemGraded_from_stepsync`；另有逐字对应的 `deviceLayerGraded_param` / `hsemGraded_from_param` | ✅ 新增：把「每 `j` 步同步」降到**逐 `x` 单步同步 + 前缀命中** |
| 实例 | `DevInstance.deviceLayer_inst` / `hsem_inst` | `deviceLayerGraded_inst` / `hsem_graded_inst` / `hsem_graded_inst_stepsync`（`q := X + C(2(t+1))`） | ✅ 成 |

## 2. 步数公式（用 `q.eval|x|` 表达）

- `LoopBudget (bb m) m = (2^m - 1)·(bb m + 2m + 7) + bb m + 1 + (m + 1)`，`m = q.eval|x|`
  （`loopBudget_at`，逐字展开）。
- `LoopBudget_mono_b : b₁ ≤ b₂ → LoopBudget b₁ m ≤ LoopBudget b₂ m`（`2^m-1` 是公共因子）。
- `graded_time_poly`：`(∀x, Tp x ≤ tp.eval|x|) → (∀m, bb m ≤ b) → T x ≤ tp.eval|x| + LoopBudget b (q.eval|x|)`。
  取 `tp := 2X+3`、`Tp := TpPrefix` 即「前缀段 + 环段」的完整账。
- 三段链（`three_run` 形式）：`n₁+n₂+n₃+2`，`n₁ = TpPrefix x`、`n₃ = LoopBudget (bb m) m`。

## 3. 收口的关键一步（T35 §6 的义务为什么被消掉）

`DeviceLayerGraded` 的 `sim` 只出现在 `M.run (Tp x + j)` 与 `loopTM (B m)` 第 `j` 步这一对格局上，
所以 `sim` 可以放成「**存在**一个逐 `x` 的 codec `simx x`」：

```
sim c c' := ∃ x, simx x c c'
```

- `hpre`：取见证 `x` 自己；
- `hsim`（每 `j` 步）：`graded_sim_run` 把 `hstep`（单步）升级为 `j` 步，再用
  `TM.run_add`（`M.run (Tp x + j) = M.run j (M.run (Tp x) ·)`）对齐时间；
- `hacc`：`loopTM` 的接受态恒为 `Sum.inr 4`（`gradedLoop_accept_eq : (loopTM (B m)).accept = (loopTM (B 0)).accept`，`rfl`），
  所以「验收条」可以统一写成 `(loopTM (B 0)).accept`，逐 `x` 拿来即用。

⇒ 「每 `j` 步同步」不再是要证的数学内容，而是编码引理的推论。剩下真正要造的只有
**逐 `x` 的 codec 单步同步**（`hstep`）与**前缀命中**（`hpre`）——这正是老 `DeviceLayer` 里
同样的两条（老版把它们塞在 `hsim`/`hpre` 参数里，分级版把 `hsim` 自动化了）。

## 4. 还剩什么（精确）

1. **具体机器 `M` 的 codec**：`simx x` / `hstep` / `hpre` 在真机（`prefixTM → zoneTM2 → loopTM` 的 fin 编码）
   上还没人写出来。这是**工程**（约「把 `Cfg` 三格搬家的投影引理」级别），不是逻辑缺口；
   本文件已证明它一旦给出就**足够**（且形式被压到最弱：单步 + 前缀命中）。
2. **`HFlipGraded B j` 在具体 `j` 上的见证**：`jWalk` 已可满足（T35），任意 `j` 无（本来就不该有）。
3. `q` 的数值拟合仍是显式参数（`qFixed t`，`q.eval n = n+2(t+1)`）；通吃需 `EvalPolyTM` materialize，
   与 T17/`ChainWire` 的老结论一致（`q = X`、`X+1` 已证死不成立）。

## 5. 验证与审计

- `lake env lean PvsNP/DeviceGradedInst.lean` → EXIT=0，0 error。
- 补了缺的 olean：`HsemGraded.olean`、`DeviceFull2.olean`（`lake env lean -o …`，单文件）。
- `#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 16 条）。
- 未改任何已存在 `.lean`；只新增 `PvsNP/DeviceGradedInst.lean` + 本 NOTES + `scratch/audit_F.txt` 追加。
