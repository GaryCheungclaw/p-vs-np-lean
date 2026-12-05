# 12 月 5 日宽度 3 容量支线小结

## 今天新增

- `Width3Capacity8Face47.lean`：`cap8_le_47`，n=8 上界 48 收到 47；`face_forced` 说 $|A|=48$ 时形状被强制为某个 $S_T$。
- `Width3Capacity8Face47Card.lean`：上述形状的基数账，`faceEven_card_three`、`Sset_card`、`exists_Sset_eq`。
- `Width3Capacity12Face.lean`：`cap12_le_512`，与鸽笼同界；`face_split_no_strict` 说这两条不等式推不出 511。
- `Width3Capacity13Face.lean`：`cap13_le_944`；`face_beats_pigeonhole` 给 $944<945$。
- `Width3Capacity12Witness.lean`：`maxCapacity3_12_ge`，n=12 下界 198，4096 点逐一 `decide`。
- `PigeonholeHalf.lean`：`sum_half_general`、`sum_half0`、`sum_half1`，及 `num5`..`num8`。
- `FaceFormulaNumeric.lean`：`face_le_pigeon`、`counterexample15`、`strictness_claim_false`。
- `SwitchingInstance.lean`：`badCount_three_one_le`、`instance_ok`、`instance_ok_nonvacuous`。

## 三条诚实的负面结论

1. 劈半恒等式只重导鸽笼界，推不出面拆分。n=5 取 $A=\mathrm{OddSet}_5$，$(a,b)=(4,5)$ 给 $|A|\le 9$，真值 8。
2. `t=2` 的 switching 实例空真：`instance_ok` 成立但坏计数恒 0。有内容的是 t=1 的 `instance_ok_nonvacuous`，最坏 $7/27$。
3. n=13 下界未知，上界 944 是机检的，下界没有构造。

## What this does not show

- 不给 cap3(n) 精确值：n=8 为 [36,47]，n=12 为 [198,512]，n=13 为 [未知,944]。
- 不证明 n=8 的 47 可达，只说明 48 这条路走不通。
- 不是 AC⁰ 下界，不是复杂性类分离，只关于深度 2、宽 3 的有限计数。
- 没有一般 n 公式；`face_le_pigeon` 只是数值比较，不是新上界。
- 不声称 switching lemma 本体已证，仓库内只有 n=3 的具体实例与计数弱结论。
