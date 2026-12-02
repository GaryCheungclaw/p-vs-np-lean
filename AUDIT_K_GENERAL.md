# AUDIT_K_GENERAL · 通用 k 审计（L7ay）

基线 commit：`aa0f1da`（L7au 写状态三连左向）
方法：只 grep 主定理签名 + 定点读 30 行；未通读、未 build、未改任何 `.lean`。

## 表

| # | 定理 | k 通用? | 实例化 k | 推广难点 |
|---|---|---|---|---|
| 1 | `StepFinal2.stepV2_run2` | ❌ | 1 | 全链 48 步、`R0` 里 `encodeV3 1`、七段 m=(7,1,10,4,2,3,6) 全硬编码 |
| 2 | `StepFinal2.leg_readS` / `leg_rew2` / `leg_rew3` / `leg_writeH` / `leg_rew4` / `leg_writeS` / `leg_rew5` | ❌ | 1 | 每个 leg 都拿 `v < 2`、`s' < 2`，子机是 `... 1` 实例 |
| 3 | `StepFinal2.cells_wpass` | ✅ | — | 已带 `(k : ℕ)`，但只服务 k=1 链，未被通用链引用 |
| 4 | `StepFinal2.preList_wpass` | ✅ | — | 同上 |
| 5 | `StepFinal.leg_readH` | ❌ | 1 | `ReadHeadV3TM.initCfg 1 [] v [] s' []` |
| 6 | `StepFinal.legH` | ❌ | 1 | 同 5，入口带面 `R0` 就是 k=1 编码尾 |
| 7 | `Read3Fixed.read3Fixed_full` | ✅ | — | 只需 `1 ≤ k`；`decide` 全用在 `Fin 7` 相位下标，不涉 k |
| 8 | `Read3Fixed.read3Fixed_q` | ✅ | — | 同 7 |
| 9 | `Read3Fixed.read3Fixed_qa` | ✅ | — | 同 7 |
| 10 | `Read3Fixed.read3Fixed_decide` | ❌ | 2 | 测试例（k=2,24 步），非主定理，不用管 |
| 11 | `Read3Run.read3_q` | ✅ | — | `hk : 1 ≤ k`（bit 编码需要） |
| 12 | `Read3Run.run_sim` | ✅ | — | 同上 |
| 13 | `WriteRewindShift.writeRewindShift_run` | ✅ | — | `0 < k` 真实前提，不是实例 |
| 14 | `WriteRewindShift.writeRewindShift_cells_eq` | ✅ | — | 同上 |
| 15 | `WriteRewindShiftL.writeRewindShiftL_run` | ✅ | — | 同上 |
| 16 | `WriteRewindShiftL.writeRewindShiftL_reject` | ✅ | — | 同上 |
| 17 | `WriteStateTriple.writeStateRewindShift_run` | ✅ | — | 签名无 k 假设，最干净 |
| 18 | `WriteStateTriple.writeStateRewindShift_cells_eq` | ✅ | — | 同上 |
| 19 | `WriteStateTripleL.writeStateRewindShiftL_run` | ✅ | — | 同上（L7au 新件） |
| 20 | `WriteStateTripleL.writeStateRewindShiftL_cells_eq` | ✅ | — | 同上 |
| 21 | `WriteEntryFull.writeEntryV3_run` | ✅ | — | `1 ≤ k` + `W` 长度前提 |
| 22 | `WriteEntryFull.writeEntryV3_run_gen` | ✅ | — | 同上，通用版 |
| 23 | `ScanTableV3.run_prefix` | ✅ | — | `0 < m`，与 k 无关 |
| 24 | `ScanTableV3.walk_take` | ✅ | — | 通用 |
| 25 | `ScanTableV3.run_one` | ✅ | — | 通用 |
| 26 | `ScanMatchV3.round_hit` | ✅ | — | `q,a < 2^k` |
| 27 | `ScanMatchV3.skip_run` | ✅ | — | 通用 |
| 28 | `ScanMatchV3.scanTable_round_last` | ✅ | — | `0 < m` |
| 29 | `MatchScanOpen.matchScan_accept_open` | ✅ | — | `q,a < 2^k`，open 形态 |
| 30 | `MatchScanOpen.matchScan_reject_q_open` | ✅ | — | 同上 |
| 31 | `ScanLoop.round_hit_open` | ✅ | — | 通用 |
| 32 | `ScanLoopLegs.matchScan_not_reject_before_full` | ✅ | — | `t ≤ 2k+2`，通用 |
| 33 | `ScanLoopLegs.rewindToSep_run` | ✅ | — | 签名根本不出现 k（对任意带面成立） |
| 34 | `ReadFieldFull.readFieldV3_run` | ✅ | — | `1 ≤ k` |
| 35 | `ReadBlkOut.readBlkOut_run` | ✅ | — | `1 ≤ k` |
| 36 | `ReadBlkOut.readBlkOut_val` | ✅ | — | 同上 |
| 37 | `SpaceLedgerV3.tapeLen_bound` | ✅ | — | `1 ≤ k` |
| 38 | `SpaceLedgerV3.tapeLen_step_eq` | ✅ | — | 完全通用 |
| 39 | `SpaceLedgerV3.tapeLen_sharp_k1` | ❌ | 1 | 故意是 k=1 记账实例，不改 |
| 40 | `SpaceLedgerV3.tapeLen_111` | ❌ | 1 | 数字验收例（5*10+2+8=20），测试用 |

**合计 40 行 / 32 个不同定理**（第 2 行含 7 个 leg）。

## 推广难度分级

- **易（20 条）**：签名已通用或根本不含 k —— 全部 `Write*` 四件套（8）、`Read3Fixed/Read3Run`（5）、`ScanTableV3/ScanMatchV3/MatchScanOpen/ScanLoop/ScanLoopLegs`（6）、`ReadFieldFull/ReadBlkOut`（3）、`SpaceLedgerV3`（2）、`rewindToSep_run`。**不需要改证明**，只差拼装。
- **中（4 条）**：机器定义通用，但定理结论钉在小常量或用例上 —— `SpaceLedgerV3` 三条 k=1 记账引理（设计如此）、`Read3Fixed_decide`（k=2 测试）。**不用修**，只别把测试当主定理。
- **难（3 组）**：k=1 被写进**机器定义**，不是签名层面能改的 —— `StepTMV2.Mph`（九个相位子机全部 `... 1`，`Qph` 也按 k=1 定类型）、`StepFinal2.stepV2_run2`（48 步链 + 七段 m 常数）、`StepFinal.legH/leg_readH`。

## 明天的推荐开工顺序（先易后难）

1. **SpaceLedgerV3** —— 零风险热身，先把 `tapeLen` 口径确认成通用（`tapeLen_closed/affine/bound` 已通用）。
2. **原语组**：`WriteRewindShift` → `WriteRewindShiftL` → `WriteStateTriple` → `WriteStateTripleL` → `ReadFieldFull` → `ReadBlkOut`（6 个文件，签名全通用，只拼 `Chain`）。
3. **扫描组**：`ScanTableV3` → `ScanMatchV3` → `MatchScanOpen` → `ScanLoop` → `ScanLoopLegs`。
4. **读机组**：`Read3Fixed` → `Read3Run`（`1 ≤ k`）。
5. **写项**：`WriteEntryFull`（`1 ≤ k`）。
6. **收口**：`StepFinal` → `StepFinal2`，**必须先重写 `StepTMV2.Mph`**。

### 三条拦路虎
1. **`StepTMV2.Mph` / `Qph`** —— 全部子机钉 `1`，通用化 = 重做相位系统类型与九个子机实例（影响所有下游）。
2. **`StepFinal2.stepV2_run2`** —— 48 步总账 + 七段固定 m 值，k 一变步数公式全变。
3. **`StepFinal.legH` / `leg_readH`** —— `ReadHeadV3TM 1` 直接写死，入口带面 `R0 = encodeV3 1` 也是 k=1 专用。

> 结论：**块 C 的 5/6 工作量已在通用 k 上就绪（20 条易）**，真正要动刀的只有 StepFinal 系谱这 3 组；明天不建议从 StepFinal 开始，会卡一天。
