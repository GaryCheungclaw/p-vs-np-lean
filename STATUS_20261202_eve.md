# STATUS 2026-12-02 傍晚（17:28）

HEAD `c62c77e`。今日 commit 数：308（`git log --since="2026-12-02 00:00" --oneline | wc -l`）。
本文只记事实与未做项，所有断言带文件与行号或 commit。

## 一、三条主线

### 1. 通用 k 收口

- 九段总账落到 `12k+36`：`LegTransportM.lean:227 stepV2_run_general_fully_closed`（`ec76cfa`，无任何 `c*_eq`/`Leg` 前提）。
- k=1 回归：`K2Smoke.lean` 项直接顶旧型（`fd7cbba`）；k=2 烟雾 60 步跑通（`7801ceb`）。
- 分段闭式：readH `2k+5`、readS `3k+7`、writeH `k+1`、writeS `2k+4`，七段全对上（`9b89e61`）。

### 2. 发带机

- 段 C②：`EmitRunC.lean:16` 记 `5k+7` 步，主定理在 `:247`（`60cb67f`）。
- 全机总账：`EmitAccReach.lean:13` 段 A–D `11k+14` + 尾段 `2k+4` + eHome `5k+8` = `18k+26`（`3c90279`）。
- 适配机：`EmitAdapter.lean:105 def queueMove`，出口带面逐字搬到 `endSt` 之后（`0c0eeb3`）。
- 未做：`queueMove` 的 δ 按参数重写（见病灶 2），尚未压成固定转移表；尾部清空与状态嵌入也缺（`EmitAdapter.lean` 头部自述）。

### 3. Savitch

- 计数器：`SavitchStack.lean:46 structure Counter`、`:256 depthLoop_at_log_depth`（`24deea8`）。
- 显式栈：`SavitchStackTM.lean:134 pushStep`、`:159 popStep`、`:200 downRun`（`24cfdbd`）。
- 空间桥：`SavitchSpaceBridge.lean:67 spaceOfStack`、`:73 spaceOfStack_eq`、`:130 savitch_space_bound`（`ebea94b`）。
- 控制图：`SavitchControl.lean:155 control_complete`、`:176 no_dead_point`、`:197 control_graph_complete`（`9bed406`）。
- 真 δ：`SavitchRealControl.lean:71 realTM8`（`Fin 64`）、`:205 step_eq_ctrl`（全 16 相位）、`:271 start_moves`（`c62c77e`）。

## 二、五次数值或口径被推翻

1. 手算 `5k+8` 实为 `5k+7`：`EmitRunC.lean:16` 记录预研多算 1 步，收尾只有 mode5 一步（`60cb67f`）。
2. 总账 `17k+26` 实为 `18k+26`：`EmitFullFixed.lean:21-22` 写明老 eHome 段由 `4k+8` 变 `5k+8`，不是只多 `k`（`87557fc`）。
3. `exitTape 0 = 2`：`TStepFeedback.lean:173 exitTape_zero_eq_two`，对所有 `v s'` 逐字相等，带面分不开 d=0 与 d=2（`7a46a83`）。
4. `realTM3_always_accepts`：`SavitchEndToEnd.lean:46` 证明 realTM3 对任意输入都接受，init 扫完必落空白，test 无 z0 路（`34f1028`）。
5. `[F,T]` 误判为接受：`SavitchPairRead.lean:10` 指出 realTM4 只读末位，`[F,T]` 也接受；`:200` 给出 realTM5 修正后 `[F,T]` 落 reject（`b4d1658`）。

## 三、三个结构性病灶

1. `pend` 进不了有限状态：`SavitchGapClose.lean:201 pend_bits_unbounded`、`:207 pend_states_unbounded`，第 d 层 `pend` 是整帧，`2 * frameWidth n` 比特随 n 无界（`cefd8e2`）。
2. `queueMove` 按参数重写是假机器：`EmitAdapter.lean:105 def queueMove (k s na nq' na' nd : ℕ)`，换一组参数就是另一台机器，δ 不是固定转移表（`0c0eeb3`）。
3. `init` 是死点：`SavitchFullRun.lean:143 init_fixed` 证明 init 相位真 δ 恒等；`:16-19` 写明 `run k start = start`、`never_halts_from_start`，活起点只能是 `pushRd`（`f7b8e99`）。

## 四、Savitch 现状（截至 c62c77e）

- 状态数 64：`SavitchRealControl.lean:71` 用 `Fin 64`，不随 n 变。
- 16 相位全真 δ：`SavitchRealControl.lean:205 step_eq_ctrl` 逐相位 `step ∘ enc = enc ∘ stepK9`。
- 控制图无死点：`SavitchControl.lean:176 no_dead_point`（除 halt 外每相位有出边）。
- 起点能动：`SavitchRealControl.lean:271 start_moves`，`realTM8.run 1 start ≠ start`，落到 `st7 test bl`，带面一格没动。
- 剩 5 条边单带一步做不到（`SavitchRealControl.lean:29-46`）：
  1. `back → mergeAll/Any`：头格是进位符，merge 头在 scratch 区，至少 2 相。
  2. `backOpen → readParent`：readParent 头在 `parentAccOffset n = 2W+2`，至少 2W+3 相。
  3. `popRd → base`（空栈分支）：真 δ 只写空白转 popMv，要测空需再插 1 相。
  4. `depthInc → pushRd`：真 δ 直接收在 back，差 1 相。
  5. `merge* → depthDec`：同上，差 1 相。

## 五、明天开工建议

先做「差 1 相」那三条，改 δ 表即可，不新增状态数：

1. `popRd → base`：popRd 读头为空白时直接转 base，不转 popMv。
2. `depthInc → pushRd`：depthInc 收尾直接转 pushRd，不经 back。
3. `merge* → depthDec`：mergeAll/mergeAny 收尾直接转 depthDec，不经 back。

做完再攻 `back → merge*`（需 2 相）与 `backOpen → readParent`（需 2W+3 相）。
未做：`SavitchLiftMachineOpen` 仍未接上（`SavitchLift.lean:267` 是 `def`）；`cfgAdj` 仍未编译成 TM（`NondetTM.lean:249` 是 `def`）。
