# NOTES_L243_DEBT —— `gate.sh --fast` 为什么红（存量债诊断，只诊断不改代码）

- 日期：2026-11-30
- 范围：`projects/frontier/p-vs-np-lean`
- 铁律遵守：**未改任何 `.lean`**、未 `git add -A`、未 `lake build`
- 命令：`bash tools/gate.sh --fast`（跳全量构建，只跑 ② 公理审计 + ③ 文档核对）

## 0. 一句话结论

`gate.sh --fast` 的红只有**两个独立根因**：

| 关卡 | 症状 | 真正根因 | 修 1 个文件几行 |
|---|---|---|---|
| ② 公理审计 | 7 条 `Unknown constant` | `Audit.lean` **少一行 `import PvsNP.RoundRegionReset`**（定理全都存在，olean 也现成） | **1 行** |
| ③ 文档核对 | 189 条"假声称" | `tools/check_docs.py` 的启发式太粗（外部 Mathlib 名 / 下划线后缀碎片 / NOTES 文件名 / 散文小节名全被当成"假声称"） | **~15 行 + 一张白名单** |

**没有一条真正的编译错误。** 今日交付件本身零问题，红的两处都是存量债。

## 1. 分类

### ① `unknown constant`（缺失依赖）—— 7 条，1 个根因

```
Audit.lean:1625:14 Unknown constant `PvsNP.RoundRegionReset.reset_run`
Audit.lean:1626:14 Unknown constant `PvsNP.RoundRegionReset.reset_noHalt`
Audit.lean:1627:14 Unknown constant `PvsNP.RoundRegionReset.trip2_run`
Audit.lean:1628:14 Unknown constant `PvsNP.RoundRegionReset.loopK_family_run`
Audit.lean:1629:14 Unknown constant `PvsNP.RoundRegionReset.loopK_trip2_run`
Audit.lean:1630:14 Unknown constant `PvsNP.RoundRegionReset.seqTrip_run`
Audit.lean:1631:14 Unknown constant `PvsNP.RoundRegionReset.reset_demo`
```

**定性：不是"从来没定义过"，也不是"改名了"，是 Audit.lean 没 import 这个模块。**

证据（逐条核过）：

1. `PvsNP/RoundRegionReset.lean` 存在，64KB，7 个 decl 全在源码里：
   - `reset_run` L517 · `reset_noHalt` L1192 · `trip2_run` L1091 · `loopK_family_run` L1147 · `loopK_trip2_run` L1161 · `seqTrip_run` L860 · `reset_demo` L566（全部 `theorem`，签名齐）
2. olean 已构建且**晚于源码**：源码 `Nov 29 11:57:15`，`.lake/build/lib/lean/PvsNP/RoundRegionReset.olean` `Nov 29 11:59:59`，1.5MB → 当时编译通过。
3. `RoundRegionReset.lean` 里 `sorry`/`admit` 只出现在 docstring 一行「交付（零 sorry、零 admit）」，**真实 sorry 数 = 0** → 加 import 后审计不会冒出 `sorryAx`。
4. `grep -c '^import PvsNP.RoundRegionReset' Audit.lean` = **0**。Audit.lean 共 68 条 import，没有这一条；文件里 `RoundRegionReset` 只出现在 L1605 起的注释登记行和 L1625–1631 的 `#print axioms`。

**为什么之前"验过"却没进 gate**：登记卡上写明「只 `lake env lean` 验过」。单文件 `lake env lean` 会自己把 import 补上（或直接编该文件），而 Audit.lean 是**另一份文件**，漏了 import 就只在 gate 里炸。这是纯粹的登记遗漏，不是证明缺口。

### ② docstring / 文档假声称 —— 189 条，102 个 `.lean` 文件

`tools/check_docs.py` 扫所有 `PvsNP/*.lean` 的**正文（含注释）**里反引号包的名字，凡不在"全项目声明名集合"里就报。189 条按成因分桶（脚本 `/tmp/l243_buckets.py`）：

| 亚类 | 条数 | 说明 | 性质 |
|---|---|---|---|
| `_` 开头的后缀碎片 | 51 | `_run` / `_accepts` / `_reject` / `_car1_noHalt` 等，散文中指"该模块的 `X_run`" | 检查器误报（散文省略写法） |
| `NOTES_*` 笔记文件名 | 9 | `NOTES_E2_SHIFT`、`NOTES_P31_RUNTIME_FETCH`、`NOTES_G3B_PLAN`、`GAP_AUDIT_2` | 检查器误报（少了 `.md` 没被文件过滤掉） |
| 外部命名空间（Mathlib） | 8 | `List.cons_append`、`List.drop_drop`、`Nat.mul_le_mul`、`Polynomial.eval_eq_sum_range`、`List.replicate_add`、`List.tail_cons`、`List.drop_map` | 检查器误报（**只认本项目声明，不认 Mathlib**） |
| 同文件里有近似后缀的 decl | 9 | 如 `Whole2Bridge.whole2_then_bridge_run_steps` 附近的近似名 | 半真（名字对不上，但方向对） |
| **真·点了名但没有这个 decl** | **112** | 见 §5 全表 | 需人判：散文小节名 / 待建目标 / 真陈旧声称 |

**189/189 全部落在注释里**（用 block-comment 感知扫描核对：`/-! … -/`、`/-- … -/`、`--` 行内），**没有一处在代码位置** → 不影响 `lake build`，只影响 gate ③。

典型三例（就是任务要的三个样本）：

1. `PvsNP/AskLoop.lean: _run` —— 在模块头 `/-! … -/` 里：
   「`askSingleDecider`：`askRound` 经 `TM.reindex` 装成真正的 `SpaceDecider`（照 F5 `askDecider` 的老路），给 `_run`（整趟步数）与 `_accepts`（界够就判真）。」
   实际定理叫 `askRound_run`（L78）/ `askSingleDecider_accepts`（L268）。**纯散文省略名，零实质问题。**
2. `PvsNP/SpaceInterp.lean: interp_run` / `interp_space` —— 文件头表格的 §2/§3 **小节标题名**：
   「§2 `interp_run`：解释器轨迹 = 原机的 `orun`（含空间单调）」。
   实际定理是 `interpRun_inner`（L143）/ `interp_space_le`（L234）/ `interp_space_poly`（L239）。**纯注释。**
3. `PvsNP/DblH.lean: NOTES_E2_SHIFT` —— 「…见 `NOTES_E2_SHIFT`」，指的是 `NOTES_E2_SHIFT.md` 这份笔记。**纯注释，检查器缺一条文件名规则。**

第四个（真·陈旧声称的样板）：`PvsNP/IterStitch.lean` 的模块头把 `MulU.mulU_run_tail`、`RoundMove.roundMove_run_tail`、`AddU.addU_run_tail`、`TmplReemit.tmplReemit_run_tail`、`mulU_out_cfS`、`iterStep_tail_gap` 当成"已交付可用定理"列出，但这些名字**全项目不存在**（`MulU.lean` 里只有 `mulU_run`，无 `_tail` 变体）。这一类才是真正要处理的债。

### ③ 真正的编译错误 —— 0 条

`--fast` 跳过了构建，所以严格说没验全量构建；但：RoundRegionReset 的 olean 存在且新于源码，`RoundRegionReset.lean` 零 sorry，gate ② 只有 unknownIdentifier（缺 import 的必然表现，不是语法/类型错）。L239 也确认今日构建是绿的。**结论：无真编译错误。**

## 2. 最小修复路径（分档，全部只写在纸面，未执行）

### T0 —— 让 gate ② 变绿（必须，1 行，1 文件）

`Audit.lean` 第 20 行附近（import 块尾部）加：

```lean
import PvsNP.RoundRegionReset
```

- 工作量：1 行。不需要重新构建库（olean 现成，`lake env lean Audit.lean` 直接吃）。
- 风险：极低。唯一副作用是审计输出里多 7 条 `depends on axioms`；预期全是 `[propext, Quot.sound, Classical.choice]` 白名单内，且无 `sorryAx`（源文件零 sorry）。
- 卡：**1 张卡**。

### T1 —— 让 gate ③ 变绿（两个方案，二选一）

**方案 A（推荐，改检查器，不碰老文件）**：`tools/check_docs.py` 加 4 条规则，一次干掉 189 里约 70 条纯误报：

```python
# 1) 外部命名空间的常见前缀直接放过（本项目只认自己的声明，Mathlib 的认不出）
EXTERNAL = ("List.", "Nat.", "Polynomial.", "Finset.", "Array.", "Option.",
            "Bool.", "Fin.", "Prod.", "Function.", "Set.", "Multiset.")
if cand.startswith(EXTERNAL):
    continue

# 2) 常见 tactic / 核心引理名（散文里点 tactic 名很常见）
TACTICS = {"interval_cases", "fin_cases", "native_decide", "omega", "simp",
           "decide", "rfl", "rwa", "exact", "pow_succ", "if_pos", "le_of_eq",
           "decide_eq_true_eq", "getLastD_cons"}
if cand in TACTICS:
    continue

# 3) 下划线开头的后缀碎片：按"本文件某个声明以它结尾"判定
if cand.startswith("_"):
    own = [n for n in names if n.endswith(cand)]
    if own:
        continue

# 4) NOTES_* / GAP_AUDIT_* 这类笔记名（漏了 .md）
if cand.startswith(("NOTES_", "GAP_", "HANDOFF_", "AUTORUN_")):
    continue
```

同时（可选）加一个 `tools/docs_whitelist.txt`：每行 `文件名<TAB>名字<TAB>理由`，装剩下的**真·陈旧声称**（`step6TM_run`、`interp_run`、`certSearchTM` 之类"待建目标被写成已交付"）。这样 gate ③ 有约束力，又不逼着改 66 个老文件。
- 工作量：1 个文件 ~15 行 + 1 张白名单（首批 ~60–110 行）。卡：**1～2 张**。

**方案 B（改老文件注释）**：逐条改 189 处注释（102 个文件），把碎片换成真名、把 `NOTES_X` 补 `.md`、把小节名改成真定理名。
- 工作量：**66～102 个 `.lean` 文件、189 处编辑**。而且 `AGENTS.md` 说明动老文件要 Gary 点头。卡：**一张大卡（或 5–8 张按目录切）**，风险是手误改到代码行（本次扫描证明 189 条都在注释里，但编辑时仍可能串行）。
- 不推荐先做 B：同样能变绿，但成本高 20 倍，且把"检查器太粗"这个真问题掩盖掉了。

### T2 —— 真·陈旧声称的实质处理（可延后）

112 条里大部分是"散文小节名/待建目标"（如 `step6TM_run` 被 17 处引用，实际交付的是 `step6TM_run_left/right/stay`）。这些是**文档口径债**，不是证明债。建议：
- 白名单里逐条写理由（"待建目标，非已交付"），让 gate 保持红→绿的同时留下可见清单；
- 真正影响叙事的两处（`IterStitch` 的 4 个 `*_run_tail`、`Whole2*` 的 2 条）另开一张卡改成真名或标成 TODO。

## 3. 硬结论：让 `gate.sh --fast` 变绿，要改几个文件、几张卡？

- **最小可行（推荐）**：`Audit.lean`（+1 行 import）＋ `tools/check_docs.py`（+~15 行）＋ 可选 `tools/docs_whitelist.txt`（新增）→ **2～3 个文件，2 张卡，零证明工作**，预计 30–45 分钟。
- **彻底版（改老文件）**：1（Audit.lean）＋ **66～102 个 `.lean`** 的 189 处注释 → 5～8 张卡、需 Gary 逐批批准，最容易在编辑时手滑。
- **必须补的定义：0 个。** 7 条 `unknown constant` 全是 import 遗漏，不是真缺定理。这是本次诊断最值钱的一条。

## 4. 附：112 条"真·点名无此 decl"按文件聚合

（`_` 后缀碎片 51、`NOTES_*` 9、Mathlib 外部名 8、近似后缀 9 已在 §1② 分桶，不重复列。）

- `AskQueryDep`: `dep_demo`
- `AskSubFin3`: `run_at` ×3
- `AskVsOracle`: `ask_is_boundedOracle`
- `BridgeFull`: `step_safe` ×2
- `CertSearch`: `certSearchTM` ×3
- `CleanVerifierTwoTape`: `buf_nil_step_iff`
- `CopyNoHalt`: `cr_skipToZ`
- `CrossMove`: `cross_run`
- `CtrCount`: `interval_cases`（tactic 名，散文）
- `EnumLoopOracle`: `B.toTM`
- `EvalTail`: `seamFull_run`
- `Finitize`: `delta_closed`
- `HangKRej`: `run_at_zOf`
- `InterpBEncInvariant`: `route_live`
- `InterpBMachineOTM`: `M.toTM` ×2
- `InterpBMachineWrite`: `l201_summary`
- `InterpBSlack`: `le_of_eq`
- `InterpBTranscribeRun`: `tr_step_rw0` `tr_step_rw`
- `IterStitch`: `mulU_out_cfS` `iterStep_tail_gap` `MulU.mulU_run_tail` `RoundMove.roundMove_run_tail` `AddU.addU_run_tail` `TmplReemit.tmplReemit_run_tail`
- `MulVarHornerPoly`: `c_K`
- `MulVarRound`: `sepU_run_1_1`
- `MvFrontEnc`: `hornerFront_of_encFamily`
- `MvFrontEncTape`: `EncFamily.cost_poly`
- `MvFrontTranslators`: `mvToBoolFront_of_translators`
- `NPOracleInPSPACE`: `orun_eq_of_ge_halt` `M_W`
- `PSPACEWithB`: `spaceB_iff_space_and_buf`
- `PrefixClassK`: `getLastD_cons`
- `RoundRegionReset`: `reset_noWrite`
- `SelfRef`: `ask_to_sliceGap`
- `SeqBranchK`: `seqBranchK_run_max` `seqBranchK_two_lane_eq`
- `SeqBranchKClose`: `seqBranchK_run` `if_pos` ×2
- `SimLoopTM`: `test_cont` `test_halt`
- `SingleBounded`: `hsafe_shift`
- `SingleFix`: `interval_cases` `fin_cases`
- `SliceFamilyAssembly`: `exists_d`
- `SliceFamilyFin`: `otmOfTM_OAcceptsInSpace`
- `SliceFamilyFront`: `sliceChainFront_steps`
- `SliceFamilyNorm`: `chainTM_space_ge_encInput` `pow_succ`
- `SliceFamilyOracle`: `chainOTM_run` `chainOTM_space` `chainOTM_orun_prefix`
- `SliceFamilySpace`: `frontChain_space_le_arith`
- `SliceFamilyV2`: `hchain0_v2` `hnil_all` `hhalt_v2` `hCsp_v2` `hspace_v2`
- `SliceFamilyV6B`: `dV6_ge_tab`
- `SliceFamilyZeroM`: `rejB_imp_accepts_of_trace`
- `SliceSemBridge`: `decide_eq_true_eq`
- `SpaceInterp`: `interp_run` ×3 `interp_space` ×3
- `StepBridge`: `diff_E1`
- `TailForms`: `run_pad_law`
- `ThreeSemantic`: `zone_noHalt`
- `UniformStepFinal`: `stepFetch_all_run`
- `UniformStepWire`: `GAP_AUDIT_2`
- `UniversalDelta`: `step6TM_run`
- `UniversalEngineFrameGen`: `engineFrameGen_of_guard` `native_decide`
- `UniversalEngineGuards`: `native_decide`
- `UniversalFinS10`: `step6TM_decode` ×2
- `UniversalFinS3`: `skipRowsTM` `simStep_eq`
- `UniversalIsolate`: `layIso6_anchor_outside_window` `copySpan6n_drop_d_head` `step6TM_run`
- `UniversalRebuild6`: `asymShift_back`
- `UniversalSim`: `U_v`
- `UniversalStep6`: `step6TM_run` ×2
- `UniversalStep6Assemble`: `step6TM_run` ×2
- `UniversalStep6AssembleL169`: `step6TM_run` ×2
- `UniversalStep6Final`: `step6TM_run` ×3
- `UniversalStep6Full`: `step6TM_run` ×2 `copySpan6n_run_on_layout` `step_at_W2_drops_anchor`
- `UniversalStep6SelectDone`: `step6_sel_right` `step6_sel_left` `step6_sel_stay`
- `Whole2Bridge`: `whole2_then_bridge_run_steps`
- `Whole2Run`: `bridgeWhole2_run`

> 备注：`step6TM_run` 单独占 17 处（6 个文件），是"最终目标名"被当已交付引用 —— 实际交付的是 `step6TM_run_left/right/stay/tape_left`。这一类建议进白名单并标 "aspirational"。

## 5. 复现命令

```bash
cd projects/frontier/p-vs-np-lean
bash tools/gate.sh --fast 2>&1 | head -20        # ② 的 7 条
/usr/bin/env python3 tools/check_docs.py | head -5   # ③ 的 189 条
grep -c '^import PvsNP.RoundRegionReset' Audit.lean  # 0
grep -nE '^theorem (reset_run|reset_noHalt|trip2_run|loopK_family_run|loopK_trip2_run|seqTrip_run|reset_demo)\b' PvsNP/RoundRegionReset.lean
```
