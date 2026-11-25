# HANDOFF：A 路线（pad-tag）拼接——进度与下一步

> 🔴 **2026-11-25 18:2x 状态校准（以此为准）**：本文件正文写于 12:3x，其后又有提交。
> - `padChainTM` 的记步**已补完**（`85e79de` 12:29，显式 `padBudget`），「唯一的洞」这条失效。
> - 全链记步 + 空输入守卫已收口：`satTagOTM_oracleP`（`2dfefab`）、`satTagGuard` → **`tagLangGuard d i ∈ OracleP tableOracle2`**（`eaa03d3` 13:08）。
> - B 路线（自带代码）编码层已完：`CodeCodec` + `codeOracle_codeBits`（`ab756ed` 15:33）。
> - **真实剩余**：① A 路线尾巴 = `tagEncode i x` 发射器 + 长度良构截断机 + tableOracle2/upspaceOracle 口径桥；
>   ② B 路线主活 = T1-T5 表驱动单步模拟器（约 1000 行，两路共用）；③ 全项目最后 `exists_slice_space_decider`。

> 最后更新：2026-11-25 12:3x。全仓 **3213 jobs 绿**，唯一 `sorry` 仍在
> `PvsNP/Collapse.lean:109` 的 `exists_slice_space_decider`（= `NP^PSPACE ⊆ PSPACE`）。

## 已经绿的东西（这条链本身）

| 文件 | 内容 | 关键定理 |
|---|---|---|
| `PvsNP/RunSafe.lean` | 首次询问 / 首次接受：只要终点对，前缀自动干净 | `OTM.exists_first_ask`、`OTM.good_of_endpoint_ask`、`OTM.eq_of_first_ask_halt`、`TM.exists_run_first_accept`、`TM.toOTM_good`、`TM.not_halted_run_le` |
| `PvsNP/PoseTail.lean` | 余量空白变体 | `rw_back_tail`、`rwToStart_run_tail`、`scan_run_tail`、`prep_run_one_blank_tail` |
| `PvsNP/Chain1.lean`（旧） | `emit ▸ stepL ▸ bitsEmit` | `chain_emit_bits` |
| `PvsNP/Chain2.lean` | 前五段 | `chain_to_prep`：位块 → 带子 `1^n #`、缓冲 `pre ++ 1^n 0 bits` |
| `PvsNP/Chain3.lean` | pad 段**形状版** + padQuery 入口 | `PowProof.finish_shape`、`powTM_budget_shape`、`PadProof.pow_seg_shape`、`PadProof.pad_run_shape`、`PadQueryProof.ostep_zero_blank`、`padQuery_run_blank` |
| `PvsNP/Chain4.lean` | 八段 | `chain_to_query`：缓冲 = `pre ++ 1^n 0 bits ++ 1^N 0`（N ≥ n^d） |
| `PvsNP/Chain5.lean` | **总装** | `queryChainOTM d`、`satTagOTM d i`、`satTagOTM_run`、`satTagOTM_ask`、`satTagOTM_answer_yes` |
| `PvsNP/Chain6.lean` | **当判定机用** | `start9_oinit`（原始输入对齐）、`OTM.orun_congr_of_good`（oracle 无关性）、`satTagOTM_ostep_ask`、**`satTagOTM_halts`**：从 `oinit x` 起步 K 步停机，接受 ⟺ `tableOracle2 (q2 x S i) = true` |

`satTagOTM d i` = `emit ▸ stepL ▸ bitsEmit ▸ stepL ▸ rwToStart ▸ prep ▸ pad(d) ▸ padQuery ▸ tagEmit(i)`，
起点 `start9 ys pre d i`（`ys` = 位块，`pre` = 缓冲前缀），终点 = **询问态**（`(satTagOTM d i).ask`），
缓冲 = `pre ++ 1^{|ys|} 0 ++ bits(ys) ++ 1^N 0 ++ 1^i 0`，带子 = 「左空、读头空白、右边一整块非空白」。

## 记步现状（`PvsNP/Counted.lean`，2026-11-25 13:0x）

`TM.RunWithin` / `OTM.OrunWithin`（`∃ k ≤ P, run k c = c'`）+ 单调 + 拼接 已绿。

砖的步数：`emit = n+2`、`stepL = 1`、`bitsEmit = (n+2)+(1+(n+2))`、`rwToStart = (n+2)+1`、
`prep = n+3`（本文件新证）、`padQuery = 1+(1+(块长+(1+1)))`、`tagEmit = i+1` —— 全显式。

**唯一的洞 = `padChainTM d`**：`pad_run_shape` 只有 `∃ kp`。它内部是 `logTMd d ▸ renTM ▸ powTM`，
三段的 `log_seg` / `ren_seg` / `pow_seg` 都建立在 `Reaches`（可达性）上，**不带步数**。
→ 要拿多项式界，得把 `LogCycle` / `RenProof` / `DupCycle3` / `PowCycle` 的 `Reaches` 串
改成「带计数的可达性」（每轮 `pass` 步数 ≤ C·(带长+1)，求和 ≈ C·2^m ≈ n^d）。

## 还缺的一步（接 `OracleP`）

`satTagOTM_halts` 已经是语义版判定机（停机 + 接受 ⟺ oracle 答 true），但 **`K` 是存在量词**。
`OracleP` 要的是 `ODecidesInTime M A L (fun n => p.eval n)` —— **显式多项式步数**。
下一步就是把每块砖的步数显式化并求和（`emit` n+2、`bitsEmit` ~2n、`prep` ~2n、
`pad` 用 `PowerBudget.lean` 的预算、`padQuery` 块长、`tagEmit` i+1），
拿 `n^D` 型多项式当 `p`。另外 `x = []` 边界要单独处理。

## 原计划里的两块（可延后）

### ① 长度良构（length-WF）比较机
`HardSlice` 的 tag 路径要求查询串里的 `1^S` 那一段**正好是** `n^D + D + 1`
（不是「≥」），否则 oracle（`tagOracle`）拿到的 `n` 不对，tag 语义会错位。

要做：一台机器，在 `padQuery` 发出的 `1^N 0` 段上**比较** N 与要求的 `n^D + D + 1`：
- 已知 `N ≥ n^d ≥ 需要的值`（`pad_run_shape` 给的就是「≥」），
- 所以只要「数一数 N 有没有超过」，超了就把多出来的 `true` 删掉/或直接判 reject。
- 干净做法：把 pad 的指数 d 调成需要一个额外常数，然后用一台「截断机」把块截到精确长度
  （截断机 = 右走 `k` 步、遇到非空就改空白，然后停机）——它需要「数到 k」的能力，
  而 k 本身是 `n^D + D + 1`，可用 pad 的块长做参考（幂打印机输出就是 ≥ 它的计数）。
- 或者在 `padQuery` 之前插一段：把块**截断到精确长度**再发。截断的参照物可以由
  另一台 pad 提供（两个块并排，逐格对消）——这就是下一步的主要设计工作。

### ② `tagEncode i x` 的发射
`tagEmit i` 只写 `1^i 0`；`tagEncode` 还要把 `x` 逐位写进去（`level`、`1^{D+1}`、
位对 `00/01/10/11` 的编码）。需要一台「按位编码机」：
- 输入：带上 `x` 的位块 + 已发好的 `1^{|x|} 0` 段；
- 输出：`tagEncode i x` 的位流（`encodeData`/`encVec` 在 `PvsNP/SpaceDataCodec.lean` 有现成定义与引理）；
- 落位：读头逐位右走，按 `bitOf` 发对应位对，最后补 `level` 与分隔符。
- 提示：`PvsNP/TagDecide.lean` 的 `tagWriting_orun` 是同一套「状态计数写缓冲」模板，直接改。

## 另一条路（不需要 ①②，但活更大）

`exists_slice_space_decider` 也可以用经典模拟证：枚举证书 + 模拟 `(enumDecider j).M` +
对每个 tag 查询递归跑 `acceptsInSpace`。地基已经齐了：
`SpaceSim`（`SpaceDecider` 结构 + 空间/序列压缩）、`SpaceQuery2`（查询解码与空间账）、
`Interp`（三层地基：解码预算 + `configCount` 步够 + `Retract` 机器映射）、
`SpaceBasics`（`acceptsInSpace` 的两支模板）。**缺的就是那台“解释器机器”本体**。

## 约束（别踩）

- `set_option synthInstance.maxSize 4096`（7 层 `Sum` 的类型类搜索会爆默认 128）。
- 类型缩写必须文件级 `abbrev`（`set SQ : Type` 会挡 instance 合成）。
- `Sum.inr_ne_inr` 不存在；复合不等式用「`Sum.inr.inj` 剥两层 + `congrArg Fin.val` + `by simp`」。
- 每加一段就 `rw [show 机器.start = ⟨0, by decide⟩ from rfl]`（`start` 是投影，语法和字面量不同）。
- 收尾标准动作：`simp only [OSeq.embR]` 摊平，再 `exact congrArg (OSeq.embR ...) h`。

## 2026-11-25 19:2x 状态（T1–T8）

| 任务 | 状态 | 位置 |
|---|---|---|
| T1 表布局 + 读表层 | ✅ | `PvsNP/TapeTable.lean`（`0100131`），规范 `NOTES_T1_layout.md` |
| T4 与 `stepData` 会合点 | ✅ 前置 | `PvsNP/StepSpec.lean`（`e0b673c`） |
| T2 表编码 | ✅ | `/tmp/pvnp_A` → 已提交 `0d9fee9`（`ΓL`/`encU`/`decU`/`markL`/`decEnt`），待合并 |
| T3 写格移头换态机 | 🔄 | 同一文件的 `T3` 段，A 在写 |
| T5 计数器 | ✅ 一轮 + 迭代 | `PvsNP/CountFix.lean`、`PvsNP/CountRun.lean`（`55db7e8`、`b192090`） |
| T6 复制机 | ✅ | `PvsNP/CodeCopyTM.lean`（命名空间 `PvsNP.Copy`，避免 `pad` 重名） |
| T8 空间账 | ✅ | `PvsNP/SpaceAccount.lean` |

### T5 的已知边界（写给 T7）

- `incN k bs = some s` → `∃ K ≤ k*(2|bs|+6)`，跑 `K` 步从 `st1 bs` 到 `st1 s`（已证）。
- **还没证**：「走满 `2^m` 轮一定溢出」的一般定理。它需要「位串 ↔ 自然数」桥
  （`testBit` 那一套），目前只有 `m=2,3` 的 `decide` 验算。
- 给 T7 的建议：不要等这条；T7 只要「能枚举、每轮有步数上界」就够，`2^m` 的总量
  可以放在 T7 自己的「候选索引 ↔ 位串」编码里算。

### 合并子代理文件时的坑

- 命名空间撞车：`pad`/`dense` 这类常用名先 `grep` 一遍全仓库；撞了就整份包进子命名空间。
- 子代理的克隆是 18:5x 的快照，**看不到之后主仓库新增的文件**，会重复造轮子（T6 就是这样）。

## 2026-11-25 19:4x 状态修正（重要）

1. **T2 机器已合并**（`8b1e726`）：`lookupTM` 的 δ + 21 条单步引理；主定理 `lookup_scan` 未证完（22 个列表形状错误，另开子代理在修）。
2. **T1 收尾**（`e1b6aea`、`d51f9ec`）：`headPrefix`、`codeBits_eq_headPrefix`、`dropHead`、`readTable`/`readTable_codeBits`、`readMeta`。
3. **T5 完整**（`55db7e8`→`f587090`）：一轮 ≤2m+6 步、k 轮 ≤k(2m+6)、`incN_zero_overflow`（2^m 必溢出）、`run_enum`，外加 `CountCheck.lean` 的 `decide` 语义验算。
4. **T3 前置补上**（`4e238bd`）：`PvsNP/CfgCodec.lean` 给出「配置在带上的编码」与往返定理。
5. 🔴 **口径修正**：`StepSpec.lean` 的 `stepTriple`/`stepData_eq_move` 是**同类型层面**的会合点，不是解释器真正要的交换图。真正的目标是
   `decode (run_encoded t (encode c)) = run_abstract t c`。详见 `NOTES_INTERP_CORRECTION.md`。
6. 剩下的墙：① 单步机（在编码上跑：读状态段 → 查表 → 写格/挪头/写状态）② 循环装配 ③ 拆 head（`splitHead` 的归纳证明换 `findIdx`/`take`/`drop` 写法）。

## 2026-11-25 19:5x 追加

- `4e238bd`→`a4a7a7d` **`CfgCodec.lean` 完成**（零 sorry）：
  - 变长：`encCell`/`encHead`/`encCells`/`encCfg` + `decCellC`/`decCellsAux`/`decCfg`，
    往返 `decCfg_encCfg`、`decCellsAux_encCells`、`decCfgOf_encCfgOf`、`countHead_mkCells`
  - **定宽（T3 用这个）**：`encCellW W v = o^(v+1) z w^(W-(v+2))`、`encHeadW`、`encCellsW`、`encCfgW`、
    `decCellsAuxW`、`decCfgW`、`skipW`，往返 `decCfgW_encCfgW`、`decCellsAuxW_encCellsW`
  - 定宽的意义：改一格 = 原地写 `W` 个符号，**不需要移位机**（否则一步 `O(n²)`）
- `3f35da8` **`Scan.lean`**：`scanTM a` + `scanTM_run`（`|pre|+2` 步）
- `NOTES_T3_step.md` 已更新：定宽版已实现，直接引用

### 现在跑着的两个子代理
1. `pvsnp-T2-scan`（`/tmp/pvnp_A`）：修 `lookup_scan` 的 22 个列表形状错误。
2. `pvsnp-T3-phase12`（`/tmp/pvnp_C`）：写阶段 1 找头格、阶段 2 读状态段。

## 2026-11-25 20:0x T5 完工

`PvsNP/CountAll.lean` 新增（零 sorry）：`b2n_inj`、`b2n_true`、`inc_none_iff`、`count_at`、
**`count_all`（`2^m` 轮 ≤ `2^m(2m+6)` 步走满全部候选并溢出接受）**。
T7 的「枚举所有候选」这一层到此**不用再管了**，直接引用 `count_all` / `count_at`。

## 2026-11-25 20:1x T3 阶段 3 完工 + 下一步确切清单

新增 `PvsNP/StepMove.lean`（零 sorry，axioms 只有 propext + Quot.sound）：
`moveRight` / `moveRight_run`（`npad+u+3` 步）/ `moveRight_cells` / `moveRight_encCellsW` /
`moveRight_encCellsW'` / `moveLeft` / `moveLeft_run`。

T3 已到位：阶段 0（`CfgCodec` 定宽编码）、1（`StepPhase.phaseFindHead_run_cfg`）、
2（`StepPhase.readState_run_cfg`）、3（`StepMove` 双向）、查表（`LookupTM.lookup_scan`）。

### 下一步（按顺序，都有明确接口）

1. **`phaseLookup` 接驳**：把「状态号 + 头格值」从配置段递到表段，跑 T2 的 `lookupTM`
   （用 `lookup_scan`），取回三元组；要定义「递送」这段微码，并证它的 run。
2. **`phaseWrite`**：改头格的一元段 `o^(g+1)` → `o^(g'+1)`（先抹成 `z` 再写；因为定宽，
   长度不变，不用挪动后面的格子）。
3. **`TM.seq` 串机**：`Seq.seq_run_accept` 要求每阶段「中途不停」的 side condition。
   已有 `RunSafe.TM.not_halted_run_le`（终点没停 ⇒ 前面没停），但够不着这里，因为
   阶段终点**是**停机点。所以要么给每个阶段补「首次接受时刻」形式的状态不变式
   （例如 `moveRight` 走 `i ≤ npad+u+2` 步时状态只可能是 0/1），要么改用别的串法。
   **这是 T3 收口的真正卡点。**

## 2026-11-25 20:0x T3 阶段 3.5 / 4 第一块

已交付（全零 sorry，全量 3236 jobs 绿）：
* `PhaseSafe.lean`：`phaseFindHead_run_state{,_cfg}` / `readState_run_state{,_cfg}` /
  `moveRight_run_state`（到接受态之前都不停机，`seq` 要的就是这个）
* `StepErase.lean`：`eraseCell_run`（擦头格，`2v+5` 步）+ 两条 `decide` 验算
* `StepCellStart.lean`：`backToCellStart_run`（擦完回本格左端，`|A|+3` 步）
* `StepBack.lean`：`backToSep_run`（回格子区锚点，`|A|+3` 步）

接下来按这个顺序：
1. **写格（唯一真难点）**：双指针一元复制 —— 源在表项里、目的在头格，两边各一个 `x` 标记，
   相向推进；状态表大概 8-10 个。注意 `eraseCell` 已经把目的格清成 `w`，
   所以只要「往右走一步写一个 `o`」，一直到源的 `z` 为止。
2. **查表微码（线性搜索版）**：别用 `lookupTM` 的下标路线（要一元乘法）。
3. **`TM.seq` 串机**：每台机器同进同出锚点（见 `NOTES_T3_step.md` 的衔接一节）。

## 2026-11-25 20:3x 更新：串机跑通了两个例子，写格已开工

**已解决**（原先标为「T3 收口的真正卡点」的那条）：`Seq.lean` 里补了
`TM.seq_run_inl_from` / `TM.seq_run_accept_from`（任意起始格局）/ `TM.seq_run_accept_from'`
（终点格局直接给，**最好用这个**）。串机的三个手法写在 `NOTES_T3_step.md` 里
（primed 引理 / `PhaseSafe` 的 `≠ 2 / ≠ 3` / 收尾前 `dsimp only` + `start = 0`）。
实测两个例子：
* `StepMoveTwice.moveRight_twice` —— 头连挪两格
* `FindAndBack.findAndBack_run` —— `phaseFindHead.seq backToSep`（找头 + 回锚点）

**字母表**：`ΓL` 从 `Fin 5` 扩到 `Fin 6`，新增 `y = 5`（写格要两个指针）。
实测**零破坏**：扩完 3241 jobs 全绿，所有既有证明一行没改。`MarkTwo.lean` 里有
`y` 与其它符号互异、且不出现在既有编码里的引理。

**写格**：设计定稿在 `NOTES_T3_write.md`（`pushx` / `writeOne` / `restore` / `copyRun` 四台，
状态表和目标定理都写了）。关键手法是「把 `x` 推到格子左端，再每写一个 `o` 把 `x` 右推一格」，
这样填充 `w` 永远在 `x` 右边，符合 `encHeadW` 的规范形状。

**还剩**：① `copyRun` 主循环（子代理在做）② 查表微码接驳（把匹配到的表项字段送到 `s` 右边）
③ 把各阶段用 `seq` 串成整台 T3 机器 ④ 填 `Collapse.lean:109`。

## 2026-11-25 21:0x 更新：写格落地一半，查表的表格式已换掉

**新文件**
| 文件 | 内容 | 状态 |
|---|---|---|
| `StepWrite.lean` | `pushx_run`（标记推到格子左端）/ `writeOne_run`（写一个 `o` 并把标记右推一格）/ `restore_run`（`y` 复原成 `o`） | ✅ 已合并 |
| `StepCopy.lean` | `round_zero` / `round_pos`（复制循环的单轮：去源消费一个 `o`、回格子写一个 `o`） | ✅ 已合并 |
| `SplitTable.lean` | `Ent5 = q×g×q'×g'×dir` 五段一元的编码、`decEnt5_entU5`（往返）、`entU5_inj`、`entU5_length` | ✅ 已合并 |

**为什么换表格式**：`Lookup.entU` 的第三段把 `(q', g', dir)` 打包成一个数，写格要的
「`g'` 那段一元」拆不出来（拆包要一元除法）。所以另编一张五段表，`Lookup` 那套原样不动。

**质量门**（新）：`bash tools/gate.sh` = 全量构建 + 公理审计（白名单 `propext`/`Quot.sound`/
`Classical.choice`）+ 文档核对（`tools/check_docs.py`，扫文档点名的定理是否真存在）。
当前：3244 jobs 绿 / 26 条审计定理干净 / 118 个文件无假声称 / 仍 4 条 sorryAx（两处真 sorry 的下游）。

**接着做**：① 复制循环的迭代主定理（`k+1` 轮）② 五段表的线性检索微码
③ 各阶段 `seq` 串成整台 T3 ④ 填 `Collapse.lean:109`。
