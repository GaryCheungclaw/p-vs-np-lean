# DOCK_BLUEPRINT · `P^A ⊆ PSPACE` 解释器蓝图进度

## ① 目标与用途

- `FinalStateDock` 是 `OracleSimSpace.lean:188` 定义的具名命题，也是整条 `P^A ⊆ PSPACE`
  机器链上唯一还没证完的卡点。
- 它说的是：对每个 `(k, m)`、每台 `V : OTM (Fin k) (Fin m)`、每个 `p`、每个 `x`，
  模拟器 `sim` 跑满 `configCount` 步后的接受态，要逐点等于 `V` 在 `p.eval x.length` 步后的接受态。
- 逐字形状：`((sim k m V p).M.run (configCount ...) ((sim k m V p).M.init x)).state = (sim k m V p).M.accept`
  `↔ (V.orun A (p.eval x.length) (V.oinit x)).cfg.state = V.accept`。
- 为什么需要它：`SpaceQuery2`、`SliceQMachine` 把 `P^A ⊆ PSPACE` 归约成
  「把带 oracle 的 poly-time 机器编译成不带 oracle 的 `SpaceDecider`」。这一步就是 `sim`。
- `QueryRecomputeWitness`（`OracleSimSpace.lean:200`）已把义务打包成三件：
  `sim : SimFamily`、显式空间上界 `space_le`、正确性 `correct`。
- `correct` 与旧的 `OraclePSimObligation` 逐字同强（`simObligation_iff_exists_family`，`:234`），
  额外只有一条可满足的数值上界（`exists_d_ge_peakSpace`，`:258`）。
- 空间侧已经封口（`peakSpace_linear`，`:126`）。缺的正是 `sim` 这台解释器的终点对接。
- `correct_of_dock`（`:273`）与 `witness_of_dock`（`:296`）说明：`dock`、按时停机、
  终点空间上界三条凑齐，`correct` 自动成立。
- 再往上 `oracleP_subset_PSPACE_of_spaceComputable`（`:330`）就跟着出来。
- 所以整篇文章的机器层，只剩这一格。

## ② 已证部分

**缓存细化。** `QueryCacheSemantics.lean` 新建缓存状态层 `CacheCfg`（`:35`，底层 `OCfg`
加一张 `QCache`）、`cstep`（`:49`）、`crun`（`:59`）。`crun_oc_empty`（`:172`）机检：
带缓存运行把缓存抹掉之后，逐时刻等于原来的 `orun`。这一条是后面所有 dock 的骨架，
`ostep` 一个字没改。

**语言不变。** `cache_same_lang`（`QueryCacheSemantics.lean:178`）：对任意 oracle `O`、
任意步数、任意输入，带缓存与不带缓存的接受性相同。

**同查询同答案。** `cache_recompute_eq`（`:196`）证同一次运行里两次同 payload 查询交出
相同答案；`cache_hit_after_query`（`:240`）给出第二次是缓存命中，读出的正是第一次存下的值。
反向的 `diff_payload_answer_ne`（`:375`）机检：payload 不同时，`O p = O q` 推不出来，
必须额外假设。

**单查询 dock。** `DockSingleQuery.lean` 定义机器类 `QueriesAtMostOne`（`:32`，窗口内 `ask`
至多一个）、`UniformAnswer`（`:39`，所有提问共用一位 `b`）、`TimelyHalt`（`:44`，窗口末端已停机）。
核心桥 `overrideAsk_run_eq_orun`（`:82`）把 `ask` 转移换成「按 `b` 跳、磁带不动」，与 `orun`
逐时刻格局相等。主定理 `dock_singleQuery`（`:245`）：三条件合起来给 `DockEq`，`k, m, p, x`
全任意，模拟器是 `singleQuerySim b`。子义务拆成 `dock_of_traj_and_halt`（`:221`）：轨迹对接、
按时停机、数值 `p.eval n ≤ n^d + d` 三条（`ddEval_spec` 自动满足）。非空实例两个：
`k = 2, m = 2`（`twoStateAskTM`，`p = 1`，`dock_instance_k2`，`:287`）与 `k = 4, m = 2`
（`oneAskTM`，`p = 2`，`dock_instance_k4`，`:362`）。边界读数 `twoQuery_not_atMostOne`（`:403`）
与 `oneAsk_answer_matters`（`:414`）说明「应答位是切片数据，不是可省假设」。

**两查询 dock（含 `ConsistentAnswers`）。** `DockTwoQuery.lean` 定义 `QueriesAtMostTwo`
（`:46`，`ask` 时刻落在两点里）与 `ConsistentAnswers`（`:53`，所有提问答案彼此相同，
payload 不同时这正是 `O p = O q`）。三条记账：`atMostTwo_of_atMostOne`（`:61`，单查询是特例）、
`consistent_of_uniform`（`:72`）、`uniform_of_consistent`（`:88`，彼此相同且问过至少一次 ⇒
存在一位 `b`，但该 `b` 依赖 `x`，所以 dock 切片把 `b` 当数据钉住）。主定理 `dock_twoQuery`
（`:104`）与 `dock_singleQuery` 逐字同法，条件为 `QueriesAtMostTwo ∧ UniformAnswer ∧ TimelyHalt`，
结论是 `FinalStateDockOn`。实例 `sameAskTM`（`k = 5`，两次 payload 都是 `[true]`，
`dock_instance_samePayload`，`:194`）与 `divergeAskTM`（`k = 6`，第一次 `[true]`、
第二次 `[false]`，在恒定 oracle 下 `ConsistentAnswers` 成立，`dock_instance_diffPayload_consistent`，
`:223`），输入 `xTF = [true, false]`，轨迹 `p = 5`。反例 `dock_fails_without_consistent`（`:297`）
与 `diverge_not_consistent`（`:271`）机检：payload 不同又不假设 `O p = O q` 时 dock 失效。

**答案表预给的一般 dock。** `DockCachedAll.lean` 定义 `Payload := List Bool`（`:47`）与切片
`AllQueriesTabulated`（`:55`）：窗口内每个 `ask` 时刻，读头符号能解码出当前缓冲
（`dec head = some buf`），且表在该载荷上的答案就是 oracle 真值（`qlookup buf tbl = some (A buf)`）。
可归约形态 `tabulated_of_covers`（`:65`）：表健全（`CacheSound A tbl`）且覆盖所有被问载荷
⇒ 切片成立。跳转桥 `overrideAskTab`（`:85`）把 `ask` 换成「按表跳」，`overrideAskTab_run_eq_orun`
（`:132`）给逐时刻对接。主定理 `dock_tabulated`（`:181`）：`AllQueriesTabulated ∧ TimelyHalt
⇒ FinalStateDockOn`，`k, m, p, x` 任意，查询次数不限，模拟器是完全无 oracle 的 `tabSim dec tbl`。
三查询实例 `scanAskTM`（`k = 4, m = 2`，`p = 7`）：在 `[true, true, true]` 上第 `1, 3, 5` 步提问，
三问载荷都是 `[]`，表 `[([], true)]` 有全部答案，`scanAsk_three_queries`（`:233`）与
`dock_instance_scan3`（`:250`）机检。空表反例 `table_empty_breaks_dock`（`:364`）：表机第 `2`
步到 reject（态 `3`），`orun` 第 `2` 步到 accept（态 `2`），`¬ DockEq`。

**`HaltWithinSteps` 替换 `TimelyHalt`。** `TimelyHaltFamily.lean` 把逐 `(V, A, x, T)` 的切片前提
换成机器加 oracle 加时间多项式的族条件 `HaltWithinSteps`（`:33`：对所有 `x`，轨迹在
`p.eval x.length` 步内某刻已停机）。`timelyHalt_of_haltWithinSteps`（`:38`）证它蕴含 `TimelyHalt`
（停机是 `ostep` 不动点）；`haltTime_le_configCount`（`:48`）给停机时刻 ≤ `configCount`。
主定理 `dock_singleQuery_haltFamily`（`:78`）与 `dock_twoQuery_haltFamily`（`:88`）把旧切片的
`TimelyHalt` 换成 `HaltWithinSteps`，dock 结论逐字不变。非空实例 `k = 2, m = 2`（1 步停机，
`p = 1`）与 `k = 4, m = 2`（2 步停机，`p = 2`）。不可省的读数：`loopTM_not_haltWithinSteps`
（`:179`，永不停机）；紧界读数 `lateTM_not_haltWithinSteps_one`（`:232`，第 2 步才停，
窗口界是紧的）。

**`RankDrops` 充分条件。** `TimelyHaltFamily.lean` 定义 `RankDrops`（`:252`，状态转移秩严格下降，
即无环加单调计数器）。`haltWithinSteps_of_rank`（`:317`）：`RankDrops` 加上初秩被 `p.eval` 卡住
⇒ `HaltWithinSteps`；常多项式特例 `haltWithinSteps_of_rank_const`（`:324`）。`twoStateAskTM`、
`oneAskTM`、`lateTM` 都机检满足（`rankDrops_twoStateAsk`，`:330`；`rankDrops_oneAsk`，`:336`；
`rankDrops_late`，`:344`）。

**空间上界。** `OracleSimSpace.lean:116` 定义 `peakSpace k m T σ = (T+2) + (σ+2) +
(k + σ + σ(m+1) + 2)`，顺序复用，峰值相加不相乘。化简形 `peakSpace_eq`（`:120`）：
`= T + k + σ(m+3) + 6`。主上界 `peakSpace_linear`（`:126`）：`peakSpace k m T σ ≤
(T + σ + 1) * (k + m + 7)`，即 `(T + σ + 1)` 的一次常数倍，常数 `k + m + 7`，多项式。
数值自检 `peakSpace_value_2_2_10`（`:139`）：`k = m = 2`、`T = σ = 10` 时峰值 `68` 格；
`peakSpace_ne_naive`（`:142`）机检 `68 ≠ 100`，顺序复用不是相乘。

## ③ 未证与工程量

**任意 payload。** `DockCachedAll` 的 `dec` 与 `tbl` 是外部参数，定理只对「已经能解码、
表已给全」的切片成立。真正的 `FinalStateDock` 要求 `sim` 自己从事先不知道的 `V` 与 `p` 出发，
动态地在读头符号上还原 `buf`（`OTM.ostep` 在 `ask` 处清空 `buf`，`plain` 又追加），这一步还没机器。

**任意查询次数。** 现有覆盖是 0 次、1 次、2 次、以及「表预先给全」的不限次。任意次数且表要靠
运行中动态累积的情形没构造：需要一台物化缓存表的解释器，把未见过的 payload 记下来、
再次出现时命中，且答案要参与后续控制流。

**任意非恒定 `A` 的动态复算。** `QueryCacheSemantics` 的缓存层只证了「同 payload 同答案」与
投影细化，没证「解释器在正确时刻停机并复算查询」。仓库自评这一整块是 1500 到 3000 行：
外层模拟循环加计数器（数百行）、单步解释与格局编解码（数百行）、缓存表物化与查表、
任意 payload 的读写（数百行）、终点对接与空间账收口（数百行）。理由一：`FinalStateDock`
量化在所有 `k, m, V, p, x` 上，`sim` 必须是 `A` 无关的统一构造，任何按输入内容塞值的写法
都不算。理由二：`DockEq` 要模拟器在 `configCount` 步末的接受态等于 `V` 在恰好 `p.eval` 步的态，
`V` 可能在 `p.eval` 前既不接受也不拒绝，解释器必须在正确时刻停机并复算。理由三：
`not_dock_identity`（`FinalStateDock.lean:443`）机检最省事的恒等模拟在 `p = 0` 上就失败
（`configCount 4 2 1 = 25` 步进接受态，而 `orun 0` 停在 `start`），不能靠嵌入绕过。
另有 `no_dockBit_k1`（`FinalStateDock.lean:693`）与 `neverAsk_k1_empty`（`:651`）说明 `k = 1`
的若干格是空片或必然失败，不是漏做。

## ④ 台账（文件与定理名，数字照抄）

- `PvsNP/OracleSimSpace.lean`：`peakSpace`（:116）、`peakSpace_eq`（:120，`= T + k + σ(m+3) + 6`）、`peakSpace_linear`（:126，`≤ (T+σ+1)(k+m+7)`）、`peakSpace_value_2_2_10`（:139，`68`）、`peakSpace_ne_naive`（:142，`≠ 100`）、`FinalStateDock`（:188）、`QueryRecomputeWitness`（:200）、`correct_of_dock`（:273）、`witness_of_dock`（:296）、`oracleP_subset_PSPACE_of_spaceComputable`（:330）。
- `PvsNP/FinalStateDock.lean`：`DockEq`（:52）、`finalStateDock_of_cover`（:75）、`DockStruct`（:85）、`DockBit`（:93）、`finalStateDock_of_struct_bit`（:99）、`dockZero`（:186）、`dockOne`（:238）、`dock_freeHalt`（:359）、`not_dock_identity`（:443，`configCount 4 2 1 = 25`）、`dock_selfAnswer`（:599）、`no_dockBit_k1`（:693）。
- `PvsNP/QueryCacheSemantics.lean`：`CacheCfg`（:35）、`cstep`（:49）、`crun`（:59）、`crun_oc_empty`（:172）、`cache_same_lang`（:178）、`cache_recompute_eq`（:196）、`cache_hit_after_query`（:240）、`dock_two_queries`（:339）、`dock_two_queries_hit`（:357）、`diff_payload_answer_ne`（:375）。
- `PvsNP/DockSingleQuery.lean`：`QueriesAtMostOne`（:32）、`UniformAnswer`（:39）、`TimelyHalt`（:44）、`overrideAsk_run_eq_orun`（:82）、`cache_length_le_one`（:168）、`dock_of_traj_and_halt`（:221）、`dock_singleQuery`（:245）、`dock_instance_k2`（:287，`p = 1`）、`dock_instance_k4`（:362，`p = 2`）。
- `PvsNP/DockTwoQuery.lean`：`QueriesAtMostTwo`（:46）、`ConsistentAnswers`（:53）、`atMostTwo_of_atMostOne`（:61）、`uniform_of_consistent`（:88）、`dock_twoQuery`（:104）、`sameAskTM`（:135，`k = 5`）、`divergeAskTM`（:154，`k = 6`）、`dock_instance_samePayload`（:194）、`dock_instance_diffPayload_consistent`（:223）、`dock_fails_without_consistent`（:297）。
- `PvsNP/DockCachedAll.lean`：`Payload`（:47）、`AllQueriesTabulated`（:55）、`tabulated_of_covers`（:65）、`overrideAskTab_run_eq_orun`（:132）、`dock_tabulated`（:181）、`scanAskTM`（:202，`k = 4, m = 2`）、`scanAsk_three_queries`（:233，`p = 7`，第 `1,3,5` 步）、`dock_instance_scan3`（:250）、`table_empty_breaks_dock`（:364）。
- `PvsNP/TimelyHaltFamily.lean`：`HaltWithinSteps`（:33）、`timelyHalt_of_haltWithinSteps`（:38）、`haltTime_le_configCount`（:48）、`dock_singleQuery_haltFamily`（:78）、`dock_twoQuery_haltFamily`（:88）、`loopTM_not_haltWithinSteps`（:179）、`lateTM_not_haltWithinSteps_one`（:232）、`RankDrops`（:252）、`haltWithinSteps_of_rank`（:317）、`haltWithinSteps_of_rank_const`（:324）。
