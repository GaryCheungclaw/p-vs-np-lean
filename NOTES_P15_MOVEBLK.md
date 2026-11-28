# P15 第二棒交接（起点 82ec805 → 本轮终点）

## 本轮交付

### ① `PvsNP/PrepClose.lean` —— `stepHTM_noHalt` ✅ 全绿

`PvsNP.StepHSafe.stepHTM_noHalt`：把 `stepHTM` 的「`stepHSteps … + 4` 步之内一步没进停机」
从 `stepHTM_run` 的证明里导出成独立定理。做法：把 `stepHTM_run` 证明体（各段跑到接受等式
`hS0…hS4p` + 各段 `_noHalt` 的 `n0/n1/n2/n3/nP` + 三层 `hB/hA/hD`）**逐字搬进新文件**，
只把末尾「第四层 `seq_run_accept_from'` 出 `run` 等式」换成 `seq_noHalt` 的收尾。
两个卡点修法（下次照抄）：
* `seq_noHalt` 吃 `¬halted` 形状，而 `hMA/hMD` 是「state ≠ accept ∧ ≠ reject」对偶形 ⇒
  传 `(fun j hj h => h.elim (hMA j hj).1 (hMA j hj).2)`。
* 顶层 `seq_noHalt` 的 `hrun` 直接给 `hA`，`c/c'/t/s` 全部让合一自动推（不用手写那串 `cfH 4 …`）。

`#print axioms`：无 `sorry`。`import PvsNP.PrepClose` 已挂进 `PvsNP.lean`（第 279 行起）。

### ② `PvsNP/MoveBlkH.lean` —— `moveBlk` 引擎件全绿，**串接未完成**

机器设计（四相 + 计数器）与全部走带件绿：

| 件 | 内容 |
|---|---|
| `mvδ` / `moveBlk` / `moveBlkSteps p q m g = p + 2q + 2m + 3g + 7` | 机器 |
| `d1_hw d1_other … d4_hw d4_other` | 右行四相转移表 |
| `dst_hw dst_ho dst_hs dst_hx dst_hz dst_hz5` | 擦除/写相转移表（`s ≥ 5`，状态里存计数） |
| `step_go step_S step_R step_L step_R_hw step_R_hz step_L_hs moveBlk_run_one` | 单步形态（含 `replicate` 相位版） |
| `walkHW markHW eraseHS eraseMix writeHW` | 五个走带件（归纳，全绿） |
| `moveBlk_demo_2113` | `decide` 真跑 22 步：`[hw,hx,hw,ho,hw,ho,hw,hw,hw,ho]` → `⟨0,[hw×5],hz,[hz×4,ho]⟩` ✅ |

**语义已验证**（`decide` 实例精确命中）：入口 `hw^p hx hw^q ho hw^m ho hw^g ho T` →
出口 `hw^(p+g)`、右带 `hz^(q+m+2) ho T`、读头压空白。

**未完成的一段**：`moveBlk_run` 的 14 段 `TM.run_add` 串接。**卡点不是数学，是书写形状**：
`a ++ ho :: b ++ c` 的解析（`::` 优先于 `++`，故 `(a ++ ho) :: …`）与 `walkHW` 输出的
`a ++ (ho :: (b ++ c))` 在顶层结合处不同，`rw` 的语法匹配不认（值相同、项不同）。
修法两选一（都便宜）：
1. 把入口与全部分段带子写成**规范右结合括号形** `a ++ (b ++ (c ++ (ho :: T)))`（`::` 只在最内层），
   定理入口同步改；或
2. 先 `#check` 让 Lean 打印 `s1 … s14` 的类型，照抄成 `have sN : …` 的标注。

**重要发现（省下一整块活）**：`moveBlk` 的全部算术可以不用「搬符号」——
`p+g` 与 `q+m` 的账在**格子数**上自动守恒（擦掉的 `q+m+2` 格远大于要补的 `g` 格），
所以「擦中间 + 在原位重写 `g` 格」就够，**不需要 O(n·k) 移位**，也不需要 swap。
新 NOTES 的下一步建议直接抄本文件的 `eraseMix`/`writeHW`。

## ③ `cntRefill2` —— 未动

两条硬结论（写下来省下一棒的时间）：

1. **不要真去「搬块」**：一元块无标签，「把 `g` 块搬到乘积块右边」= 在乘积块后补 `g` 格 `hw`
   并把挡路区域擦成 `hz`（`moveBlk` 就是这个），块间换序是 O(n·k) 移位，账上不划算。
2. **`cntRefill2` 可能根本不需要 `mulTape + addTM`**：`cntRefillH`（P14 已绿）就是
   「状态里给 N，冲压 `hw^N`」的整台机器，且 `cntRefill_nH` / `cntRefill_count_matches`
   已经证明「用冲压块替换 `cntRev q m g`」合法。所以缺的不是算术机，而是
   **谁把 `q*m+g` 算进状态**——若回路的计数器本来就在状态里（`skipMul` 就是数出来的），
   则可以 `mulTape` 之后直接把 `q*m+g+1` 设进状态跑 `cntRefillH`，跳过 `addTM` 与 `moveBlk` 的串接。
   下一棒开工前先 `grep cntRefill_count_matches` 把这条坐实（半小时的活，能省一天）。

## 状态

* `lake build PvsNP.PrepClose` ✅ · `lake build PvsNP.MoveBlkH` ✅（零 sorry；`Collapse.lean` 的旧 `sorry` 与本轮无关）
* 已 commit（见 git log）；`PvsNP.lean` 已挂两个新模块
* 未做：`moveBlk_run` 串接、`moveBlk_space` 的 `totalLen` 细界（现为通用 `+T` 界）、`cntRefill2`
