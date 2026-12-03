# PLAN_UNIV · 一步模拟机施工图与接口审计（L5q）

审计快照：HEAD `ac80f00`（L5m 完成）。工作树里唯一未提交的 Lean 文件是
`PvsNP/WriteStateTM.lean`（L5o 写于 09:08，只有骨架 + `scan_run`/`go_run`/`rb_run`，
`writeSt_accept/reject/steps_le/cells_eq/wf` **尚未落盘**）。
本文只做接口与布局判断：不写证明、不改任何 `.lean`。

---

## 1. 依赖图（缩进 = 左边依赖右边）

```
TuringMachine
├─ SeqTM
├─ EnumTM                        ← 旁支：穷举进位，不在单步模拟链上
└─ (TM 结构 / Cfg / Fintype Q,Γ 的总来源)
SplitTable
└─ TableLookup
   ├─ TableLayout                ← 只依赖表记号层
   │  └─ MachineLayout (⊕TapeL5g)
   ├─ SimStep
   │  └─ SimStepCorrect
   │     └─ SimStepExact ──┬─ XCfgSize
   │                       └─ TapeL5g ──┬─ LayoutInv
   │                                    ├─ FindHeadTM (⊕SeqTM)
   │                                    │  └─ SeekTM
   │                                    ├─ WriteTM (⊕SeqTM)
   │                                    └─ CmpStateTM / WriteStateTM (⊕SeqTM)
   └─ (lookup 的全部规格定理)
```

最长链 **7 跳**：`TuringMachine → TableLookup → SimStep → SimStepCorrect →
SimStepExact → TapeL5g → FindHeadTM → SeekTM`。
两条叶子链互不相交：`EnumTM` 与模拟链无关；`MachineLayout` 只吃布局层，不吃机器层。

## 2. 能力清单（已机检，一条一行）

| 文件 | 产物 | 前提 | 步数 | 空间/带子 |
|---|---|---|---|---|
| TableLookup | `lookup : List TableEntry → ℕ → ℕ → Option (ℕ×ℕ×ℕ)` | `NoDupKeys` 才有唯一性 `lookup_det` | 纯函数 | 纯函数 |
| SimStep | `SimCfg`/`stepWith`/`simStep`/`simRun` | 无（查表落空 ⇒ `none`） | 1 步只改读头格 `simStep_some_tape` | 左移撞墙只置 `bump` |
| SimStepCorrect | 真 `TM Q Γ` 的 `encTM`/`encCfg`；`simStep_encodes` | **`Safe`**（非停机 ∧ 不撞左墙 ∧ 不在右端右移） | 1 步对 1 步 | — |
| SimStepExact | `XCfg`/`XTM`/`xstep`/`xrun`；`xstep_encodes` | **零墙前提**，仅 `¬ M.halted c` | 1 步 | 越界补 `blankCode` |
| XCfgSize | `XCfg.cells/size` | 无 | 单步 `≤ +1`、`t` 步 `≤ +t`、永不缩 | 表长 `≤ card Q * card Γ` |
| SeqTM | `seqTM` 顺序组合 | `blank` 相等、`WF M₂`、`accept≠reject` | `t₁ + 1 + t₂`（+1 交接） | `≤ max B₁ B₂`（或 `cells c+t₁+t₂+1`） |
| TapeL5g | `encode`/`decode` 往返 + 单射 | 无 | 静态 | `len = |L|+|R|+6` |
| LayoutInv | `WF l := (decode l).isSome`；`wf_encode` | 无 | 静态 | 前缀/后缀加记号即破坏 `WF` |
| FindHeadTM | `findH`（3 态，右扫到 `markH`） | `markH` 在右方、途中无 `markS` | `d+1` 压住、`d+2` 接受 | 带子逐字不变；扫描段 `cells` 严格相等 |
| SeekTM | `seekTM (P : LSym → Bool)`（3 态） | `P` 在目标为真、`P markL=false` | `d+2` 接受 | 同上；可实例化 `findH`（`seek_covers_findH`） |
| WriteTM | `writeTM a`（3 态） | `state = start` | **1 步**写 + 交接 | `cells` 不变；幂等；可接 `seqTM` |
| WriteStateTM | `writeSt target`（定宽覆盖，L5o 在写） | `old.length = target.length` | `≈ 扫描距离 + target.length + 常数` | `cells` 不变；reject 不写 |
| CmpStateTM | `cmpSt target`（4 态：scan/cmp/acc/rej） | 入口到 `markS` 途中无 `markS` | `pre + target + 3` | 带子不变（最多显式化一个 `none`） |
| TableLayout | `encodeTable`/`decodeTable` 往返 + 单射 + 键段保持 | 无 | 静态 | `len = 2|T|`（非空）/ `1`（空） |
| MachineLayout | `encodeUniv`/`decodeUniv` 往返 + 成对单射 | 无 | 静态 | `len = 2|T|+|L|+|R|+8` |
| EnumTM | `incTM` 二进制 `+1`（4 态） | 输入全非空白 | `N+1+carry ≤ 2N+2` | `cells ≤ N+1` |

## 3. 装配缺口（按依赖顺序，全部为**建议新增**）

> 判断前提：目标是真的 `TM`（不是 `xstep` 纯函数层）。现有机器全是“只读扫描/常量写”，
> 没有一台能**把表项里的运行时符号搬到另一处**——这是整条链的真正缺口。

0. **布局层（不是机器，但必须先定）**：`data : ℕ` 的无穷载荷使 `δ` 只能“原格回写”，
   无法把任意 `n` 搬到别格；需加“码表有限”架构（见 §4）。
1. `def seekLTM (P : LSym → Bool) : TM SS (Option LSym)` —— 左扫版 `seekTM`（状态区在带尾，
   下一步必须向左回 `markH`；现有 `findH`/`seekTM` 只会右扫）。
2. `def tagTM : TM TagQ (Option LSym)` / `def untagTM : TM TagQ (Option LSym)` ——
   `data n ↔ hdata n` 就地改写，各 1 步；这是“移头”的唯一可行原语。
3. `def shiftTM (d : Dir) : TM ShQ (Option LSym)` —— `tag + 一步移动 + untag`，2–3 步落一步；
   左/右各一版（或 `d` 参数化）。
4. `def copySymTM (codes : List ℕ) : TM CpQ (Option LSym)` —— 把 `hdata i` 处的**索引**
   抄到 `markS` 右侧状态格；`codes` 给出 `Fin codes.length` 的有限控制（见 §4 代价）。
5. `def matchEntryTM (codes : List ℕ) : TM MtQ (Option LSym)` —— 在表区逐项比对
   `e q a q' a' d` 的 `(q,a)` 与「当前状态 + 当前头符号」，命中则记住该 entry 起点。
6. `def applyEntryTM (codes : List ℕ) : TM ApQ (Option LSym)` —— 写 `a'` 到头格、按 `d` 移动标记、
   写 `q'` 进状态区（4/5/3 串起来）。
7. `def univStepTM (codes : List ℕ) : TM UQ (Option USym)` —— `seekL/mark → 查表 → 应用`
   的整段流水线（用 `seqTM` 拼，注意每段 `WF` 与 `blank` 一致）。
8. `def univTM (M : TM Q Γ) (codes : List ℕ) : TM UQ (Option USym)` —— 迭代外壳 + 终态判定
   （`cmpSt` 已能比对常量状态，可复用为“是否 accept”）。**这是终点，不是下一步。**

每段单步开销都是 `Θ(带长)`（必须走到状态区再回来），所以整机每模拟一步 `Θ(n)`，
总时间 `O(T·n)`；空间 `O(n + 表长)`。这个量级已经够 CFS/PSPACE 叙事，不需要更优。

## 4. 布局风险（本卡的硬结论）

现布局（`TapeL5g.encode` 第 96 行）：

```
markL · left.map data · markH · data head · markR · right.map data · markS · st
```

且 `XCfg.left/right` 都是**近→远**（`SimStepExact` 第 71 行、`encCfgX` 第 93 行）。

**结论：不能。** 现布局下把头挪一格必须搬整段带子，理由两句话就能验：

* 头右移后，旧头符号要变成 `left` 的**最新近端**；但 `left` 按近→远写、`markL` 在远端，
  近端在 `markH` 旁 ⇒ 新元素要插到 `markL` 之后，整段 `left` 右移一格，`Θ(|left|)`。
* 头左移同理：整段 `left` 左移一格，`Θ(|left|)`。

**而且只把左带改成反序（远→近）也不够。** 那样移位退化成 `markH · h · markR · r0`
的四格轮换（右移）/ `l0 · markH · h · markR` 的四格轮换（左移），但轮换本质上是
**把任意载荷挪一格**；`Γ = Option LSym` 的载荷是任意 `ℕ`，有限控制记不住 `n`，
单带机无法把一个任意符号写进邻格。现库正是靠“δ 原格回写同一个 `n`”绕开的
（`FindHeadTM` 的 `δ scan (some s) = (scan, some s, right)`），一旦要跨格搬运就失效。

**可行替代（推荐）：把“头位置”从“两枚分隔记号夹住头符号”改成“就地标记”。**

```
markL · (left 反序：远→近) · hdata head · right(近→远) · markS · st
```

* 移位 = 旧格 `hdata n → data n`、邻格 `data m → hdata m`，两次**同格改写**，`O(1)`；
  左右移都是这一对操作，不需要任何搬带，也不需要 scratch 格。
* 代价（可估算）：
  1. `TapeL5g`：新增构造子 `hdata`；`encode`/`decode`/`parseL` 以 `hdata` 为界，
     `decode_encode`、`encode_injective`、`encode_length` 重证（长度 `+6 → +4`）；
  2. `LayoutInv`：`parseL_spec`/`parseR_spec`/`wf_encode` 跟着改（约 150–250 行重证）；
  3. `MachineLayout`：只依赖往返与长度，公式 `+8 → +6`、`+9 → +7`，两行定理改，其余不动；
  4. 下游 `FindHeadTM/SeekTM/CmpStateTM/WriteTM` 不碰布局，**零改动**。
* 另一路（保留现布局，写一台 `Θ(n)` 搬带机）：不改证明结构，但每步搬 `Θ(n)` 格、
  且要在长不变式下保证不冲掉 `markL/markS`，正确性风险远高于收益——**不推荐**。

补充：即便改了布局，`copySymTM` 仍要求“码表有限”。建议整机以
`codes : List ℕ`（= `encSym` 的像）参数化，控制里只放 `Fin codes.length` 的索引；
否则“把表项 `q'` 抄进状态区”在任何布局下都做不出来。

## 5. 下一步建议（最便宜且解锁最多，3 条）

1. **先拍“要不要物理 TM”这个岔路口。** 若目标只是 `P ⊆ PSPACE` 的空间账，现有
   `xstep/xrun`（零墙前提 + `cells ≤ +t`）已经够用，力气该花在空间账而不是造机器；
   若要走“通用机”叙事，则必须先做 §4 的布局改造——越晚改，返工面越大。
2. **布局改造一次到位**：`hdata` + 左带反序 + `codes` 有限码表三项一起定，改
   `TapeL5g`/`LayoutInv` 两个文件（`MachineLayout` 只改两行数字）。这是所有后续机器的地基。
3. **先造最小闭环，不造整机**：`seekLTM` + `tagTM`/`untagTM`，用 `seqTM` 串成
   「右扫到 `markH` → 标头 → 走一格 → 去标」的 6 步闭环并机检步数/`cells`。
   这三台都是现有 `SeekTM`/`WriteTM` 的同构拷贝，最便宜，且验证了 §4 的移位假设。

## 6. 风险清单（供后续卡引用）

* **`encode` 抢名**：`PvsNP/Pigeonhole.lean:80` 有 `Pigeonhole.encode`，`TqbfRoute.lean:69`
  也有 `encode`。新机器里引用一律全限定（`TapeL5g.encode` / `MachineLayout.encodeUniv`），
  不要 `open` 后再写裸 `encode`。
* **`TapeLayout.lean` 已被占**：S2-N81 的可逆反序布局，L5g 只能叫 `TapeL5g.lean`；
  后续新卡不要再申请 `TapeLayout.lean`。
* **`git commit -a` 事故**：多条线并行时会把别人未提交的文件一起卷进 commit。活例子：
  本次审计时 `PvsNP/WriteStateTM.lean` 仍是 untracked（L5o 在写）。只 `git add` 自己的文件。
* **L5i/L5l 的 `d+2` 差异**：卡上写 `d+1`，实际是 `d+2`（`TM.step` 先应用 `δ` 再移动，
  “压住目标”那一步状态仍是 `scan`）。下游引 `findH_run`/`seek_run` 一律按 `(d+1)+1` 写，
  别再照卡写 `d+1`。
* **`cmpSt`/`writeSt` 的 `target : List LSym` 是编译期常量**：不能直接用于“表项里的运行时
  状态/符号”。这不是 bug，是 §3 缺口的根源；写卡时别把它们当“查表机”用。
* **`WriteStateTM` 尚未收口**：主定理 `writeSt_accept/reject/steps_le/cells_eq/wf` 全缺，
  任何依赖它的卡必须等 L5o 的 commit，不要按文件名假设可用。
* **`data : ℕ` 的隐性代价**：所有“写回原符号”的机器看起来零前提，但一旦要求跨格搬运
  就要求码表有限；后续卡的签名里应显式带 `codes`，否则会写出证不出来的机器。
