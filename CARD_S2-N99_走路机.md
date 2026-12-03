# CARD S2-N99 · 两台「走路」机：回带首 `rewindM` 与走到标记 `walkToMarkM`

## 0. 交接卡（先看这里，不许通读仓库）

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`

已存在、可直接 import 的文件（**不要改它们**）：
- `PvsNP/TapeLayout.lean`：`SimCfg`、`layout`、`parseState`、`tapeFwd`、`moveRightCons`、`step_local`
- `PvsNP/FixedStateBlock.lean`：`stateBlock`、`layoutFixed`、`layoutFixed_length`、`stateBlock_length`、`carryM`
- `PvsNP/InterpStep.lean`：读相位 `interpBase : TM Ctrl Sym`、`startCfg`
- `PvsNP/InterpComposite.lean`：`interpAll (a' : Sym) : TM (Ctrl ⊕ CarryCtrl) Sym`、`interpAll_run`
- `PvsNP/StateMoveTM.lean`：`moveM (d : Dir)`（左右各 4 步精确，出口头在 `Sym.mark`）、`setStateM (width k')`（恰 `width` 步，出口头在 `Sym.sep`、状态块已改写、左带 = 新状态块反序）
- `PvsNP/Seq.lean`：`TM.seq`、`seq_step_inl`、`seq_step_inr`、`seq_step_accept`、`seq_space_run_inl/inr`

当前 HEAD：`966a840`。全库 `lake build` 是绿的（`lakefile` 已 globs 全库），但**你不许跑全库构建**。

## 1. 只做两件事

### ① `rewindM : TM Qrw Sym`
功能：从带上任意位置**走回最左端**，停在第 0 格（`left = []`）。
- 必须给出**精确**运行等式（步数不许写成 `≤`、也不许写 `O(...)`）：形如
  `theorem rewindM_run (pre : List Sym) (a : Sym) (r : List Sym) : (rewindM).run k ⟨q, pre, a, r⟩ = ⟨q', [], a', r'⟩`
  其中 `k`、`a'`、`r'` 由你自己算出来，并说明它和 `pre` 的关系。
- `noHalt`：中途任何一步都进不了 `accept`/`reject`。
- `space`：跑完 `cellsUsed` 不涨（或给出精确的等式）。
- 出口要能直接喂给 `setStateM`：`setStateM_run` 的入口形状是 `⟨⟨0,…⟩, [], w, r⟩`，即头在最左格、左带空。

### ② `walkToMarkM : TM Qwk Sym`
功能：从当前格**向右走**，直到第一次遇到 `Sym.mark` 就停在那格上。
- 精确运行等式：`(walkToMarkM).run k ⟨q, pre, a, suf⟩ = ⟨q', pre ++ …, Sym.mark, rest⟩`，`k` 与 `pre`/`a` 的关系写清楚。
- 同样要 `noHalt` 与 `space`。
- 出口要能直接喂给 `moveM`：`moveM_right_run` 的入口形状是 `⟨Qmv.idle, pre.reverse, Sym.mark, c :: suf⟩`，
  即头**在 `mark` 上**、左带是「已走过部分的反序」。

## 2. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/WalkTM.lean`；**不改任何已存在文件**；不改 `TM` 结构
- 200 到 400 行；`git add` 只加新文件，单独一次 commit
- 验证：`lake env lean PvsNP/WalkTM.lean` 零报错（**不要** `lake build`、不要 `tools/gate.sh`、不要全库）
- import 上游前按需编 olean，只准 `-o`，一次一行
- 看到 `materializing` / `fetching` / `checkout` 立刻停手回报
- macOS 没有 `timeout` 命令

## 3. 形状别信我（今天被打掉五次的教训）

**不要**照抄我暗示的状态数或步数形状。开工前先在 `/tmp` 用 `example` 试三件事：
1. 这条命题是**真的**吗（能不能构造反例）
2. 前提是不是**空**的（有没有可达的见证）
3. 是不是只证到**上界**（下界/等号是不是其实也有）

汇报时逐条说明：为什么不是空前提、为什么不是恒真、为什么是精确值而不是界。

## 4. 卡住了怎么办

**交半成品 + 把卡点量化，算合格交付。** 具体写：
- 已经证到哪一条（定理名 + 行号）
- 剩下的缺口是什么（缺哪个引理、为什么难、差多少步/多少个前提）
- 你试过哪些做法、哪一条为什么失败

## 5. 汇报格式

1. commit hash + 文件行数
2. 两个主定理的完整签名（逐字贴）
3. `lake env lean` 的退出码
4. 上面第 3 节那三条自检的结论
5. 卡点（如果有）
