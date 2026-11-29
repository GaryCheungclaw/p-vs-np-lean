# E23 · 走去尾巴首格转空白（计数器版）+ 接缝闭环

补 E22 的两条剩余。卡点回顾：`seamSh` 出口右带 = `hx :: hw^{mb+1} ++ [hz] ++ (hw :: r)`，
尾巴首格必是 `hw`；空白契约（`polyEvalFull_run`）要尾巴整段 `replicate k hz`。
所以中间必须插一台「走到块尾 `hz` 右侧第一格、把那格转空白、再走回左端」的机器。

## 1. 为什么是「计数器版」

E22 给两条路：(a) 计数器机（外部给步数）；(b) 给 `seamSh` 出口加回头路标（要改已存在文件）。
本轮取 (a)。关键观察：**单带 TM 没有计数器就不能顺序切换相位**（相位切换要「走够 k 步」，
δ 里做不到），所以把动作拆成**三台互不相干的机**，每台的 δ 只做一件事、状态恒 `0`：

| 机 | δ | 用途 |
|---|---|---|
| `walkR` | `a ↦ a`，右移 | 右扫 |
| `blankHere` | `a ↦ hz`，不动 | 原地转空白 |
| `walkL` | `a ↦ a`，左移 | 左走 |

三台都用 `TM ℕ ΓH`、状态恒 `0`、停机态 `7`（永不触发），所以串起来时配置形状不变，
可以直接接 `cfH 0`/`roundInT` 这种「状态 0」入口。

## 2. 逐字 `run` 律（全绿）

* `walkR_run`：`p.length + 1` 步后读头落在 `p` 之后那格，
  左带 = `p.reverse ++ (a :: L)`（右移把走过的格子压栈）。
* `walkL_run`：从左带 `q ++ (a :: L)`、读头 `h` 起走 `q.length + 1` 步，
  左带逐字复原，右带 = `q.reverse ++ (h :: rest)`（弹栈，顺序自然反回来）。
* `blankHere_run`：1 步，`a → hz`，其余不动。
* `walkToTail_run`（一般形）：`p.length+1` 右扫 ▸ 1 步转空白 ▸ `p.length+1` 左走
  ⇒ `p ++ (b :: rest)` 变成 `p ++ (hz :: rest)`，左带/读头逐字复原。总步数 `2·p.length + 3`。

## 3. 套到 `seamSh` 出口

`seamSh_run` 出口：`⟨0, hw^{ns} ++ (hz :: L), hw, hx :: hw^{mb+1} ++ [hz] ++ (hw :: hz^kk)⟩`。
`p = hx :: hw^{mb+1} ++ [hz]`（长度 `mb+3`），尾巴首格 = `hw`，所以
`walkToTail_blank_run`：`2·mb + 8` 步后出口

> `roundInT 1 (mb+1) (hw^{ns} ++ (hz :: L)) (replicate (kk+1) hz)`

—— 正好是空白尾巴（`kk+1` 格全 `hz`）的迭代入口。两条对齐引理：
`seamEntry_right`（`hz :: (hw :: r)` 形 → `p ++ (b :: r)` 形）、`seamTail_blank_eq`（`[hz] ++ hz^kk` → `hz :: hz^{kk+1}`）。

## 4. `seamThenEval_blank_run`（零前提）✅

`seamSh (ns+2mb+9)` ▸ `walkToTail (2mb+8)` ▸ `polyEvalFull_run`，宣告：

> `∃ j ≤ kk+1, state = 9 ∧ halted ∧ 出口 = pad (hz^j) (evalOut (mb+1) cs 1 (hw^{ns} ++ (hz::L)))`

**零前提**（E21 判死的 `hIter` 彻底不需要）。`seamBlankEntry` 把「接缝 + 走尾」打成一个
配置名，`seamBlankEntry_eq` 是它等于 `roundInT` 入口的直接推论，剩下交给 `polyEvalFull_run`。

`decide` 小例：`walkToTail_decide`（`p=[hw]`，2+1+2 步，尾巴 `[hw,hz] → [hw,hz,hz]`）；
`seamThenEval_blank_decide`（`ns=mb=kk=0, L=[], cs=[]` 整条链真跑到状态 9）。

## 5. 还没做

| 件 | 状态 |
|---|---|
| `walkToTail_blank`（计数器版，`2·mb+8` 步） | ✅ 绿 |
| `seamThenEval_blank_run`（零前提） | ✅ 绿 |
| `hIter_blank_pad` 的 `j = k` **逐字**版 | ❌ 仍缺「跑程不越出右带末格」不变量 |

逐字版为什么难：`run_pad_rep` 只保证「多一串空白」，要 `j = k` 得证
`mulU / roundMove / addU / tmplReemit` 四台机在跑程内**从不走到 `replicate k hz` 的第一个格**
（否则 `pad` 会被吃进去）。这需要给每台机配一个「读头位置 ≤ 某界」的不变量，
逐相归纳（`SeamShift` 里 `back4`/`peel1` 那种风格），不是本轮 25 分钟能收的。

## 6. 判据

`lake env lean PvsNP/WalkTail.lean -> EXIT=0`；
公理：`walkToTail_blank_run ⊆ {propext, Quot.sound}`，
`seamThenEval_blank_run ⊆ {propext, Quot.sound, Classical.choice}`；
零 sorry / 零 admit；未改任何已存在 `.lean`（只补了缺失的 `BlankContract.olean`）。
