# diff_E4 —— E4 线对方案的两处修正

## 1. E3 的「五段」要 6 段（物理接法）

E3 §3 的五段：`rightBy(W+1)` ▸ `fillW` 写镜像格 ▸ `rightBy(W·|A|+W)` ▸ `rightBy W`
▸ `fillW` 补格 + 小写入器。

**漏了最后一步**：小写入器把 `s :: o^(k'+1) :: z` 写在残留段位置、头落在 `y`（尾段第一格），
而 `oneStepIn` 入口要求头 = `o`（锚点）。所以必须再加一段 `leftBy (backLen)` 走回锚点。
→ 六段，`backLen W nA kn = W*nA + 5*W + kn + 4`，总步 `bridgeSteps = 2*backLen + 5`。

（结论：**E3 的五段方案本身不完整，不是长度算错**；`BridgeFull.lean` 的 stageA..F 已按六段全绿。）

## 2. 与 E2 线的桥不是同一台（口径分歧，勿混用）

| | E2（`StepBridge.lean`，已交 `bridge_run`） | E4（`BridgeFull.lean`，只到分段） |
|---|---|---|
| 机件 | `toX ▸ toZ ▸ navLpass ▸ navLthenR`（靠 `navR/navL` 找标记） | 定宽 `rightBy/fillW/leftBy` 物理改写 |
| 交给下一步的映射 | `q'=m, m'=m, A'=A, a'=a, v'=k`（只翻两格标记位 + 走回） | `q'=m, m'=mn(新值), A'=A++[(a,false)], a'=k, v'=k'`（写新格 + 补格） |
| 垫片 | 不需要（格子总数不变） | 需要 `hJ : |J| + kb = W + kn`（尾段被新格吃掉） |
| 步数 | `6W + 2W|A| + 2k + 9` | `2*backLen + 5` |

**结论**：E2 那条是「不写新格、只翻标记」的省版，且已带闭式步数 + noHalt + decide；
E4 这条是「物理写新格」的重版，只到分段级。**hlink 只能挂在其中一套上**，
本棒选了 E2 那套（因为它已经有 `bridge_run`），并在 `BridgeHlink.lean` 里补上 `bridge_hlink`。

## 3. 协同事故记录

`cad1733 feat(E5): 修 stageE1 两处错（hkn 前提 + htape 定向重写）` 里那 478 行
`PvsNP/BridgeFull.lean` 实际是**本线（E4）**的工作区内容被另一条线 `git add` 走了
（E4 当时的 `git add` 报 "no changes added"，因为文件已被并进那条 commit）。
文件内容正确、可编译，只是 message 前缀写成了 E5。
