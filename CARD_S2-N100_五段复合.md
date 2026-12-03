# CARD S2-N100 · 五段串成一条链：出口 = `layoutFixed width (simStep cfg)`

## 0. 交接卡（先看这里，不许通读仓库）

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
当前 HEAD：`ac963f9`

**新增**（N99，可直接 import，别改）`PvsNP/WalkTM.lean`：
- `rewindM (n : ℕ) : TM (Qrw n) Sym`，`Qrw n = Fin (n+1)`
  `rewindM_run (n) (P : List Sym) (c a : Sym) (r : List Sym) (hlen : P.length + 1 = n) :
     (rewindM n).run n ⟨⟨0,_⟩, P ++ [c], a, r⟩ = ⟨⟨n,_⟩, [], c, P.reverse ++ a :: r⟩`
  ★ 注意：带子**逐字不变**，只是头移到第 0 格；`⟨n,_⟩ = accept` 是定义成立的
- `walkToMarkM : TM Qwk Sym`
  `walkToMarkM_run (pre a mid rest) (ha : a ≠ Sym.mark) (hmid : ∀ x ∈ mid, x ≠ Sym.mark) :
     (walkToMarkM).run (mid.length + 2) ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩
       = ⟨Qwk.done, mid.reverse ++ a :: pre, Sym.mark, rest⟩`
- 各配 `_noHalt` / `_space` / `_run_ge`；还有 `walkToMarkM_exit_moveM_entry`

**既有**（别改）：
- `PvsNP/InterpComposite.lean`：`interpAll (a' : Sym) : TM (Ctrl ⊕ CarryCtrl) Sym`，`interpAll_run`（精确 `2|left|+8` 步、空间不涨、中途不停机）
- `PvsNP/StateMoveTM.lean`：`setStateM (width k')`（恰 `width` 步；入口 `⟨⟨0,_⟩, [], w, r⟩`，且 `w :: r = stateBlock width cfg.state ++ [Sym.sep] ++ tapeFwd cfg`）、`moveM d`（4 步；入口左带 = 已走过部分反序、头在 `Sym.mark`）
- `PvsNP/FixedStateBlock.lean`：`layoutFixed width cfg = stateBlock width cfg.state ++ Sym.sep :: tapeFwd cfg`
- `PvsNP/Seq.lean`：`TM.seq`、`seq_step_inl`、`seq_step_inr`、`seq_step_accept`、`seq_space_run_inl/inr`

## 1. 目标

新建 `PvsNP/InterpStepTM.lean`，造**一台**机器（`TM.seq` 串起来的链，状态集是嵌套的 `Sum`）：

```
interpAll a'  ▸  rewindM n  ▸  setStateM width k'  ▸  walkToMarkM  ▸  moveM d
```

并证明下列三条（全部精确，不许 `≤`/`O(...)`）：

1. **运行等式**：从 `layoutFixed width cfg` 出发，跑 `T` 步后带子**逐字等于**
   `layoutFixed width ⟨k', cfg.left', cfg.head', cfg.right'⟩`
   （`cfg.left'/head'/right'` 由 `d` 决定：`Dir.right` 用 `moveRightCons`，`Dir.left` 用左侧对应版本）
2. **步数 `T` 的确切表达式**：写成一个只依赖 `|cfg.left|`、`width`、以及行进距离的闭式
3. **`noHalt` 与空间不涨**

再补一条**桥**：把 `⟨k', left', head', right'⟩` 与 `c.simStep cfg` 对上。
允许把「数据层等式」当**显式前提**（例如 `a' = lookupRule …`、`k' = …`、`d = …`），
但必须逐条写出前提的**确切形式**，并说明这个前提在 `simStep` 的定义下是不是自动成立的。
如果发现 `simStep` 的三元组分解有坑（例如 `stay` 的情形），**照实说**，不要硬凑。

## 2. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 只新建 `PvsNP/InterpStepTM.lean`；不改已存在文件（**包括 `TM` 结构**）
- 300 到 450 行；`git add` 只加新文件，单独一次 commit
- 验证只跑 `lake env lean PvsNP/InterpStepTM.lean`；**不许** `lake build`、不许全库、不许 `tools/gate.sh`
- import 上游按需编 olean，只准 `-o`，一次一行
- 看到 `materializing` / `fetching` / `checkout` 立刻停手回报
- macOS 没有 `timeout`；单次 lean 超过 3 分钟就先拆小引理

## 3. 别信我给的形状（今天已被打掉六次）

第 6 次就是 N99：我在卡里写的「`rewindM` 零参数、对任意 `pre` 停在 `left = []`」是**假的**，
子线用 `halt_tape_indep` 一行机检打掉，改成计数式才成立。

所以：开工前先在 `/tmp` 用 `example` 试
1. 命题真假（有没有反例）
2. 前提是否为空（有没有可达见证）
3. 是不是只证到上界（等号/下界是否也成立）

汇报逐条回答这三问。

## 4. 卡住了怎么办

交半成品 + 量化卡点算合格：已证到哪条（定理名）、缺哪个引理、为什么难、差多少行/多少前提、
试过什么、为什么失败。

## 5. 汇报格式

1. commit hash + 行数
2. 主定理完整签名（逐字）
3. lean 退出码
4. 步数 `T` 的闭式，以及 `|cfg.left| = 3, width = 2` 时的具体数字
5. 与 `simStep` 的桥：前提清单 + 每条是否自动成立
6. 三条自检结论 + 卡点
