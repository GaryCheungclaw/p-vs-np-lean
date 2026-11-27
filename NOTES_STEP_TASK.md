# 任务卡 · G5 动态单步机（2026-11-27 22:xx，主线自己写）

> 目标：`SliceGapStrictFor codeOracle2`。本卡只做一件事——**跑表一步**。
> 一句话规格：给定配置区（状态段 + 头标 + 带子格）与转移表，执行一步：
> 查表拿 `(q', g', dir)` → 写回符号 → 挪头标 → 改状态段 → 步钟减一。

## 0. 现在已经有的（不要重做）

| 件 | 状态 |
|---|---|
| `ReadDir` / `CopyRun` / `SkipTM` / `WalkLeft` | 主仓绿 |
| `SkipMulTM`（`skipMulTM_run`） | 今晚新进主仓：算 `q*m+g` 并跳到目标表项首格 |
| `Fetch3H`（`fetch3H_run`） | 今晚新进主仓：跳 + 读三块 `hw → o` |
| `encCfgH q vs` / `encCellH` / `encHeadH` | 配置编码：状态段是一段、格子 `o^(v+1) z`、头格末格 `hx`（`CfgH.lean`） |

## 1. 缺口（按依赖顺序，一次只做一个）

### S1 计数器装配机（进行中：`cntBuildTM`；子件 S1a 已完成）

`skipMulTM` 假设带上已经摆好 `(hw^m z)^q hw^g z`，但没人摆。要点：

* `q` 在状态段（`o^(q+1) z` 里），`g` 在头格（`o^(g+1) x` 里），`m` 是表宽，建议做成
  表头的一块 `hw^m z`（机器不能把常数写进转移，只能从带上读）。
* 三个子件，各自一条规格，**别合成一台大机**：
  * ✅ S1a 单块拷贝：`holdCfg` 是 `ho` 专用，**不能复用**；已造 `HoldCfgH`（`holdCfgH_spec`，`2n²+7n+4` 步），
    `hw` 段原样复制到右邻、源段不改（2026-11-27 提交 `bfd7fba`）
  * S1b 外层重复 `q` 次：状态里带 `q`，每轮少一个（`TabTM` 的 `run_gen` 同款归纳）
  * S1c 尾巴接 `hw^g z`（`g` 从头格数出来，`o → hw` 换字形）
* 规格形态：`run (steps q m g) ⟨start, …, hz, …⟩ = cfH … (cntRev q m g ++ hctr :: rest)`
  —— 正好交给 `skipMulTM_run` 的前件。
* 步数：`O(q*m + g)`，先给闭式再证。

### S2 查表（已做：`fetch3H_run`）

出参是三个 `o` 块在左带（倒序）——下游 `copyRun` 只认 `o`，所以这里不用再换字形。

### S3 回程（待建：`carryBackTM`）

从表项位置回到配置区，距离 `idx` 相关，**不能用常数**：

* 方案 A（推荐）：去程一路留 `hx` 痕迹（`skipMulTM` 已经把计数器擦成 `hx`，跳项相一路右移，
  可以在项体上留第二种痕迹 `hj`），回程沿痕迹左行，撞到配置区右墙就停。
  好处：回程步数 = 去程距离，闭式好写；坏处：要新增一个字形并改 `skipMulTM` 的跳项相（**会动已绿的定理，代价先算清**）。
* 方案 B：不搬回去，直接把「写符号 / 挪头标」做在表的右侧工作区，配置只读。实现简单但要先把配置复制到右边，
  等于每一步都要搬一次配置，空间翻倍、步数翻倍。
* 方案 C：把表放左边、配置放右边（几何反过来），单步机只往左走，回程自然变成前进。
  ⇒ **先算方案 C 的空间账**：表是 `|Q|*|Γ|` 项，配置是 `|x|+O(1)` 格，多项式空间够。

### S4 写符号 + 挪头标（待建：`applyTM`）

* 头格是 `o^(g+1) x`，新符号要写成 `o^(g'+1) z`（旧头格去标记），再按 `dir` 把 `hx` 挪到左邻/右邻格的末格。
* 头格本身要能定位：`encHeadH` 就在配置里，且唯一（`CfgH` 已有唯一性引理，先查名字）。

### S5 改状态段（待建：`setStateTM`）

状态段 `o^(q+1) z` → `o^(q'+1) z`。段长可变，所以要么「擦掉重写」，要么「先清空再写」；
注意 `q'` 可能比 `q` 大也可能小，同一台机器两种方向都要走。

### S6 循环 + 步钟（待建：`stepLoopTM`）

* 每轮末尾步钟（一元计数块）减一，减到 0 转停机。
* 三条义务：停机（clocked）、空间（多项式）、语义（每轮 = `TM.step` 一步）。

## 2. 铁律（本轮踩过的每一条都真实付过学费）

* 零 `sorry` / 零 `admit`；公理只许 `propext` / `Classical.choice` / `Quot.sound`。
* 不许弱化陈述（不许「等价」「同构」「忽略若干格」）。
* **一次只跑一个 lean**；编译输出只看前 3 条错误。
* 单条证明不超 40 分钟硬冲；超了就拆件。
* 每绿一块立刻 commit；文档里点名的定理必须真存在（`tools/gate.sh --fast`）。

## 3. 下一步（按性价比）

1. ~~核 `holdCfg` 能不能直接当 S1a~~ → 不能（`ho` 专用），已另造 `HoldCfgH`。
2. ~~S1b 回墙机~~ → **已完成**：`PvsNP/WalkWall.lean`（`toWallTM`，`n+2` 步，
   `toWall_run` / `toWall_halt` 全绿，无 sorry）。剩下的是 S1b 外层重复 `q` 次。
3. 算方案 C 的空间账（表在左、配置在右），决定 S3 回程走哪条。

## 3.1 Lean 坑（本机踩过的，别重复）

* `TM.run_add` 是 `run_add (M) (m) (n) (c)`，M 显式；`rw [TM.run_add]` 只在目标是 `run (m+n)` 形状时匹配。
  字面量 `2` 不是 `1+1` 的加法形状 → 先 `rw [show (2:ℕ) = 1 + 1 from by omega]` 再 `rw [TM.run_add]`；
  但若这个数字处在依赖位置，`rw` 会报 motive 错，此时改用 `calc` + 显式 `TM.run_add toWallTM 1 1 c`。
* `match n with | 0 | k+1` 会把 `n+2` 里的 `n` 也换掉，`show` 反而对不上 → 用 `induction n` 或先 `rw` 数字等式。
* `replicate (k+1) a ++ L = replicate k a ++ (a :: L)` 必须显式证（`rep_cons`），`simp` 关不掉；
  证的时候 `induction k generalizing L`，否则 ih 的 L 被锁死。
* `simp [TM.move]` 简化 `move` 时要 `toWallTM.blank` 也进 simp 集，否则留 `blank` 残渣。
