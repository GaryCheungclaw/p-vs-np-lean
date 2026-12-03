# CARD L5c · 穷举外壳 ①：二进制进位机

## 0. 交接卡

- 工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
- HEAD：`d22efae`
- `export PATH="$HOME/.elan/bin:$PATH"`；单文件 `lake env lean`
- 🔴 不许跑全库 `lake build`；🔴 不许通读仓库；🔴 不改已存在文件
- 新文件：`PvsNP/EnumTM.lean`

## 1. 目标（为什么做这个）

切片语言 = `∃ y, |y| = q(|x|) ∧ 机器接受 y`。判它靠**穷举 y**：
写 y → 跑 → 不接受就擦掉 → 进位 → 下一个。空间只需 `q(n)` 位，所以 PSPACE。
本卡只做**进位机**这一件：在带的固定 N 格工作区上，把二进制数 +1，溢出时报告。

## 2. 任务（250–400 行）

### 2.1 机器
`incTM : TM (Fin k) Γ`（k 自己定，尽量小，写明）：
工作区是 `N` 个 `Bool` 格（`0/1`），右端是最低位。
行为：从最低位开始加一，遇 `1` 变 `0` 继续左移，遇 `0` 变 `1` 停下；
走完全部 `1` 时（溢出）进 `reject`，否则回 `start`（或单独的 `done` 态）。

### 2.2 规格
- `inc_spec`：`b` 是 N 位二进制数（写成 `Nat` 的 `% 2^N` 或 `List Bool` 对应物），
  则 `inc` 后 = `(b+1) % 2^N`，溢出标志 = `b = 2^N - 1`
- `inc_steps_le`：步数 ≤ `2N + 常数`（精确写常数）
- `inc_cells_le`：访问格 ≤ `N + 常数`（只碰工作区）
- `inc_idempotent_overflow`：溢出后工作区全 `0`

### 2.3 不做
- 🔴 不做「跑机器 j」那部分（要模拟机，另一条线）
- 🔴 不做清洗/写 y（下一段）
- 🔴 不用 axiom 补洞

## 3. 判据
- 单文件 EXIT=0，零 error / 零 warning；零 sorry/admit/新 axiom/native_decide
- 公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 4. 节奏
- 每 10 分钟 commit；只 add 自己的新文件

## 5. 报告（≤ 20 行）
k/符号数、commit、行数、定理名、步数与空间常数、EXIT、公理表。
