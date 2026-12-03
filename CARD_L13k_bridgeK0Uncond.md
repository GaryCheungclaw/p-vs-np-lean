# CARD L13k · 无条件 k=0 桥：把 `henc` 换成真定理后重组

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchBridgeK0Uncond.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchBridgeK0Uncond.lean`｜**18 分钟**
- 背景：`k0_bridge` 带前提 `henc`（L13h），而 L13j 已把 `henc` 证成真定理（`henc_instance` / `henc_bridge_form`，限 `Fin 3` 图）。
  本卡把两者**组装**：给一条不再假设 `henc` 的桥。

## 只读这几个
- `PvsNP/SavitchBridgeK0.lean`（`k0_bridge` 的精确形状、前提 `hc` / `henc`）
- `PvsNP/SavitchTapeRead.lean`（`henc_instance` / `henc_bridge_form` / `adjTape`）

## 任务（80–120 行）

1. **组装（验收 1）**：
   ```lean
   theorem k0_bridge_uncond {G : Fin 3 → List (Fin 3)} (u v : Fin 3) (hc : …) :
       机器落 halt z1 ↔ reach G 0 u v
   ```
   （`henc` 由 `henc_instance` 提供；`hc` 若确实去不掉，保留并写明理由。）
2. **两例（验收 2）**：无条件版下重跑一次真/假两例，确认没被组装过程弄坏。
3. **前提清单（验收 3）**：文末注释列「这条桥现在还剩几个前提」——目标 ≤1（`hc`），逐条写为什么去不掉。
4. **数字**：`#eval`：`Adj` 两值、停止步数 11 / 9；证 `(39:ℕ) ≠ 38`、`(3:ℕ) ≠ 2`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchBridgeK0` + `PvsNP.SavitchTapeRead`
- 不改任何已有文件；不改 `k0_bridge` 本身
- 编译一过立刻 commit

## 判据
两条命令 EXIT=0；`k0_bridge_uncond` 真证；前提数 ≤1 或如实说明

## 报告（≤ 9 行）
无条件版成没成（首句）｜还剩哪些前提｜两例回归结果｜数字｜
commit｜行数｜EXIT｜公理表
