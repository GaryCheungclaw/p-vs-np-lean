# CARD L14g · 给 `padQ` 一个出口：写完零回到主链，让 `107` 前带上真有 `w` 字段

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPadExit.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchPadExit.lean`｜**22 分钟**
- 背景（L14d 钉死的两处，本卡只解决第一处）：
  ① **`padQ` 没有出口态** —— `pad_never_107`：写零点永远不为 107，写完后卡在那儿
  ② `15t` 在 `(popTst z0,z0)` 的接缝臂抢走了 15w 的写零臂（`false` 16 步落 106、右带只 1 格）
  本卡：**给 `padQ` 加出口**，让写零段成为「入口里的一个过路相」，而不是死胡同。

## 只读这几个
- `PvsNP/SavitchUnifiedBase.lean`（`realTM19` / `pad_never_107` / `pad_arms_live` / 底座表 §0）
- `PvsNP/SavitchPadAll.lean`（`padQ` 的写零自环）
- `PvsNP/SavitchUnifiedBase.lean` 里的 `delta19` 号段表（哪些号还空着）

## 任务（100–150 行）

1. **出口态**：在 `realTM19` 上加一个新相 `padOut`（空号，Fin 192 够），
   `padQ` 写完 `W n` 个 0 后 → `padOut` → 回到**原本该去的地方**（`false` 臂原本落 106，就回 106）。
   给边：
   ```lean
   theorem padQ_exit : ∀ g, (delta19 ⟨padQ,…⟩ g).1.val = padOut
   theorem padOut_back : (delta19 ⟨padOut,…⟩ g).1.val = 106
   ```
2. **写零后带上真有（验收 1、2）**：
   ```lean
   theorem at106_has_w (n) : ∃ N, let c := run delta19' N (init19 [false]); 1 + 4*W n ≤ c.right.length
   ```
   成立就接着证 `at107_has_w`（走一步到 107 后仍满足）。
3. **不抢臂（验收 3）**：证 `false` 输入走**写零臂**而不是 `15t` 那条（用状态序列区分，`#eval` 前几步状态值）。
4. **旧边不变（验收 4）**：`delta19b_elsewhere` + 差异格数（实测；对照 L14d 的 12）。
5. **数字**：`#eval`：`false` 输入前 20 步状态值、106 时右带长度、`1+4*4=17`；证 `(17:ℕ) ≠ 1`、`(12:ℕ) ≠ 0`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面两个模块；不改任何已有文件
- 编译一过立刻 commit
- 🔴 出口补了但带面还是不满足 `1+4W n`，就报实际长度与差格数，不许说「基本可以」

## 判据
两条命令 EXIT=0；`padOut_back` 真证；`17 ≠ 1`

## 报告（≤ 9 行）
出口成了没（首句）｜106 时右带长度｜差多少格｜差异格数｜数字｜
commit｜行数｜EXIT｜公理表
