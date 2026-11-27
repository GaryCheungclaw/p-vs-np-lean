# G5j：计数器驱动的跳项机 `skipDynTM`（零件层最后一块，之后就能接跑表循环）

## 现在手上有什么（全都已进主仓、全绿）

| 零件 | 定理 | 内容 |
|---|---|---|
| `WalkLeft.walkRoundGen` | `(j+1)+1+(j+1)+1` 步 | 左带 `hw^j ++ (hx^(k+1) ++ hz :: L0)`、头在最右一格 `hw`：擦掉**一个** `hw`（变 `hx`）、转身右行回到原位、停机态 `2` |
| `WalkLeft.walkLeftGen` | `j+1` 步 | 一轮里「左行擦完」那半段 |
| `WalkLeft.walkRightGen_hz` | `k+2` 步 | 一轮里「右行回到原位」那半段 |
| `SkipTM.skipTM N` | `skipSteps (tbl.take n)` | 静态跳 `n` 项（`N` 写死在状态里） |
| `SkipTM.skipTM_tape` | — | 跳项不改任何格子 |

`walkRoundGen` 的语义正好是「计数器减一 + 回到起跳位置」，**把 `q` 轮拼起来就是 `skipDynTM` 的骨架**。

## 目标机器（建议设计）

状态（4 个足够，**别和 accept/reject 撞号**）：

```
0 = 左走去擦一个 hw        （walkRoundGen 的前半）
1 = 右走回到项首            （walkRoundGen 的后半）
2 = 跳一项：读 o 右移、读到段尾右移 → 回 0（若还有 hw）或 3
3 = 停机（accept = reject = 3）
```

带子：`left = hw^q ++ (hx^k ++ hz :: L0)`，`head = hw`（counter 段最右一格），
`right = segs tbl ++ rest`（每项 `o^v z`）。

一轮 = `walkRoundGen`（擦一个 `hw`、回到项首）+ `skipTM` 的一步（跳到下一项）。

## 要交的东西

1. **机器定义** `skipDynTM`，每个转移一条引理（照 `WalkLeft.walkTM` 的 `st0_hw`/`st1_hx` 那种写法）。
2. **单轮** `roundDyn_run`：从「还剩 `q+1` 个 `hw` + 头在项首」跑一轮，变成「还剩 `q` 个 `hw` + 头在下一项项首」，步数精确给出来。
3. **主循环** `skipDynTM_run (q) (tbl) ...`：`q` 轮归纳，步数 `q * 单轮 + 收尾`，
   终态：`hw` 全部擦成 `hx`、头停在 `tbl` 第 `q` 项（或全跳完时停在 `rest` 首格）。
4. **带子不变**（`skipDynTM_tape`）：除了 `hw → hx` 那一块，表项一个符号都没动。
5. **两条 `decide` 实例**（小规模：`q=1`、`q=2`，表 2-3 项），证明真能跑。
6. `PvsNP.lean` 加 import，`Audit.lean` 加 `#print axioms`。

## 硬规矩

- 零 `sorry`、零 `admit`；`#print axioms` 只许 `propext` / `Quot.sound` / `Classical.choice`。
- 文件头 `set_option autoImplicit false`；`open PvsNP Lookup`（`hw`/`hx`/`hz` 在 `WalkLeft`/`HeadTM` 那边，先看清楚它们在哪个 namespace）。
- 只跑 `lake build PvsNP.SkipDynTM`（**不许跑全量**）。
- 每 20 分钟 commit 一次；编译不过不许留在 commit 里。单文件 > 400 行就停并报告。
- **「回复不是交付」**：不许读完文件就返回。开工 15 分钟内必须有第一个 commit（哪怕只有机器定义 + 转移引理）。
- 如果发现设计在真实带子上站不住（比如 `walkRoundGen` 的入口形态和项首对齐不了），**别硬凑**：
  把真实可行的形态证出来，差异写进 `NOTES_G5J_PROGRESS.md`，并在报告第一行说明。

## 报告（≤10 行）

commit / build 最后两行 / 主定理原文 / `#print axioms` / 与设计的差异 / 卡点
