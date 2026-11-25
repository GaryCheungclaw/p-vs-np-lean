# T7 设计：证书枚举循环（2026-11-25 19:5x）

## 目标

一台机器 `enumLoopTM`：给定带上「表 + `m`」，把 `{0,1}^m` 全部试一遍。
每个候选 `y`：跑内层验证器（T3 的单步机器）至多 `budget(m)` 步；
内层接受就整体接受，否则把工作区清干净、计数器加一、继续。

## 手头能用的零件

| 需求 | 现成东西 |
|---|---|
| 表在带上、按行主序取项 | `PvsNP/TapeTable.lean`（`readHeader`、`readEntry`、`entry_of_idx`） |
| 表的符号编码 / 反解 | `PvsNP/LookupTM.lean`（`ΓL`、`encU`/`decU`、`markL`、`tabU`、`decEnt`） |
| 单步：写格 / 移头 / 换态 | `PvsNP/StepSpec.lean`（`stepTriple`、`step_eq_of_spec`）+ 子对话 A 的 T3 机器 |
| 计数器（在家形状、一轮、迭代、`2^m` 完整性） | `PvsNP/CountFix.lean`、`CountRun.lean`、`CountBits.lean` |
| 顺序复合（M 接受后交带子给 N） | `PvsNP/Seq.lean`（`TM.seq`、`seq_run_accept`、`seq_space_eq`） |
| 预算够不够：`configCount` 步即终局 | `PvsNP/Interp.lean`（`acceptsInSpace_eq_state`） |
| 字母表搬运、空间不涨 | `PvsNP/Interp.lean`（`Retract`、`mapTM`、`padTM`） |

## 机器的骨架（建议顺序）

```
enumLoopTM =
  seq (initWork)                          -- 把 m 读进来、工作区清零、计数器置 0
  (seq (tryOneCandidate)                  -- 内层验证器跑一个候选
       (seq (ifAcceptThenAccept)          -- 内层接受 → 进接受态
            (seq (clearWork)              -- 清工作区
                 (seq (countTM)           -- 计数器 +1（T5 已证：≤2m+6 步）
                      (loopBack))))       -- 计数器没溢出 → 回到 tryOneCandidate
```

`loopBack` 与 `tryOneCandidate` 之间是**唯一**需要「跳回」的地方。
单带机没有跳转，标准做法是把整个循环写成一个 `Nat` 递归的 `TM`：状态里带一个
「第几轮」的有限计数是不行的（2^m 轮），所以要么：

1. **状态编码法**：把「循环体 + 终止检测」写成一个递归函数生成的机器（`loopTM n`），
   再用 `loopTM (2^m)` 实例化；每轮状态数不变，因为轮数记在带上（T5 计数器就是这么做的）；
2. **归约到已有循环**：`Interp.lean` 里已经有「按 `stepData` 循环 `configCount` 步」的模板
   （`acceptsInSpace_eq_state` 的用法），照抄它「状态里只放阶段、轮数放带上」的写法。

推荐 1，理由是它和 T5 的计数器形状一致，`run_incN` 可以直接给出每轮代价上界。

## 必交的引理（形状写死，别改口径）

1. `initWork_run`：初始布局 → 「表在左、工作区空、计数器在家（`st1 (pack (replicate m false))`）」。
2. `tryOne_run`：内层验证器从「候选 `y` 在带上」跑到停机，步数 ≤ `budget`；
   用 `acceptsInSpace_eq_state` 把「内层停机状态」直接等同于 `acceptsInSpace` 的答案。
3. `clearWork_run`：工作区清空，表与计数器不动（空间不涨）。
4. `count_run`：直接引用 `CountRun.run_inc`（≤ `2m+6` 步）。
5. **主定理** `enumLoop_run`：
   ```
   ∃ K ≤ 2^m * (budget + 2m + 6 + c), 
     run K (init x) 接受 ⟺ ∃ y ∈ {0,1}^m, 内层验证器接受 (x, y)
   ```
   左边用 `CountBits.run_enum`（第 k 个候选就是 k 的二进制）把「每个候选都试过」变成
   「`k` 从 0 走到 `2^m`」，右边用 `CountBits.incN_zero_overflow` 说明确实走满 `2^m` 个。

## 坑（踩过的，别再踩）

- `Cfg.left` 的**第一个元素**才是紧贴读写头那格；`left = [none]` 表示「头左边紧挨空白」。
- 搬头一次会「新建」空白格，形状要闭环（T5 为这个返工过一轮）。
- `stepData` 里的 `let e := …` 会留在项里，两边不同形，要 `simp [stepTriple]`。
- 子代理的克隆是快照，看不到主仓库后加的文件；合并前先 `grep` 重名（`pad` 就撞过一次）。
- 每块单独 `lake build <模块>`，别跑全量；每块即 commit。

## ✅ 计数层已完工（20:0x）

`PvsNP/CountAll.lean` 已经把「枚举」这一层全部证完，T7 **不要再碰计数器**：

| 定理 | 用途 |
|---|---|
| `count_all m` | 机器从全 0 出发，≤ `2^m(2m+6)` 步走满全部候选并溢出接受 |
| `count_at m k` | 第 `k` 个候选（`k < 2^m`）能走到，步数 ≤ `k(2m+6)`，值就是 `k` |
| `inc_none_iff` | 溢出 ↔ 数值到顶 |
| `b2n_inj` | 位串由数值唯一确定（不会重/漏） |

于是 T7 只剩两件事：**内层验证器**（跑一个候选）和**把两者接起来的机器**。

## 补充：计数器放哪儿（19:2x 想清楚的）

`countTM` 的「在家」形状要求**最低位左边紧挨一格空白**（见 `CountFix.st1`）。
所以计数器不能直接贴着表段的分隔符，否则左边那格是 `0` 而不是空白。

工作区建议这么排（从左到右）：

```
A 段(机器元数据) | B 段(表) | 0 | (空白) 计数器 m 格 | 0 | x | 自由空间
```

- 计数器 `m` 格就是**候选 `y` 本身**（最低位在左），不用另外再存一份 `y`；
- `2^m` 个候选 = 计数器从全 0 数到溢出（`CountBits.incN_zero_overflow` 已经证了走满 `2^m` 轮必溢出）；
- 左边那格空白由「计数器区左边多留一格」保证，初始化时把它写成 `none`。

这样 T7 每轮只要三件事：读计数器当前值 → 拿它当 `y` 跑内层验证器 → 计数器 +1（`CountRun.run_inc`）。
「读计数器当前值」不需要复制：内层验证器可以直接在计数器那几格上读（它是只读的），
避免搬 \(m\) 格带来的额外代价。
