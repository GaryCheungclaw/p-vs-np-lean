# G5k：表项三字段读取机 `read3TM`

## 背景（为什么不需要「比较 + 线性搜索」了）

`Clock.lean` 的 `tableTM` 语义是**稠密索引**：`tbl[q * m + g]?`。
所以查表根本不用比较 —— 算 `q*m + g`（`ArithTM.mulTM` 已证）、用 `skipDynTM` 跳到第 `q*m+g` 项即可。
**8c 那套「比较两段一元 + 线性搜索」作废**（`NOTES_T3_search.md` 里的备选路线不再需要）。

## 入口 / 出口

输入（读头在表项首格）：

```
right = hw^a z hw^b z hw^c z ++ rest      -- 一项 = 三个计数块 (q', g', dir)
left  = L
```

输出（同一位置，只把这一项的 `hw` 换成 `o`，别的段一格不动）：

```
right = o^a z o^b z o^c z ++ rest
left  = L
```

为什么换成 `o`：下游的复制机 `StepWrite.copyRun` 只认 `o` 段，复制出来的就是可写的值。

## 机器设计（4 态足够）

```
0 = 读块：hw → 写 o、右移，留 0
1 = 段尾：z → 原样右移、进入下一块；第 3 块尾之后 → 2（停机）
2 = 停机（accept = reject = 2）
```

段内是 `hw` 或 `z`，无歧义（不像 `unary` 的 `hz` 兼作空白）。

## 交付

1. `def read3TM`，转移引理 `d0_hw` / `d0_z` / `d1_z` / `d1_stop`。
2. `blockRun`：单个块 `hw^a z` → `o^a z`，步数 `a + 1`。
3. `read3TM_spec (a b c) (L rest)`：步数 `(a+1)+(b+1)+(c+1)`，终态如上（停机态）。
4. `read3TM_tape`：整条带子只有那一项的三个块的 `hw` 变 `o`，其余逐字不变。
5. 两条 `decide` 实例（小值，例如 `a=1,b=0,c=1`）。
6. `PvsNP.lean` 加 import、`Audit.lean` 加 `#print axioms`。

## 硬规矩

- 零 `sorry` / `admit`；`#print axioms` 只许 `propext` / `Quot.sound` / `Classical.choice`。
- 文件头 `set_option autoImplicit false`；`open PvsNP Lookup`；`hw`/`hx`/`hz` 来自 `PvsNP.HeadTM3` / `WalkLeft`（先看清 namespace）。
- 只跑 `lake build PvsNP.Read3TM`，不许跑全量。
- **「回复不是交付」**：15 分钟内必须有第一个 commit。每 20 分钟 commit 一次。
- 单文件超 350 行就停并报告。

## 报告（≤8 行）

commit / build 最后两行 / 主定理原文 / `#print axioms` / 卡点
