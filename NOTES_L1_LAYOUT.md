# NOTES · L1 布局输入机 `LayoutInputTM.lean`

目标：把「裸输入 `x` → 铺好的带子（代码区 `codeTail s` + `1 + g·W` 空白骨架）」做成**一台**真机器，
四条分四次 commit。

## 四次交付

| # | 内容 | 定理 | 状态 |
|---|------|------|------|
| 1 | `parseInput`：输入位串 → 两张系数表（复用 `TabTM.decNats`） | `parseInput_spec` / `decNats_length` / `parseInput_{left,right}_length` | ✅ commit 1 |
| 2 | `layoutCode`：`codeWord s = map inpB (codeTail s)` 写到固定形状代码区 | 进行中 | |
| 3 | `layoutSpace`：`1 + g·W` 空白骨架 | 进行中 | |
| 4 | 主规格 `layoutInput_run` + `notHalted` + 步数多项式 | 进行中 | |

## 关键事实（第 1 件）

* 输入编码：`x = encNats cj ++ encNats cq ++ rest`（`cj`/`cq` 是多项式 `j`/`q` 的系数表；
  段数 = 次数 + 1 必须由调用方给出，与 `CodeBits.parseNs` 同一理由：`unary 0 = [false]` 与
  空段在带子上不可区分）。
* 解析**不新造解析器**：`inputBand x` 把 `true ↦ hw`、`false ↦ hz`（只是符号搬运，
  `decNats` 读的是 `hw` 长条），再 `TabTM.decNats Ej` / `TabTM.decNats Eq` 两段串联。
* 对齐引理 `inputBand_encNats : inputBand (encNats l) = TabTM.blocks l` —— 与
  `TabTM.map_inpB_encNats` 是同一件事的 `hw` 版本。

## 环境坑（记住）

* 本仓库 `PvsNP.HeadTM` **命名空间在编译产物里不存在**（`open PvsNP.HeadTM` 报 unknown namespace），
  实际可用的符号在 `PvsNP.HeadTM3`：`open PvsNP.HeadTM3 (ΓH hz ho hw hs hx hm hy inpB)`。
  `TabTM`/`WReadTM` 也是这么干的。
* `++` 在这里 elaborates 成 `HAppend.hAppend`，`rfl` 常常不认 `[hz] ++ xs = hz :: xs`；
  用 `simp` 收尾（`simp` 认得 `List.singleton_append` 一族）。
* `blocks (v :: vs)` 只能靠 `show ... from rfl` 显式展开（foldr 定义）。

## 公理体检（第 1 件）

```
parseInput_spec            [propext]
decNats_length             [propext, Quot.sound]
parseInput_left_length     [propext, Quot.sound]
parseInput_right_length    [propext, Quot.sound]
```
