# NOTES · L1 布局输入机 `LayoutInputTM.lean`（735 行，零 sorry，EXIT=0）

目标：把「裸输入 `x` → 铺好的带子（代码区 `codeTail s` + `1 + g·W` 空白骨架）」做成**一台**真机器。
入口是 `TM.init x`（带子 `map inpB x`，读头第一格，左带空）。

## 四次交付（每件单独 commit）

| # | 内容 | 主定理 | commit |
|---|------|--------|--------|
| 1 | `parseInput`：输入位串 → 两张系数表（复用 `TabTM.decNats`） | `parseInput_spec`、`decNats_length`、`parseInput_{left,right}_length`、`inputBand_encNats` | `7d32217` |
| 2 | `layoutCode`：`codeWord s = map inpB (codeTail s)` 写到固定形状代码区 | `codeWord_eq`、`codeWord_length`、`wr_run`、`layoutCode_run`、`layoutCode_tape` | 第二个 |
| 3 | `layoutSpace`：`1 + g·W` 空白骨架 | `spaceSkeleton`、`layoutSpace_run`、`layoutSpace_band`、`hz_eq_headTM3` | 第三个 |
| 4 | 主规格 | `layoutInput_run`（逐字出口 + 步数）、`layoutInput_notHalted`、`layoutInput_steps_poly` | 第四个 |

## 机器（一台机器、一个转移函数）

```
擦相  er c next   c 格还没擦；擦完进 next（格子全写 hz）
回相  bk c w      c 格还没往回走；走完进写相 wr w
写相  wr rest     还要写的代码词（词在状态里，无需 getD 索引）
空间相 sp k       还要往右走 k 格空白（sp 0 = 接受态）
坟    done        拒绝态（不可达）
```

* `liTM st sw`：`start = st`，`accept = sp 0`，`reject = done`，`blank = hz`，`δ = liδ sw`
  （**δ 只依赖 `sw`**——换入口态不改每一步，`li_run_start_irrel` 已证）。
* 按**长度**驱动：`er/bk/sp` 的计数都在状态里。`ΓH` 上 `hz` 既是「0」又是空白，
  不能靠撞符号判断输入结束（与 `tabTM N` 只把 N 放进 `start` 同一规约）。
* 擦相用 `cf` 形（`t` = 读头及右侧）：输入带上的 `ho`（`inpB true`）必须被**冲掉**，
  `t.drop c` 正好表达；写相/空相用 `⟨⟩` 形（右侧全空白，`replicate` 记长度）。

## 主规格（验收判据）

```
theorem layoutInput_run (s) (sw) (x) :
  (layoutInput |x| sw s).run (2*|x| + 2 + |codeWord s| + sw) (init x)
    = ⟨sp 0, replicate sw hz ++ (codeWord s).reverse, hz,
        replicate (|x| - (|codeWord s| + sw)) hz⟩
```

* **逐字**：左带、读头、右带三条各自写出（不是同构）。
  左→右读 = `codeWord s ++ replicate sw hz ++ 读头 ++ 余下`：
  代码区在前，其后正好 `sw` 格空白骨架；`sw = 1 + g·W` 即 `spaceSkeleton g W`。
* 步数闭式：`2|x| + 2 + |codeWord s| + sw`（擦 `|x|`+交接 1+回 `|x|`+交接 1+写 `|codeWord s|`+空间 `sw`）。
  两个常数 2 是两次「相位交接」步（`er 0 → next`、`bk 0 → wr`）。
* `layoutInput_steps_poly`：`sw = 1+g·W`、`g ≤ |x|` 时
  `≤ (3 + W) * |x| + (3 + |codeWord s|)` —— 系数只依赖机器常数 `W = s.m` 与 `|codeWord s|`。
* `layoutInput_notHalted`：`t < 总步数` 时不停机（喂 `TM.seq`）。做法是度量
  `rho`（非停机步恰好减 1，`sp 0`/`done` 度量 0）+ `run_rho`，再用 `rho_start` 把初值
  对齐主定理步数。

## 关键事实

* **代码区第二段就是 `W = s.m`**（`codeWord_eq` 逐段写出：`ho^k hz ho^W hz ho^d hz …`），
  与 `WReadTM` 运行期重读的第二段位置（`CodeOracleRoute.lean:48-49`）一致。
  ⚠️ 本机把 `W` 当**机器常数**写进去（`codeTail s` 本来就是常数词）；运行期重读仍是
  `wReadTM` 的活，本文件不替代它。
* `inputBand (encNats l) = TabTM.blocks l`：`parseInput` 不新造解析器，
  只把 `true ↦ hw / false ↦ hz` 后喂 `TabTM.decNats`（两段串联）。
* 空白骨架在带子上与空白**不可区分**（`hz` 的本性），所以形状靠 (a) 左右带切分的逐字等式、
  (b) 走过它的精确步数，两条一起钉死。`hz_eq_headTM3 : hz = HeadTM3.hz := rfl`
  说明与 `RoundLoop` 入口带用的是同一个空白符号。

## 环境坑（记住）

* 本仓库 `PvsNP.HeadTM` **命名空间在编译产物里不存在**（`open PvsNP.HeadTM` 报 unknown namespace）；
  实际符号在 `PvsNP.HeadTM3`：`open PvsNP.HeadTM3 (ΓH hz ho hw hs hx hm hy inpB)`。
* `++` 会 elaborates 成 `HAppend.hAppend`，`rfl` 常不认 `[hz] ++ xs = hz :: xs`：用 `simp` 收尾。
* `simp only [TM.move]` 之后常剩 `(liTM st sw).blank = hz`：`<;> rfl` 收（simp 不会自动 rfl 收）。
* `cases h : 表达式 with` 会把目标里的该表达式**换掉**，之后别再 `rw [h]`。
* `rw [tm.run_add]` 要求步数**语法上**是 `m + n`：先把闭式 `show` 成嵌套和再 `rw`。
* `List.drop_drop` 的方向是 `l.drop (n+m) = (l.drop m).drop n`；`drop_one_drop` 是本次的小工具。

## 公理体检

```
parseInput_spec          [propext]
layoutCode_run           [propext, Quot.sound]
layoutSpace_run          [propext, Quot.sound]
layoutInput_run          [propext, Quot.sound]
layoutInput_notHalted    [propext, Classical.choice, Quot.sound]
rho_decr                 [propext, Classical.choice, Quot.sound]
```

gate：`lake env lean PvsNP/LayoutInputTM.lean` → EXIT=0、`grep -c error` = 0、零 sorry/admit。
