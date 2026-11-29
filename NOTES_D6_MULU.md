# D6 · `mulU`：`ΓH` 上的一元双块乘法机

文件：`PvsNP/MulU.lean`（唯一新增的 .lean，未改任何既有文件）。

## 1. 形状（钉死）

* 入口：`cfH 0 L (hw^a ++ [hx] ++ hw^b ++ [hz])`
* 出口（设计）：`cfH 9 (hz^{a+b+1} ++ L) (hw^{a*b} ++ [hz])`

出口左带多出 `a+b+1` 个空白：单带机不能删格，被吃掉的材料（模板 `a` 格、`hx`、计数器 `b` 格）
只能原地改写成空白，输出块整体落在它们右边，读头停在输出块首格。对下游解码器语义等价
（块仍是一整段 `hw^m` 紧挨一个空白）。

## 2. 机器（21 个状态，`accept = 9`，`reject = 99`）

| 状态 | 作用 |
|---|---|
| 0 | 块首写哨兵 `hs`；`hx`（即 `a=0`）走清零路；其余接受 |
| 1 | 右行过模板剩余 `hw`，撞 `hx` |
| 2 | 轮首判定：`hw` → 消耗一格开一轮；`ho` → 收尾；`hz`（`b=0`）→ 清零路 |
| 3 | 右行过剩余计数器与拷贝，撞空白写一个 `ho` |
| 4 | 左行（`ho/hw/hm/hx/hy` 全跨过）撞 `hs` 转 5 |
| 5 | 模板扫：`hy` 跳过，`hw` 标 `hy` 转 6，撞 `hx` 说明标满转 7，`hs` 右移进模板 |
| 6 | 右行（`hy/hx/hm/hw/ho`）到空白写 `ho`，回 4 |
| 7 | 归零左行 `hy → hw`，撞 `hs` 转 8 |
| 8 | 归零右行、过 `hx`、过 `hm`，停在未消耗计数器格（转 2）/拷贝（转 2） |
| 10 | 收尾左行：材料全改 `hz`（`ho` 留着），撞 `hs` 改 `hz` 转 11 |
| 11 | 右行过 `hz` 找块首 `ho`，改 `hw` 转 12 |
| 12 | `ho → hw` 右行，撞空白回头转 13 |
| 13 | 左行过 `hw`，撞 `hz` 右移一格停在块首接受 |
| 20/21 | `b = 0` 清零路 |
| 30 | `a = 0` 清零路 |

算法：把 `hw^b` 当计数器逐格消耗；每消耗一格，用「模板标记」手法把 `hw^a` 的一份拷贝
追加到右端（模板 `a-1` 个 `hy` 标记 + 起始那 1 个拷贝 = 每轮 `a` 个拷贝），标记靠
`hs` 哨兵与 `hx` 分隔符做边界检测，`hy` 标满后由状态 7/8 归零并把计数器推进一格。

## 3. 账（全部为**显式分段和**，没有假线性）

```
innerSteps a b k j = 1 + ((j+1) + ((a-1-j-1) + (1 + ((k+1) + ((b-k-1)
                    + ((k*a+1+j) + (1 + (1 + (len(inTail a b k j)+2)))))))))
preSteps  a b k   = 1 + (((b-k-1) + ((k*a)+1)) + (1 + (len(preTail a b k)+2)))
resetSteps a k    = (1+((a-1)+1)) + (((a-2)+2) + (1+((a-1)+(1+((k+1)+1)))))
roundSteps a b k  = preSteps + (innerChain a b k (a-1) + resetSteps)
loopChain a b k   = Σ_{j<b-k} roundSteps a b (k+j)   （递归定义）
```

量级：每轮 `O(a·(ka+b))` 量级（含 `a-1` 个内层步，每步往返穿 `ka+b+a` 长的带），
所以 `b` 轮总计 **`O(a²b²)` 量级**（如实；单带「每次写一格都要往返」的固有代价）。
要压到 `O(ab)` 得换「b 折半 + a 倍増」的二进制路线（`dblH` 已有 `a ↦ 2a`），留后手。

## 4. 已证（全绿，零 sorry / 零 admit）

* `mulU_noHalt` 系列等价物：所有相位引理都以 `hq : q ≠ 9`、`hq' : q ≠ 99` 逐条走 `step_*`，
  所以「跑的过程中不会提前停」是各引理的副产品（未单列成定理）。
* 单步骨架：`step_cfH / step_left / step_right(_cons/_blank) / step_stay / run_one`
* 转移表：`d0_* … d30_*`（含 `d5_hx`、`d7_*`、`d8_*`）
* 走路件：`rwR_map`（右行逐格改写）、`rwL_map`（左行逐格改写）、`walkR_to`、`walkR_blank`、
  `walkL_gen`、`walkR_rep`（右行过 `x^n`）、`walkL_all`（左行过任意 `X` 停在 `b` 且 `stay`）
* `phase0`：`hw^a ++ [hx] ++ hw^b → S a b 0`（`a+2` 步）
* `inner_step` / `inner_aux`：`E j → E (j+1)`，链到 `E (a-1)`
* `pre_walk`：`S k → E 0`
* ~~`reset_step` / `round_step` / `loop_aux`~~ **未进文件**（代码已写在草稿里但没证过，
  已从文件里撤掉，保持零 sorry 编译绿）。挡点很具体：状态 5 见 `hx` 是 **left** 移，
  用 `step_left` 时左带必须写成 `b :: L`，而左带是 `hy^{a-1} ++ (hs :: L)`，
  需要按 `a = 1` / `a ≥ 2` 分家（`a=1` 时 `b = hs`、`L = L`；`a≥2` 时 `b = hy`、
  `L = hy^{a-2} ++ hs :: L`）。这是纯 case split 的机械活，不难但要把
  `resetSteps` 的三段和重排成右嵌套后再接。

## 5. 还差什么（下一棒直接接）

1. **`reset_step`**（见上，最近的活）：`E (a-1) → S (k+1)`，`a=1/a≥2` 分家即可。
2. **收尾相 `finalize`**：`S a b b → cfH 9 (hz^{a+b+1} ++ L) (hw^{a*b} ++ [hz])`。
   设计已定：状态 2 见到 `ho` 走 10；10 左行把 `hm/hx/hw` 改 `hz`（`ho` 留着）并在 `hs` 转 11；
   11 右行过 `hz` 到第一个 `ho` 改 `hw` 转 12；12 把 `ho` 全改 `hw`、撞空白转 13；
   13 左行过 `hw`、撞 `hz` 右移一格接受。段数建议用 `rwL_map`（`f := fun _ => hz`）/
   `walkR_rep` 拼，`finalSteps` 用右嵌套分段和（左结合 `++`/`+` 咬人的地方已在
   `resetSteps` 处踩过：**分段和必须写成右嵌套，walk 段要作为整体的一个 `+` 单元**）。
3. **两条清零路**：`a = 0`（状态 0 见 `hx` → 30 右行全改 `hz`，撞空白接受）与
   `b = 0`（状态 2 见 `hz` → 写 `ho` 标记，20 左行全改 `hz`、`hs→hz` 掉头，21 右行到
   `ho` 改 `hz` 接受）；出口都正好是 `cfH 9 (hz^{a+b+1} ++ L) [hz]`，与统一式兼容
   （`hw^0 ++ [hz] = [hz]`，读头自然落在尾部空白）。
4. **主定理 `mulU_run`**：`mulSteps a b`（按 a=0 / b=0 / 否则 `(a+2) + (loopChain a b 0 (b-0) + finalSteps)` 三分）
   + 拼 `phase0`、`loop_aux a b 0 b`、`finalize`。
5. `decide` 覆盖扩到 `a,b ∈ {0,1,2,3}`（含 `a*b = 0` 边角）——等 1、2 完成即可。

## 6. 经验（写码纪律）

* `++` / `+` 在 Lean 里是**左结合**：`a ++ b ++ c` = `(a++b)++c`。所有「分段和」定义必须
  显式右嵌套，否则 `TM.run_add` 拆不出来。
* `rw` 的模式匹配是语法级的：`x :: (l ++ l')` 与 `(x :: l) ++ l'` 互换要用显式
  `cons_app` / `cfH_blank_tail` 这类 `rfl` 引理先「摆形状」，`simp only [List.append_assoc,
  List.cons_append]` 负责规范到右嵌套。
* 同一目标里出现多个 `run 1` 时 `rw [run_one]` 会咬错那个：先 `run_add` 再 `run_one`。
* `omega` 对 `a - 1 - (j+1) = a - 1 - j - 1` 这类要 a/j 关系的式子时好时坏；用
  `have hj0 : … := by omega` 单独拿出来最稳。
