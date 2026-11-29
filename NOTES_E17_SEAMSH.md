# E17 · 接缝补法机 `seamSh`（定宽原地改写）+ 接缝真实缺口

新文件：`PvsNP/SeamShift.lean`（**不动** E16 的 `CrossSeam.lean` 和任何别的 `.lean`）。
验证：`lake env lean PvsNP/SeamShift.lean` 全绿；零 sorry / 零 admit；
公理 = `[propext, Quot.sound]`（⊆ 允许集）。

## 1. 机器（`ΓH` 上，状态型 `ℕ`）

```
0 起步/跳过一格（读头那个 hz 落到左带）
1 右行压 hw 区          hw → (1,hw,→)      其它 → (2,hx,→)   ← 在块首写 hx
2 块内写 hw            hz → (2,hw,→)      hw → (3,hw,←)     ← 读到哨兵即收工
3 把最后一格改回 hz                        → (4,hz,←)
4 左行压 hw 回块首      hw → (4,hw,←)      hx → (0,hx,←)     ← 收工，状态 0
accept = reject = 12（永不进入）
```

设计要点（两条，都是被环境逼出来的）：

* **`ΓH` 的 `blank = hz`** ⇒ 块尾不能靠「读到不是 z」判断（块后面就是无限空白）。
  本机靠**块尾右侧的非空哨兵**收工：E 侧 `eExitRight` 里紧跟块的就是 `hw^{W-mb-2}`，
  天然是哨兵。所以本机的输入**必须**是 `… ++ hz^{mb+3} ++ (hw :: r)`。
* **`accept = reject = 12`** 而不是 `0`：这样**状态 `0` 可以是工作状态**，
  E16 的 `seamIn`（状态 `0` = D 侧 accept 态）才能**直接**喂进来、并且正好在第 `N` 步
  回到状态 `0`。若把 accept 设成 `0`，`step` 会在入口冻结（`Halted` 优先），
  `hsh` 永远不可能成立。

## 2. 主要结论

| 定理 | 内容 |
|---|---|
| `run1` | 状态 `1` 起跑、右带 `hw^n ++ hz^{mb+3} ++ (hw :: r)`（读头右边 `n` 格 `hw`）→ `n + 2mb + 8` 步后状态 `0`、读头在块左 `hw`、右带 `hx :: hw^{mb+1} ++ [hz] ++ (hw :: r)`，左带多出 `hw^n` |
| **`seamSh_run`** | 从接缝入口（状态 `0`、读头 `hz`、右带 `hw^n ++ hz^{mb+3} ++ (hw :: r)`）→ **`n + 2mb + 9`** 步同上 |
| `walk1` / `walk2` / `back4` | 三个相位引理（右行压 `hw`、块内写 `hw`、左行回块首），都是 `run_succ'` + 单步，归纳在 `n` 上 |
| `st0, st1w, st1z, st2z, st2w, st3, st4w, st4x` | 8 条单步展开（`stepOf` + `move` 直接算） |
| `rep_cons` / `peel1` | `replicate` 与 `++` 的两条形状小件（`peel1` 是定义相等） |

**步数**（代 `n = W-mb-2`）：`W + mb + 7`。E16 预算的 `2(mb+3)+O(1)` ✓ 落在里面。

`decide` 对账（`simpa using seamSh_run …`，13 / 9 步全展开）：

* `n=2, mb=2`（区 2 格、块 5 格）：`run 13 ⟨0,[],hz,[hw,hw,hz,hz,hz,hz,hz,hw]⟩ = ⟨0,[hw,hz],hw,[hx,hw,hw,hw,hz,hw]⟩`
* `n=1, mb=0`（块 3 格）：`run 9 ⟨0,[],hz,[hw,hz,hz,hz,hw]⟩ = ⟨0,[hz],hw,[hx,hw,hz,hw]⟩`

## 3. 🔴 真实缺口：**精确等于 `roundIn a n L'` 是不可能的**（不是没做完，是做不出来）

E16 的 `bridgeThenEval_run` 要 `hsh : sh.run shSteps c = roundIn a n L'`。把本机的结果
和 `roundIn` 摆在一起：

```
本机出口右带:  hx :: hw^{mb+1} ++ [hz] ++ (hw :: r)      -- r = E 侧尾巴（encCellW…）
roundIn a n L' 右带: hw^{a-1} ++ hx :: hw^n ++ [hz]      -- 恰好在 [hz] 收尾 = 带子到这儿没了
```

差的是 `(hw :: r)` 这一段尾巴。三条硬事实堵死它：

1. **带子内容只被覆写、不被搬动**：`step` = `δ` + `move`，`move` 只换读头位置/写一格，
   `Cfg` 的 `left.rev ++ head :: right` 长度与顺序不变（`ShiftTM.mvLeftSh` 那类 `rfl` 就是证据）。
   ⇒ 尾巴永远在块**右边**，不可能变成 `L'`（`L'` 是**左带**）。
2. **`roundIn` 的右带到 `[hz]` 就截断**：所以尾巴要么被覆写成 `hw`/`hz` 塞进 `hw^n`，
   要么它就不在这台机的可达集里。塞进 `hw^n` 等于把 `encCellW` 那堆 D 侧**要用的数据**抹掉
   （`polyEvalArbitrary_run` 只会从 `L'` 读，右带里的东西它不认）。
3. **`blank = hz`** ⇒ 想「擦掉尾巴让右带变短」也不行：擦出来的还是 `hz`，带子长度不变，
   `hx :: hw^n ++ [hz] ++ hz^{k}` ≠ `hx :: hw^n ++ [hz]`（语法上不等，`Cfg` 没有尾空白规范化）。

**结论（给 D 线 / 主线）**：接缝要闭，只有两条路 —

* **(A) D 侧加 tail-tolerant 入口**：`polyEvalArbitrary_run_tail`，
  入口 `cfH 0 L' (hw^a ++ hx :: hw^n ++ [hz] ++ tail)`，出口与 `runFK_streamEnd` 同形但 `L'` 换成
  `tail` 的嵌入。本机的 `seamSh_run` 直接就是它的前提（`a=1, n=mb+1, tail = hw :: r`）。
* **(B) E 侧出口先把尾巴搬到别处**（`ShiftTM.shiftRTM` 那种搬格机），搬完再接本机。

## 4. 还剩什么

1. **(A) 或 (B) 二选一**（上面 §3）。选 (A) 的话，D 线要交一个 tail-tolerant 的
   `polyEvalArbitrary_run_tail`；选 (B) 的话，要一台在 `ΓL`/`ΓH` 上把块右尾巴搬出 `[hz]` 之外
   的机器（`shiftRTM` 是现成的套路）。
2. 补一条 `emb_eExitRight`：`embList (eExitRight …) = hw^{W-mb-2} ++ hz^{mb+3} ++ (hw :: …)`
   （本轮试过，`embList` 的 `map_append`/`map_replicate` 归一化 + `W-mb-2 ≥ 1` 的 `cases`，
   没过编译就先把 §3 的硬结论写下来了 —— 它只是便利引理，不影响主结论）。
3. 左带：本机不动左带（除 E 侧读头那格 `hz` 落进去），E16 说 D 侧 `L'` 任意 ✓ 不用额外清理。

## 5. 环境备忘

* `CrossSeam.olean` 之前**不存在**（E16 只跑了 `lake env lean`，源文件编译不落 olean，所以
  `import PvsNP.CrossSeam` 直接报 "oleans does not exist"）。本轮用
  `lake env lean PvsNP/CrossSeam.lean -o .lake/build/lib/lean/PvsNP/CrossSeam.olean` 补了一个
  （**没有改任何 `.lean`**，只写了 `.lake/` 里的构建产物）。往后同线的人也要先补。
* `set_option synthInstance.maxSize 4000` + `maxHeartbeats 8000000`（大项 whnf 有点重）。
* 坑：`(A ++ B) ++ C` 和 `A ++ (B ++ C)` **不是** defeq（只有 `x :: l ++ m` 是 defeq），
  `exact`/`rw` 会在这里打转/超时 —— 定理陈述里一律写右嵌套 `replicate n x ++ (y :: rest)`。
