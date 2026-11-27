# S5 布局定稿（`setStateTM`）

> 2026-11-28。承接 `NOTES_S4_LAYOUT.md`（配置段左墙 `hs` 外侧就是状态段）。
> 本文只定口径；代码在 `PvsNP/SetStateTMWalk.lean` / `PvsNP/SetStateTM.lean`。

## 0. 一句话

状态段 `ho^(q+1) hz` 改成 `ho^(q'+1) hz`。**段长可变，所以走「擦干净再写」**：
从 `hs` 左移进旧段，把 `ho` 逐个改写成 `hz` 直到撞空白 `hz` 停；再右行回 `hs`，
左移一格后连续写 `q'+1` 个 `ho`；最后右行回 `hs` 收。起点、终点都在 `hs`，
S6 摆带子时直接接。

## 1. 物理布局

```
… hz^|BL| | ho^(q+1) hz | hs | 格数组 | hm | …
   ↑左空白                ↑左墙
```

* 状态段紧贴 `hs` 左侧，形状 = `encCellH q = ho^(q+1) hz`（`CfgH.lean` 已定）；
* 左边 `BL` 是带子左端的空白段，**全 `hz`**，长度前提 `q' + 1 ≤ |BL|`
  （写新段时最多需要 `q'+1` 个空位，含读头那一格）。
  这条是 S6 摆带子的义务（多项式空间够），不由 `setStateTM` 的正确性承担。

## 2. 机器七相（状态类型 `St`）

| 相位 | 读头位置 | 动作 |
|---|---|---|
| `.s0` | `hs` | 写回 `hs`、左移 → 进段尾 `hz` |
| `.tail` | 段尾 `hz` | 写 `hz`、左移 → 最右 `ho` |
| `.erase` | `ho` 区 | `ho → hz`、左移；撞 `hz` 停（`stay`）→ `.back` |
| `.back` | 最左空白 `hz` | 右行原样；撞 `hs` 写 `hs`、左移 → 段尾 `hz` |
| `.seek` | 段尾 `hz` | 左移一格（到最右待写位）→ `.wr (q'+1)` |
| `.wr c` | 待写位 | `c ≥ 1`：写 `ho`、左移；`c = 0`：原样、右移 → `.home` |
| `.home` | 新段最左 `ho` | 右行原样；撞 `hs` 写 `hs` 停（`halt`） |

`accept = reject = .halt`，`blank = hz`。

## 3. 步数（闭式）

| 段 | 引理 | 步数 |
|---|---|---|
| `.s0 → .tail` | 单步 | 1 |
| `.tail → .erase` | 单步 | 1 |
| 擦除 `q+1` 个 | `eraseLeft`（`A.length + 2`，`A = ho^q`） | `q + 2` |
| 回墙撞 `hs` | `walkHit`（`A = hz^(q+2)`） | `q + 4` |
| `.seek` | 单步 | 1 |
| 写 `q'+1` 个 | `writeLσ`（`c = q'+1`） | `q' + 1` |
| `.wr 0` 右移 | 单步 | 1 |
| 回墙撞 `hs` | `walkHit`（`A = ho^q' ++ [hz]`） | `q' + 4` |

合计 **`2q + 2q' + 15`**。`O(|q| + |q'|)`，与 `NOTES_COST_LEDGER.md` §3 的
「S5 改状态段 `O(|Q|)`（常数系数）」一致（状态用一元编码，`|Q|` 就是段长）。

## 4. 主定理

```lean
theorem setState_run (q q' : ℕ) (BL : List ΓH)
    (hl : ∀ b ∈ BL, b = hz) (hlen : q' + 1 ≤ BL.length) (cells : List ΓH) :
    (setStateTM q q').run (2*q + 2*q' + 15)
      ⟨St.halt, ...⟩ -- 形状见文件
```

左边 = `BL ++ ho^(q+1) ++ [hz] ++ hs :: cells`，右边 = `hz^(|BL|+q−q') ++ ho^(q'+1) ++ [hz] ++ hs :: cells`
（都按物理串写成 `List.reverse` 形式，因为 Lean 的左带内表示是「最近在前」）。

## 5. 两条新通用引理（与机器无关）

| 引理 | 动作 | 步数 |
|---|---|---|
| `eraseLeft` | 左行、每步**覆写常量 `σ`**、撞 `μ` 停 | `\|A\| + 2` |
| `writeLσ` | 左行、每步覆写 `σ`、`c` 步 | `c` |

`eraseLeft` / `writeLσ` 是 `ApplyTMWalk.lean` 里 `walkHomeL` / `writeL` 的「写常量」版，
结构一样、只在最后一步把 `x` 换成 `σ`。**放新文件，不碰 `ApplyTMWalk.lean`。**

## 6. 不做（留给 S6）

* `stepLoopTM` 循环 + 步钟；
* 与 `applyTM` / `carryToCfg` 的串接（S6 摆带子时一并做）；
* `encCfgH` 上没有左空白时的特例（`BL = []` 写不了 `q'+1 ≥ 2` 个符号，S6 必须给空位）。
