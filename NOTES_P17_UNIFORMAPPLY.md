# NOTES_P17_UNIFORMAPPLY —— `UniformApply` 交付与 ③ 的拆段配方

日期：2026-11-28 晚（第二棒，起点 `ded4a7f`）
文件：`PvsNP/UniformApply.lean`（新增，未改 `UniformPatch.lean`）
零 sorry、零 admit；axioms 只有 `propext` / `Classical.choice` / `Quot.sound`。

## 已交付

### ① `cmpLe`：运行期两一元块的 `a ≤ b` 比较机

- 状态：`scanA k` / `checkB k` / `le` / `gt`（`accept = le`、`reject = gt`，两出口分相）。
- **零改写**：只动读头 + 状态计数器 ⇒ 两块原样保留（`cmpLe_space_*` 直接成立）。
- 入口 `cmpIn a b L t = ⟨scanA 0, L, hw, hw^(a-1) ++ [ho] ++ hw^b ++ [ho] ++ t⟩`。
- 出口（逐字，`2a+2` 步）：
  - `a = b`：`⟨le, hw^a ++ [ho] ++ hw^a ++ L, ho, t⟩`
  - `a < b`（`b = a+c`）：`⟨le, hw^a ++ [ho] ++ hw^a ++ L, hw, hw^(c-1) ++ [ho] ++ t⟩`
  - `b < a`：`⟨gt, hw^b ++ [ho] ++ hw^a ++ L, ho, t⟩`，`a+b+2` 步
- 中间引理 `scanAstep`（数 `a`）、`checkBstep`（减 `b`）可单独复用。
- 注意：`cmpLe` 用在别处时，**两块的 `ho` 收尾是硬要求**（`scanA` 靠 `ho` 判边界）。

### ② `wsymFrom`：右行写 `W−1` 位、模式由 `g'` 块驱动

- 关键技术选择：**不用 `c ≤ W−(g'+2)` 的比较**，改成「`k = j` 就写 `ho` 并两边同减，
  否则写 `hz` 只减 `k`」——等价于 `wsym`（前 `W−g'−2` 位 `hz`、后 `g'+1` 位 `ho`），
  但只需要**相等判定**，不需要减法。
- 状态 `scanW k` / `scanG W j` / `wr k j` / `done`；`W`、`g'` 全程只在状态计数器。
- 入口 `wsIn W g' L x C1 y rest = ⟨scanW 0, L, hw, hw^(W-1) ++ [ho] ++ hw^g' ++ [ho] ++ (x :: (C1 ++ (y :: rest)))⟩`
  （`x :: C1` 是被写格体，长 `W−1`）。
- `wsymFrom_run`（`2W+g'+2` 步）出口左带前缀 `ho^(g'+1) ++ hz^(W−1−(g'+1))`；
- `wsymFrom_run_written` 把它换成 `(written (wsym W g') (W−1)).reverse` —— **与 `ApplyTM.wsym` 逐字对齐**。
- 任意目标带（内容不拘）：`wrStep_go`（`δ` 不看被写格内容）。
- `g' = 0` 目前**未覆盖**（`wsymFrom_run` 要求 `1 ≤ g'`）；若下游会出 `g' = 0`
  （即写 `hz^(W−2) ++ [ho]`），需补一个 `wsymFrom_zero`（`scanG W 0` 直接撞 `ho`，
  1 步进 `wr (W−1) 1`，其余照抄）。★这是 ③ 开工前必须确认的第一个点。

## ③ `patchSymFrom` 的拆段配方（未做）

目标出口（逐字对齐 `ApplyTM.applyTM_right/stay/left`，见 `PatchSymTM.patchSym_run_*`）：

```
right : ⟨halt, L1, hs, cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩
stay  : ⟨halt, L1, hs, cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
left  : ⟨halt, L1, hs, cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
```

按 `applyTM` 的四个相位拆，逐段都能接现成引理：

1. **`.scan` 段**（右行撞 `hhd`）：`ApplyTMWalk.walkHit` 现成可用
   （`dScanOther`/`dScanHit` 是编译期 `W g' d` 版本；值驱动版需要一个 `hhd` 常量版
   `δ`，但这一段的 `δ` 与 `W g' d` 无关 ⇒ **可以直接用同一台子机**，只是状态同一化）。
   写 `aph d`（`hhd` for stay、`hz` otherwise）——`d` 若要运行期读，建议用一元块
   `hw^0 / hw^1 / hw^2` 编码三向，再用 `cmpLe`-同款「减到 0」判相；否则就编三个定理
   （`applyTM` 本来就是三份）。
2. **`wr` 段**（覆写格体 `W−1` 位）：**直接调 `wsymFrom_run`**。
   入口需要的 `W`、`g'` 两块要在这一步之前摆到带上（见下面「参数布局」）。
3. **方向步**：`right` = 在下一格首写 `hhd` 再右移；`stay` = 占位已是 `hhd`；
   `left` = 左移 `2W` 格（`seekL (2*W)`）后写 `hhd`。`2W` 是运行期值 ⇒
   `seekL` 需要一个「数到 `2W`」的计数器（可以与 `scanW` 同款，或用 `cmpLe` 减两轮）。
4. **`.home` 段**（左行撞 `hs`）：`walkHit` 同款，`dHomeOther`/`dHomeWall`。

### 参数布局（③ 开工前要定的事）

`wsymFrom` 现在的入口把 `W`、`g'` 两块放在**被写格体之前**、`ho` 分隔。真正接
`applyTM` 出口时，它们必须在**机器跑完后从带上消失**（出口带里没有它们）。
三条路：

- (A) 把参数块摆在被写格体**之后**（即 `cbody` 与 `cellsOf W vsR` 之间再往后），
  写完回头吃掉（写 `hz` 抹平 → 但 `cellCount` 会变，除非正好是 `hz` 区）；
- (B) 参数块放在**左侧 `L1` 之外**（左墙 `hs` 以左），出口要求 `L1` 不变 ⇒ 不行；
- (C) 参数块放在**远端表区/配置段之外**，机器跑完时写回空白（`hz`）——
  `applyTM` 的出口形状里 `hm :: rest` 之后正是「其余带」，只要下游不再数
  `cellCount` 就无所谓；若要 `cellCount` 严格相等，就得让参数块落在**本来就该是
  `hz` 的位置**（例如格体内部多余的位置）。

★这是 ③ 的关键结构问题，建议主线先确认「谁能吃下参数块的残留」（codeOracle2 的
下游是 `stepHTM`，它对带上多余 `hz` 敏不敏感）。

## 复现

```
cd ~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/UniformApply.lean    # 0 errors
```

`#print axioms` 全部只列 `propext` / `Classical.choice` / `Quot.sound`。
