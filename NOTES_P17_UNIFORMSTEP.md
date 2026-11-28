# NOTES_P17_UNIFORMSTEP —— `patchSymFrom`（③）交付

日期：2026-11-29（第三棒，起点 `b41fb8c`）
文件：`PvsNP/UniformStep.lean`（**新增**，未改任何旧文件）
零 sorry、零 admit；三条主定理 axioms 只有 `propext` / `Classical.choice` / `Quot.sound`。

## 拍板的三条（执行结果）

### ① 参数区常驻布局

不再逐字对齐 `applyTM` 的出口。定义**自己的**一致版布局：带子最右端一块固定参数区

```
… cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: ⟨参数区⟩ ++ hz :: rest
参数区 pRegion W g' q' d = hw^W ++ [ho] ++ hw^g' ++ [ho] ++ hw^q' ++ [ho] ++ dblk d   （只 ho/hw）
```

- `hm` = 格区结束标记；参数区用 `ho` 分隔三段一元块 + 一块方向，`hz` 收尾。
- 机器**只读不写**这一区（`.pre` 撞 `hm` → `.rW/.rG/.rQ/.rD0/.rD1` 读 → `.back` 左行回 `hs`）。
  所以「残留 `hz` 谁吃」的问题不存在 —— 参数区原样留在 `hm` 之后，下一回合按同一布局读。
- 出口带尾巴上仍是 `hm :: hw :: regionRight …`，与入口**逐字相同**（参数区原样）。

### ② `g' = 0` 补上

`UniformApply.wsymFrom_run` 要求 `1 ≤ g'`。新增：
- `wsymFrom_run_zero`（`3 ≤ W`，步数 `2W+2`）：数完 `W` 块读头直接落在分隔 `ho` 上，
  `scanG W 0` 一步进 `wr (W−1) 1`，其余照抄（照 `UniformPatch.posIn_zero` 的补法）。
- `wsymFrom_run_zero_written`：出口左带前缀 = `(written (wsym W 0) (W−1)).reverse`
  （与 `wsymFrom_run_written` 同一形状）。

⚠️ 注意：`patchSymFrom` 的读机目前只证了 `1 ≤ g'` / `1 ≤ q'` 的正块情形（见「未覆盖」）。

### ③ 方向 `d` 走运行期读（三向块）

`dblk`：`ho::hw` = 左、`hw::ho` = 右（这两条与 `UniformState.DirDecode` **逐字一致**），
`ho::ho` = stay（`dirDecode` 会判 `err`，故不冲突）。`.rD0/.rD1` 两相把块读进状态里的 `d`；
`aδ` 里没有 `d` 常量。

## 交付清单（`UniformStep.lean`）

| 名字 | 内容 |
|---|---|
| `dblk` / `pRegion` / `regionRight` | 参数区布局（`pRegion` 是物理带；`regionRight` 是「首符号当读头」的右带） |
| `PS` / `pδ` / `patchSymFrom` | 13 个相位 + 无参数 `δ` |
| `dPre_*` `dRW_*` `dRG_*` `dRQ_*` `dRD0` `dRD1_*` `dBack_*` `dScan*` `dWr*` `dSeekL*` `dHome*` | 转移表取值 |
| `rWstep` / `rGstep` / `rQstep` (+`rGzero`/`rQzero`) | 数一元块（`m+2` 步，状态带计数器） |
| `rD_left/right/stay` | 方向块两步（读两符号 → `back W g' d`，读头落到 `hz`） |
| `readRegion_left/right/stay` | 整段读：`W+g'+q'+5` 步，**区原样**，出口左带 `(pRegion …).reverse ++ L`，读头 `hz` |
| `core_right/stay/left` | 与 `applyTM_right/stay/left` 逐字同形（`scan`/`wr`(=`writePat`)/方向步/`home`） |
| **`patchSymFrom_left/right/stay`** | 主规格：`posIn` → 读参数区 → 写格体 → 按 `d` 摆头 → `home` |

### 主规格（以 `right` 为例，`A = cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR`）

```
patchSymFrom.run (2·|A| + 2·(W+g'+q'+5) + 2·|cellsOf W vsL| + 2W + 10)
  ⟨pre, L1, hs, A ++ hm :: hw :: regionRight W g' q' right rest⟩
= ⟨halt, L1, hs, cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR
      ++ hm :: hw :: regionRight W g' q' right rest⟩
```

（`stay` 少 1 步：`+9`，出口头格 `headcell W g' ++ cell W u`；`left` 步数同 `stay`，
入口 `vsL' ++ [w]`、出口 `cellsOf W vsL' ++ headcell W w ++ cell W g' ++ …`。）

步数拆解：`(|A|+2)` 定位 + `(W+g'+q'+5)` 读区 + `(|区|+1+|A|+2)` 回墙 + `core`。

## 下游怎么用

1. 入口构造：`⟨PS.pre, L1, hs, cells… ++ hm :: hw :: regionRight W g' q' d rest⟩`
   （`hw :: regionRight … = pRegion … ++ hz :: rest`，桥 = `pRegion_left/right/stay_form`）。
2. 出口的 `L1` 与入口一致；`hm` 之后的参数区原样 —— 下一回合（`setStateFrom` 之类）直接读。
3. 写格体走的是 `ApplyTM.wsym` + `ApplyTMWalk.writePat`，逐字对齐 `applyTM` 的格体形状，
   所以 `cell W g'` 的结论可直接复用 `ApplyTM.cell_rev` 等。

## 未覆盖（下一步）

- **读机的零块**：`q' = 0`（以及 `g' = 0`）在参数区里是空块，读机需要 `posIn_zero` 同款补法
  （`rGzero`/`rQzero` 已就位，缺的是把 `readRegion_*` 的 `1 ≤ g'`/`1 ≤ q'` 拆掉）。
  目前主规格要求 `1 ≤ g'`、`1 ≤ q'`。
- 空间：`cellCount` 不变（读区只动读头、写格体不改长度）还没写成定理；
  需要就先抄 `wsymFrom_space` + `cmpLe_space_*` 的写法。
- `q'` 目前只读不传（核心相位不需要它；它是给下一回合写状态用的）。

## 复现

```
cd ~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/UniformStep.lean    # 0 errors
```
