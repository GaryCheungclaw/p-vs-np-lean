# CARD L7cw · 通用 k 总账收口：`stepV2_run` 的 `∀ k` 版（Σ mᵢ(k)）

## 接卡
- 目录 `.../p-vs-np-lean/`，先 `git log --oneline -3`；`export PATH="$HOME/.elan/bin:$PATH"`
- 🔴 不跑全库｜不通读仓库｜不改已有文件｜**写文件前先 `ls`**｜只 `git add` 自己文件（**严禁 `git add -A`**）
- 🔴 15 分钟硬限｜新文件 `PvsNP/StepV2RunGeneral.lean`
- 🔴 改 `.lean` 用整文件 `write`

## 弹药（七段全通用，模板齐）
| 组 | 定理 | 闭式 | commit |
|---|---|---|---|
| readH | `legH_general` | `2k+5` | `25c240d` |
| rew2–5 | `legs_rew_general`（四段同构） | `len+1`（与 k 无关） | `df9523b` |
| readS | `legS_general` | `3k+7` | `b1773db` |
| writeH | `leg_writeH_general` | `k+1` | `bf24da8` |
| writeS | `leg_writeS_general` | `2k+4` | `c6dec30` |

注：k=1 时 `2k+5=7`、`3k+7=10`、`k+1=2`、`2k+4=6`，与旧 `(7,1,10,4,2,3,6)` 的七段对应关系需**逐条核对**（旧表里有 1、4、3 三个数，要看是否被合并进 `len+1` 或另有腿）。

## 任务（150–250 行）
1. **先核对**：旧七段 `(7,1,10,4,2,3,6)` 与新的五个闭式怎么对应？多出来/少掉的腿是哪几条
2. `stepV2_run_general (k) (hk : 0<k) …`：`Σ mᵢ(k)` 步走到 `accept`
3. `stepV2_steps_general`：给出 `k` 的显式多项式（尽量化成闭式）
4. 若某条腿对不上，**列缺口**，别硬拼

### 硬要求
- **第 1 条必须先做**：账对不上就没法拼
- 用 `Leg.transport` 或现成的 `Leg` 传递拼，别重证
- 做不完交第 1 条 + 部分总账

## 判据
单文件 `lake env lean` + `lake build PvsNP.StepV2RunGeneral` 均 EXIT=0；零 error / 零 warning / sorry / admit / 新 axiom；公理 ⊆ `[propext, Classical.choice, Quot.sound]`

## 报告（≤ 12 行）
七段对上了没（首句 + 对应表）、总步数闭式、commit、行数、EXIT、公理表。
