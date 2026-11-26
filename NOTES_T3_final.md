# NOTES_T3_final — T3 收尾：固定槽主链的方向账（2026-11-26 晚，子代理 `pvnp-t3-fin`）

> 工作副本 `/tmp/pvnp_stepB_a`，分支 `stepb_261126`（起点 `4dee423`）。
> 新文件：`PvsNP/StepBFinal.lean`（+ `scratch/probe_final.lean` 探针）。
> **没改** `StepOneStep.lean` / `ChainJoin.lean` / `EnumLoop*.lean` / `Poly*.lean`。
> gate：**3304 jobs / 198 条定理公理全白名单 / 179 files 文档核对 OK**，零 sorry（4 条 `sorryAx` 是
> `Collapse`/`Main` 那两处老账的下游，与本块无关）。

## 0. 口径（与 `HANDOFF_20261126.md` §〇 一致）

- **主链 = 固定槽那套**：`StepB.oneStep ▸ StepChain12.phase12`（`ChainJoin.oneStepThenPhase12`）。
- **`sB3` 那套 = 备选**：`StepBAssemble.stepB2` / `stepTM` 保留、不删、不再投人力。
  理由：`sB3` 快一倍（`stepTM` 右支 127 步 vs `oneStep ▸ phase12` 263 步），但入口头在 `y`、左文从 `s` 起，
  接不上 `stepA` 出口（头 `z`、左文从 `o` 起）⇒ 为省 100 步要另写一台表区▸格区转换机，不划算。**两条不混接。**

---

## 1. 固定槽那套到底覆盖不覆盖左方向？**不覆盖**（已证，不是猜）

`StepOneStep.lean` / `StepA.lean` 全文**没有一个 `dir`**：`stepA` 的第 3 段写死 `StepMove.moveRight`。
把它变成定理（`PvsNP/StepBFinal.lean` §1）：

```
def markerIdx : List (ℕ × Bool) → Option ℕ      -- 格子表里头格子（Bool = true）的序号

oneStep_marker_advances (m k a v) (A) (hA) :
  markerIdx (((m,false) :: A) ++ (a,true) :: (v,false) :: []) = some (|A| + 1)
∧ markerIdx ((m,false) :: (A ++ (a,false) :: (k,true) :: []))  = some (|A| + 2)

oneStep_marker_succ : 出口序号 = (入口序号).map (·+1)
```

⇒ **每趟把头标记严格右移一格**，而左移要求 −1。所以「固定槽链顺手把两个方向都覆盖了」这个假设是假的。

## 2. 左方向的入口形状：**就是 `dir = 1` 的入口形状**（不用造前缀机）

阶段 1（`readState`）与阶段 2（`phaseFindHead`）与方向无关；方向第一次出场是阶段 3（`moveRight` vs `moveLeft`）。
本块把「阶段 1 ▸ 2 ▸ 3L」串成一台并整趟证完：

```
abbrev navL := StepPhase.readState.seq (StepPhase.phaseFindHead.seq StepMove.moveLeft)

navLIn_tape : navLIn 与 StepB.oneStepIn 的左文/头/右文**逐字相同**（只差状态裹一层）
navL_run      : 整趟 run = navLOut（步数 navLsteps）
navL_run_state: 全程不停机（≠ accept ∧ ≠ reject）
```

`navL` 的出口（`navLOut`，`A = A' ++ [(z0,false)]`，`z0` = 左移目标格的值、`npad = W-(z0+2)`）：

```
左文 = o^(z0+1) ++ ((encCellsW W A').reverse ++ ((encCellW W m).reverse ++ s :: L'))
头   = x          （= 目标格打上标记：物理形状 o^(z0+1) ⟨x⟩ w^npad = encHeadW W z0）
右文 = w^npad ++ o^(a+1) ++ z :: (w^(W-(a+2)) ++ encCellW W v ++ 源段)
```

一句话：**左移那一步的「头三阶段」与右移共用同一条入口带子**，分叉只在阶段 3。
（如果哪天决定上 `dir = 0`，不用再造「摆入口形状」的前缀机。）

## 3. 真正缺的是什么：**一台左向写机**（不是入口形状、不是参数选择）

`dir = 1` 的写法是 `StepErase.eraseCell ▸ StepWrite.pushx ▸ StepWrite.copyRun`，
其中 `copyRun` 的入口硬要求「pad 右边紧跟 `s`」：`⟨0, L, x, w^pad ++ s :: encU k ++ R⟩`。
而左移之后（`navLOut` 的右文），目标格 pad 右边紧跟的是**旧头格的 `o`-串**。这写成全参数全称的否证：

```
rep_w_cons_ne       : w^n ++ c :: X ≠ w^pad ++ d :: Y     (c,d ≠ w, c ≠ d)
leftDest_ne_copyRunIn : w^npad ++ (o^(a+1) ++ z :: T) ≠ w^pad ++ s :: encU k ++ Src   （∀ pad,k,Src）
```

⇒ 左向写**必须**另造机器（把 `g'` 源段从右边**跨过旧头格**左移进目标格的 pad，
等价于 `copyRun` 的镜像；`StepNavDir` 的 `eraseSlot`/`pushSlot` 是同一路东西，但边界取的是 `s`，
固定槽布局里没有那个 `s`）。估 **250–350 行**（含形状记账）。**本块没造，不许假装它已有。**

## 4. 端到端（右）：真跑数字

`oneStep ▸ phase12`（`ChainJoin.joinTM`），落点逐字等于定理的出口（`== ` 判 true）：

| 参数 | 步数 | 出口（左文 ⟨头⟩ 右文，`z`/`o`/`s`/`x`/`w`） | 状态 |
|---|---|---|---|
| `W=5,q=1,m=2,k=1,a=3,v=2,A=[]` | **263** | `s s x x x z w s ⟨o⟩ o o z w o o o o z o o x w w s o o z` | `inr(inr(inr 1))` |
| `W=5,…,A=[(1,f)]` | **283** | `s s x x x z w s ⟨o⟩ o o z w o o z w w o o o o z o o x w w s o o z` | `inr(inr(inr 1))` |

## 5. 左方向（`dir = 0`）：真跑数字（跑到 `navL` 为止，**这就是现在的边界**）

| 参数 | 步数 | 出口（`== navLOut` 判 true） | 状态 |
|---|---|---|---|
| `W=5,q=1,m=2,k=1,a=3,v=2,z0=1,A'=[]` | **32** | `s s x x z w w s o o o z w o o ⟨x⟩ w w o o o o z o o o z w s o o z` | `inr(inr 2)` |
| `W=6,q=3,m=1,k=2,a=4,v=1,z0=2,A'=[(1,f)]`、`L=[s,w,z]`、`R6=[y]`（`?` = `y`） | **43** | `z w s s x x x x z w s o o z w w w o o z w w w o o o ⟨x⟩ w w o o o o o z o o z w w w s o o o z y` | `inr(inr 2)` |

**接不上的机器级证据**（真跑，不是推）：把 `copyRun` 放到左移出口那个窗口上跑 60 步，出口

```
o o o o o x ⟨w⟩ o o o o z w w o o z s y y z   ‖ 2
```

状态 `2`（不是接受态 `8`），`== (8 : Fin 10)` 判 **false**，头一路往右跑进 R6 的空白 —— 因为窗口里没有 `s`。

## 6. T3 能不能宣布完成？**不能**。剩下（按现在的口径重列）

1. **左向写机**（唯一真正的机器缺口）：把 `g'` 源段跨过旧头格左移进目标格 pad，
   出口要 `encHeadW W k` 形状 + 其余原样。估 250–350 行。做完之后 `dir = 0` 才谈得上整趟。
   （做完还差 `navL ▸ 写机 ▸ （回槽：`toMark3▸rearm▸slotWriteS▸slotNavX▸toSlot0` 那套要复核是否依赖头在最右）`）
2. **T9 循环不变量**：状态镜像格每趟不被更新 ⇒ 不变量必须是「镜像格 = 下一状态，由查表填」。
3. **T9 出口 `R` 区旧源段 `s :: encU k` 的改写长度账**（未证）。
4. **T9 总装**：把 `oneStep ▸ phase12` 套成循环 + T5 计数层 + 填 `Collapse.lean:109`。
5. （备选线，不投人力）`sB3` 那条若要复活，需要一台「表区▸格区」入口转换机 + `tail3L` 的入口 `≠` 定理（~30 行）。

**已经可以划掉的**：缺件 A/B/C/D/E/F（全完）、第 7 步整趟 `oneStep_run`、右方向端到端。

## 7. 判据（本块实测）

- `lake build`：**3304 jobs** 绿
- `bash tools/gate.sh`：三项全过（198 条定理公理全白名单 / 179 files / 零新 sorry）
- `#print axioms`（本文件 3 条主定理）：只 `propext` / `Quot.sound` / `Classical.choice`
