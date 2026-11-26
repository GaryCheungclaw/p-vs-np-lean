# NOTES_T3_stepB2 — `dirStep` 分支机 + `stepB` 串机 + `stepTM` 收口

> ## ⚠️ 口径（2026-11-26 20:4x 改，**本文件以下内容是备选线，不是主链**）
>
> **主链 = 固定槽那套**（`PvsNP/StepOneStep.lean` 的 `oneStep` + `ChainJoin` 接缝）。
> 本文件收的 `stepB2` / `stepTM`（= `sB3 ▸ dirStep ▸ phase12`）**降级为备选**：代码保留（`StepBAssemble.lean`）、
> 不删、不再投人力。理由：`sB3` 入口头在 `y`、左文从 `s` 起，接不上 `stepA` 出口（头 `z`、左文从 `o` 起），
> 快一倍但为省 100 步要写一台转换机，不划算。**两条不混接。**
>
> 本文件里 §6 的「没做的」两条中，第 2 条（`stepA ▸ stepB` 未做）**已由架构决定关闭**：
> 不做了，就用固定槽那条。第 1 条（左支入口）的现实口径见 `NOTES_T3_final.md`。

日期：2026-11-26 晚 · 工作副本 `/tmp/pvnp_stepB_a`（分支 `stepb_261126`，起点 `527639b`）
文件：`PvsNP/StepBAssemble.lean`（~820 行）· 探针 `scratch/probe_assemble.lean`（`#eval` 逐字打印）

---

## 0. 一句话

把 `tail3`（`dir=1`）与 `tail3L`（`dir=0`）接成**一台**分支机 `dirStep`（两支汇合到同一个接受态），
再把阶段 7▸8 串上去成 `stepB2 = sB3 ▸ dirStep`，最后接 `phase12` 得
「走一趟 = 一次查表模拟步」的 `stepTM`。零 sorry，gate 三项过（3291 jobs / 123 条 / 167 files）。

---

## 1. 接缝实测（先量再写，这次没踩坑）

`scratch/probe_assemble.lean` 打印（`pad1=2, k1=k2=k3=0, npad=1, u=2, pad2=3, kk=0`）：

```
① sB3 出口   L=soooxwsooxwsooxwso <x> R=wooozwwwsoz
② tail3 入口 L=<空>                <x> R=wooozwwwsoz          ← 右文逐字相同
```

⇒ **`StepB.sB3_run` 的出口配置与 `dirStepInR` 的入口逐字相同**（左文 = `slotOut` 三摞、头 `x`、
右文 = `tail9`）。这才是 `stepB` 的真接缝。**`bridge3` / `restoreBack` 都不在链上**：

| 件 | 头 | 左文 | 右文 | 结论 |
|---|---|---|---|---|
| `bridge3` 出口 | `x` | `b3Triple`（`s` 分隔、无 `x`/`w`） | `w^res ++ A ++ z :: …`（表残余） | 右文 ≠ `tail9`（已由 `StepBGapF.b3Right_ne_tail9` 全参数证明） |
| `restoreBack` 入口 | `y` | `s :: L` | `y^k z :: R` | ≠ `bridge3` 出口；≠ `dirStep` 入口（要 `x`） |
| `restoreBack` 出口 | `o` | `s :: L` | `o^k z :: R` | ≠ `dirStep` 入口（要 `x`） |

`bridge3` 是 `carry3` 的另一种做法（都干阶段 8），`restoreBack` 是 `sB3` 的**退化前缀**
（阶段 7 + 阶段 11，跳过 8/9/10）——都是**内部**件，不是前驱。
`dirStep` 的实际依赖顺序是 `restore ▸ markX ▸ carry3 ▸ markX ▸ dirStep`（= `sB3 ▸ dirStep`）。

---

## 2. 第 1 件：`dirStep` 分支机

### 骨架 `orAcc`（泛型，任意两台机）

```
orAcc M₁ M₂ : 状态 = Fin 2 ⊕ (Q₁ ⊕ Q₂)
  accept = Sum.inl 0    reject = Sum.inl 1    blank = M₁.blank
  δ: Sum.inr (Sum.inl q) → M₁ 的转移；q = M₁.accept 时原地一步跳到 Sum.inl 0
     Sum.inr (Sum.inr q) → M₂ 的转移；q = M₂.accept 时原地一步跳到 Sum.inl 0
```

就是把 `seq` 的「到接受态原地换状态」机制，用在**两条不同后段链**上，让它们汇到**同一个**接受态。
代价每支 +1 步。

| 定理 | 内容 |
|---|---|
| `orAcc_run_inl` / `orAcc_run_inr` | 单支整段搬运 |
| **`orAcc_run_right`** | 跑 `k` 步到 `M₁.accept`，再 1 步汇合到 `Sum.inl 0` |
| **`orAcc_run_left`** | 同上（左侧） |
| `orAcc_nohalt_inl` / `orAcc_nohalt_inr` | `k+1` 步内状态恒为 `Sum.inr _`（≠ accept/reject） |

### `dirStep`

```
dirStep d := if d then orAcc tail3 tail3L
             else { orAcc tail3 tail3L with start := Sum.inr (Sum.inr tail3L.start) }
```

`d` **只**选 `start`（`true` → `tail3` 入口，`false` → `tail3L` 入口）。`run_start_irrel` 说明
改 `start` 不动 `run`，所以 `dirStep_run_eq`：两支的 `run` 与 `orAcc` 逐字相同。

| 定理 | 步数 | 出口 |
|---|---|---|
| **`dirStep_run_right`** | `tail3steps npad u pad2 kk + 1` | `dirStepOutR`（状态 `Sum.inl 0`） |
| **`dirStep_run_left`** | `tail3Lsteps npad u v + 1` | `dirStepOutL`（状态 `Sum.inl 0`） |
| **`dirStep_nohalt_right`** | `i < 上者` | ≠ accept ∧ ≠ reject |
| **`dirStep_nohalt_left`** | 同上 | 同上 |

**为什么分叉只能落在 `start` 上**：`dir` 在 `hitDir` 里是**状态**（接受 = 向右、拒绝 = 向左），
不是带子符号；TM 读不到自己的状态再跳。所以「同一台机、两个入口态，由证明按 `dir` 挑」是唯一合法写法
——`hitDir_run_right` / `hitDir_run_left` 本来就是这形状。

**两支入口带子本来就不同**（不是缺口）：

```
tail3  入口：L=<空>            <x> R=wooozwwwsoz             （格区在光标右）
tail3L 入口：L=oowzooos        <x> R=…                      （格区在光标左）
```

---

## 3. 第 2 件：`stepB2 = sB3 ▸ dirStep`

```
stepB2 d          := StepB.sB3.seq (dirStep d)
stepB2steps        = sB3steps k pad1 k1 k2 k3 + 1 + (tail3steps npad u pad2 kk + 1)
stepB2In          = mq Sum.inl (sB3Core …)                     （= StepB.stepBIn 同一条带子）
stepB2Out         = mq Sum.inr (dirStepOutR … (stepBLeft3 …) R)
```

| 定理 | 内容 |
|---|---|
| **`stepB2_run`** | 整趟 `stepB2steps` 步 + 全程不停机（`seq_round`） |
| **`stepB2Out_tape_eq_stepBOut`** | 新出口带子**逐字段** = 老 `StepB.stepBOut` |

最后那条是**核对**：`StepB.stepB`（阶段 7→11 老串机，`dir=1` 硬写死）恰好就是 `sB3 ▸ tail3`，
即 `dirStep true` 那一支 —— 同一台机、同一个出口。本块只是把「`dir=1` 写死」换成「按 `dir` 选」，
**没有换机**。

`stepB2steps − stepBsteps` **只差 1 步**（汇合那一步）：同参数实测
`stepB2steps 0 2 0 0 0 1 0 3 0 = 115`、`StepB.stepBsteps 0 2 0 0 0 1 0 3 0 = 114`
（两条都是 `decide` 实例）。

---

## 4. 第 3 件：`stepTM = stepB2 true ▸ phase12`

### 为什么不是 `stepA ▸ stepB`（口径，别哄）

`stepA ▸ stepB` **接不上**，实测：

```
StepA.stepAOut : 头 = z，左文 = o^(k+1) ++ (s :: …)          ← 左文以 o 起
stepB2In       : 头 = y，左文 = s :: L                       ← 左文以 s 起
```

两条设计是**平行**的：
* **固定槽设计**（缺件 D 定案）：`stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0` = `StepOneStep.oneStep`，
  已由 `ChainJoin.oneStepThenPhase12` 接到 `phase12`。`stepA ▸ 阶段 7–11` 的**真正**串机在那里。
* **`sB3` 设计**（`StepB.lean` 那条）：阶段 7▸8 的独立实现，入口头在 `y`。本文件收的就是这条。

两条不能混接。所以本块的「整趟」= `stepB2 ▸ phase12`：

```
stepB2 出口：⟨_, s :: (w^(pad2−kk−1) ++ (x :: …)), o, o^kk z :: R⟩
phase12 入口：⟨_, L,                              o, (encCfgW W kk vs).tail ++ R₀⟩
             (encCfgW W kk vs).tail = o^kk z :: w^(W−(kk+2)) ++ s :: encCellsW W vs   （StepChain12.encCfgW_tail_eq）
```

⇒ 右文接得上（`hright`），左文任意（`L := stepB2Out.left`），头都是 `o`。状态层由 `TM.seq` 交接。

```
stepTM      := (stepB2 true).seq StepChain12.phase12
stepTMsteps  = stepB2steps … + 1 + phase12Cost W v |A|      （phase12Cost W v n = (W+1)+1+(nW+v+3)+1+(nW+v+3)）
```

| 定理 | 内容 |
|---|---|
| **`stepTM_run`** | 整趟 `stepTMsteps` 步 + 全程不停机；出口 = `phase12_run_cfg` 的出口（状态注入外层） |

「走一趟 = 一次查表模拟步」：走完阶段 7▸8▸(9/10/11) 就把新状态写回配置，紧接着 `phase12` 起来查下一格。

---

## 5. 真跑数字（`decide` 核内真算，不是打印）

| 检查 | 结果 |
|---|---|
| `tail3steps 1 0 3 0 + 1` | 35 |
| `dirStep true` 跑 35 步 | 落点逐字 = `dirStepOutR 1 0 3 0 [] []` ✔ |
| `tail3Lsteps 1 0 1 + 1` | 61 |
| `dirStep false` 跑 61 步 | 落点逐字 = `dirStepOutL 1 0 1 [z,o] []` ✔ |
| `stepB2steps 0 2 0 0 0 1 0 3 0` | 115 = 79 (sB3) + 1 + 35 |
| `stepB2 true` 跑 115 步 | 落点逐字 = `stepB2Out 0 2 0 0 0 1 0 3 0 [] []` ✔ |
| `phase12Cost 2 0 0` | 11 |
| `stepTMsteps 0 2 0 0 0 1 0 3 0 2 0 []` | 127 = 115 + 1 + 11 |
| `stepTM` 跑 **127** 步 | 落点逐字 = `stepTMOut 0 2 0 0 0 1 0 3 0 2 0 [] [] [] []` ✔ |

出口带子（右支，`npad=1 u=0 pad2=3 kk=0`）：`L=zwooxwws <o> R=z`，状态 `Sum.inl 0`。
左支（`npad=1 u=0 v=1`、`L0=[z,o]`）：`L=ozsoxws <o> R=z`，状态 `Sum.inl 0`。

---

## 6. 没做的（老实说）

* **左支的入口没法从 `sB3` 拿到**：`tail3L` 的入口左文是
  `o^(u+1) ++ (w^npad ++ z :: (o^(v+1) ++ s :: L0))`（`o^..` 之后是 `w`），
  `sB3` 出口左文是 `slotOut` 三摞（`o^..` 之后是 `z`）——**形状直接可判不相等**，但本块没把它
  写成 `≠` 定理（要做约 30 行，形如 `StepBGapF.b3Right_ne_tail9`）。所以
  `stepB2 false` 的整趟定理**没有**：它缺一台「把 `dir=0` 的格区布局摆出来」的前缀机
  （设计上就是 `StepNavDir.dirStepL` 那一系，但入口来源未定）。
* **`stepA ▸ stepB` 未做**：见 §4，两者不可接；固定槽那边已有 `oneStepThenPhase12`。
  要不要把两条设计合并（或正式宣布只保留一条）是**架构决定**，留给主会话。
* `T9` 的循环不变量（镜像格每趟不更新）仍需「镜像格 = 下一状态，由查表填」这条不变量；
  本块不碰。

---

## 7. 判据

* 零 `sorry` / `admit`；`#print axioms` 只 `propext` / `Classical.choice` / `Quot.sound`
* `bash tools/gate.sh`：**3291 jobs** / **123 条定理公理全白名单** / **167 files 文档核对 OK**
* 提交：`70caefa`（第 1 件）· `?`（第 2+3 件）
