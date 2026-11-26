# NOTES_T3_gapD_design — 状态槽最终落哪（2026-11-26 14:2x，子代理 `pvnp-gapD-design`）

> 问题只有一个：**状态槽（新状态 `q'` 写在哪一格）最终落哪？** 它决定缺件 F 与左分支各自要不要机器。
> 本文件：三候选 + 硬判据打分 + 选定 + 对 F/左分支的行数结论 + 施工顺序。
> 配套机器级证据：`PvsNP/StepBGapD.lean`（本块新增，零 sorry，`#print axioms` = `[propext, Quot.sound]`）。
> 工作副本 `/tmp/pvnp_stepB_a`，分支 `stepb_261126`。

---

## 0. 结论先说

**状态槽落「配置段第 0 格」，固定不动。** 一句话理由：阶段 1–6（`readState` / `phase12_run_cfg` /
`stepA` / `stepAback`，全仓库已经证完的主干）**逐字要求**「状态格在配置段最前、头压它的第一个 `o`、
全带只有一个 `x`」，任何让状态格漂移的摆法都得重写主干或再造「找状态格」机；把槽位钉在第 0 格，
缺件 F 的「目标格」就变成**槽位自己的预留空白**（不用造格 ⇒ **F 需 0 行机器**），
左分支也不再需要 `copyRun` 的镜像机（**100–140 行**，不是 260–320）。

---

## 1. 现状：仓库里有两套格子约定（这是 F/E/左分支所有缺口的根）

| | **阶段 1–6 世界**（`CfgCodec` / `StepPhase` / `StepA`） | **阶段 8–11 世界**（`Carry` / `StepB` / `StepBFree`） |
|---|---|---|
| 格子 | `encCellW W v = o^(v+1) z w^(W-v-2)`，**均匀宽 `W`、格间无分隔符** | `slotOut` 一格 = `o^(k+1) x w^(pad-k-1)`，**每格后跟一个 `s`** |
| 格内标记 | 普通格 `z`；头格 `x` ——**全带唯一** | 每格一个 `x`（抄写游标）——**可多个** |
| 状态格 | **固定在第 0 格**；`readState` 跑 `W+1` 步停在 `s`，
即「距配置段首恰好 `W` 格、与 `q` 无关」（`readState_run`） | `slotOut kk pad2` 原地写出来，**位置跟着头跑** |
| 谁依赖 | `StepPhase.readState_run` / `StepChain12.phase12_run_cfg` /
`FindAndBack.findAndBack_run` / `StepA.stepA_run` / `StepAJoin.stepAback_run` / `CfgCodec` 往返 | `Carry.carry3_run` / `StepB.stepB_run` / `StepBFree.tail3_run` |

**缝在哪**（本块新定理 `slotOut_rev`）：`Carry.slotOut k pad X` 倒过来（物理序）恰好是

```
X.reverse ++ encHeadW (pad+1) k ++ (s :: o^(k+1))
```

即 `copyRun` 的产物**已经是**一个宽 `pad+1` 的定宽格 `o^(k+1) x w^(pad-k-1)`（= `encHeadW`，只差 `x` / `z`），
后面跟一个 `s` 和原样留下的源段。**⇒ 两套约定在「格子这一层」是同一个东西**，差别只有两处：
格内终止符 `x` vs `z`、以及格与格之间多不多那个 `s`。所以「统一到 `encCfgW`」不是换编码，
是给 `slotOut` 的产物补一步 `x → z`、并把那个 `s` 挡在数据区之外。

---

## 2. 三个候选布局

### 候选 1（**选定**）· 槽位固定在配置段第 0 格 + 「状态镜像格」

- **槽位**：配置段第 0 格，永远 `encCellW W q`。前地标 `s` 放在 `L` 的头上（`L := s :: L'`）——
  `readState_run` / `findAndBack_run` / `phase12_run_cfg` 的 `L` **全部是全称量化的** ⇒ 前地标**零成本、零破坏面**。
- **谁造那一格**：**没人造**。第 0 格的「值源」= 紧跟其后的**状态镜像格**（`vs` 的第 0 格，编码时由编码器填、
  解码时丢弃）。写 = `eraseCell ▸ pushx ▸ copyRun`（三台全已证）+ 1 步 `x→z`：
  产物宽度正好 `W`（`#eval` 真跑：`o,o,z,w,w` → `o,o,x,w,w`），`copyRun` 不动源段 ⇒ 镜像格下一趟还能用。
- **缺件 F**：**0 行**。F 要的「目标格 `w^pad2 s` + 其后 `encU kk` 源格」= 第 0 格自己的预留空白 + 镜像格的头 `o^(q'+1) z`。
- **左分支（dir=0）**：**不需要镜像 `copyRun`**。`copyRun` 的入口要求（游标 `x` + `w^pad` + `s` + 源）**与方向无关**；
  方向相关的只有 `eraseCell` / `pushx` 两个 1 格扫 ⇒ **100–140 行**。
- **怎么死**：
  ① 编码多一格 ⇒ 要重证 `CfgCodec` 的往返（`encCfgW₂`/`decCfgW₂`，**加法**，120–180 行，旧定理不动）；
  ② 第 0 格的写要先「定位到槽位并把游标落在 `z` 右侧」，多一次 O(区宽) 走（量级见 §8，不是新债）；
  ③ 前地标 `s` 必须在**初始**带上就摆好（一次性、编码约定）。

### 候选 2（**否决**）· 贴新头（= 现状 `stepB` / `tail3` 的 `slotOut` 设计）

- **槽位**：跟着头跑，每趟在头旁边新写一格。
- **谁造**：一台新的「造/写目标格」机。
- **缺件 F**：真缺口，250–320 行（`StepBGapF` 已经验伪到「差的不是一格，是整格」）。
- **左分支**：`copyRun` 全镜像 260–320 行；**而且**状态格跟着头跑 ⇒ 每趟还得把它搬回配置段最前
  （O(区宽) 搬运/移位）或者改阶段 1。
- **怎么死**：**破坏面最大**。区里出现多个 `x`（每格一个游标）+ 多个 `s`（格间分隔）⇒
  `phaseFindHead`（靠「右扫找 `x`」定位头格）与 `readState`（靠「固定偏移 `W`」）**同时失效**，
  `encCfgW` 的整定宽连续性也没了 ⇒ `StepPhase` / `StepChain12` / `StepA` / `StepAJoin` 四个文件作废。
  整条已证主干要重写，或者再造「找状态格 + 消歧义」机（200–300 行）。

### 候选 3（**否决**）· 槽位漂移（每趟在锚点左侧新写一格，旧格降级为历史，历史被 `L` 吸收）

- **槽位**：「当前配置段最左那格」，每趟右移一格。
- **谁造**：这一趟自己（在锚点左边写 + `x→z` + 走到格首）。
- **缺件 F**：0 行（与候选 1 同理）。
- **左分支**：同候选 1，100–140 行。
- **怎么死**：
  ① 配置段绝对位置每趟漂一格 ⇒ 阶段 2 的走数（`A.length * W + (W+v+3)`，见 `findAndBack_run`）每趟变，
  T5/T9 的步数/空间账必须按期重算；
  ② 旧状态格留在区里，是「`z` 收尾 + 一元段被 `x` 涂过」的**格样诱饵**，任何将来要往锚点左边走的机都会撞上；
  ③ `copyRun` 的产物**只在状态格右侧**有 `s`，格首地标在左侧**造不出来**（写 `s` 就要覆盖符号）⇒ 还得加「造地标」机（80–120 行）。
  总价 220–310 行（最便宜），但留两个结构债。

---

## 3. 硬判据打分（1–5，5 最好）

| 判据 | 候选 1 | 候选 2 | 候选 3 |
|---|---|---|---|
| 直接成本（行） | 3（580–800） | 1（810–1010） | 4（220–310） |
| 可证性（能复用多少已证机/定理） | 5（`eraseCell`/`pushx`/`copyRun` 原样；循环入口**逐字** = `stepAIn`） | 1（主干作废，全靠新机） | 3（`stepB` 出口形状现成，但要造地标 + 重算账） |
| 对既有定理的破坏面 | 5（只加 `encCfgW₂` 往返；地标被 `L` 的全称量化吸收） | 1（四个文件失效） | 2（`|A|·W` 类步数定理全部按期重述） |
| 后续 7–11 的通用性 | 5（写格 = 「擦/推/抄」三件套，任意格、任意方向、任意值） | 2（只在 `slotOut` 布局里成立） | 3（只在「贴着锚点」时成立） |
| **合计** | **18** | 5 | 12 |

**选候选 1。** 关键不是它最便宜（候选 3 更便宜），而是它**不欠债**：
它把「循环的一次迭代」的出口做成 `phase12_run_cfg` 入口的**逐字**形状（`L := s :: L'`），
于是 1–6 的整套证明（含 `stepA`、`stepAback`、`findAndBack`）**原样继续用**，
T9 总装不需要新编码；候选 3 省 300 行，但要重算每期的步数/空间账、并在区里留诱饵格。

---

## 4. 对缺件 F 的结论：**F 不是独立缺口，是「格区布局没定」的症状；选定后 0 行**

两条机器级证据（都在仓库里，零 sorry）：

1. `StepBGapF.b3Right_ne_tail9`：`bridge3` 出口右文（`A = []`，全参数全称）**永不**等于 `tail9`
   ⇒ 「其实能接」被否证。
2. **`StepBGapD.b3Right_ne_mrEntry`（本块新增）**：就算把 `copyRun` 从行尾整个拿掉、只留
   `moveRight ▸ backToSep`（入口右文 `w^npad ++ o^(u+1) ++ z :: R'`），**仍然接不上** ——
   剥掉 `w` 前缀后 `bridge3` 那边第一个符号是 `z`，`moveRight` 要 `o`。
   ⇒ **缺的不是「目标格」这一件家具，是整格。**

选定方案里，`bridge3` 出口右文的**表残余根本不需要当格区用**：三摞（`b3Triple`，缺件 E 已证可原样喂尾机）
就是三个值，其中最近那摞（`k3 = q1`）就是「状态镜像格」的值源。于是 F 要造/写的那一格
= **第 0 格自己的预留空白**，那格每趟都在（不变量），由 `eraseCell▸pushx▸copyRun` 原地写，**不需要造格**。
⇒ `StepBGapF` 里 250–320 行的估算 **作废（0 行）**。

---

## 5. 对左分支（dir=0）的结论：**不需要 `copyRun` 的镜像机；100–140 行**

- 为什么不用镜像 `copyRun`：`copyRun` 的入口要求（游标 `x` + `w^pad` + `s` + 源段 `o^(k+1) z`）**与方向无关**；
  方向只影响「游标落在哪一格的哪个位置」。
- 方向相关的只有两个 1 格扫：`eraseCell` 与 `pushx`（它们的陈述里 `z` 紧贴游标左侧 = `moveRight` 之后的位形）。
  dir=0 时游标占了 `z` 位，所以只需两个「无 `z`」版小机（各自就是同一段单符号扫，30–40 行），
  `copyRun` / `x→z` / `backToSep` **全部原样复用**。
- ⚠️ **口径（别哄）**：这一条是**从 `eraseCell_run` / `pushx_run` / `moveLeft_run` 的陈述逐字推的**，
  本块**没有**做 dir=0 的机器级验证（`#eval` 只复核了旧事实：`moveLeft` 出口右文 = `w^npad o^(u+1) z :: R`，
  不是 `copyRun` 入口）。施工到这一步第一件事是拿 `#eval` 把这条断言验掉，验不过就回到镜像方案（+140 行）。
- 所以 `stepB` 计划里 260–320 的镜像估价 **下调到 100–140**。

---

## 6. 施工顺序（每步 `#eval` 真跑 + `bash tools/gate.sh`）

| # | 内容 | 估价 | 状态 |
|---|---|---|---|
| 1 | `slotOut_rev`（两套约定同一格子层）+ `b3Right_ne_mrEntry`（F ⊂ D） | — | ✅ 本块，`StepBGapD.lean`，commit `e901ffd` |
| 2 | `encCfgW₂` / `decCfgW₂`（状态格 + 镜像格 + 数据格；前地标 `s` 进 `L`）+ 往返 | 120–180 | ✅ `StepCfgW2.lean`（189 行），commit `549ca46`。布局 = 状态格 `|` `s` `|` 镜像格 `|` 数据格；`encCfgW₂_eq` **逐字 rfl**（镜像格就是 `vs` 第 0 格）⇒ `decCfgW_encCfgW` 原样可用。定理：`decCfgW₂_encCfgW₂` / `decCfgW₂_append`（后缀无关，第 7 步要用的形状）/ `encCfgW₂_length` / `cfgW₂In_band`（`s` 只在左文里）。`decide` 实测 `W=5,q=1,m=2,vs=[(0,·),(3,·)]` → 21 符号，读回 `some (1, vs)` |
| 3 | `slotWrite` = `eraseCell ▸ pushx ▸ copyRun` 抽成独立组合引理：
`encCellW W v` 原地 → `encHeadW W k`，宽度不变（`stepA` 内部已做过这三段，此处一般化掉 `a+2 = W` 限制） | 80–120 (+25 若 `pushx` 缺 safe) | ✅ `StepSlotWrite.lean` §1（128 行），commit `549ca46`。**`a + 2 = W` 一般化成功**：前提只剩 `v + 2 ≤ W`（旧值装得下）+ `k + 2 ≤ W - 1`（`copyRun` 的 `pad = W-1`），`stepA` 既有定理一条未动。出口物理序 `slotWrite_phys` = `L ++ z :: encHeadW W k ++ s :: encU k ++ R`（用第 1 步的 `slotOut_rev` 收口），宽度 `slotWrite_width`。`pushx` 的 safe 已有现成的（`StepA.pushx_run_state`），没多花 25 行 |
| 4 | `zMark`（`x→z`，1 步）+ run/safe | 40 | ✅ `StepSlotWrite.lean` §2（44 行），commit `549ca46`。`zMark` / `zMark_run` / `zMark_safe` / `zMark_tape`（`encHeadW W k` 原地变 `encCellW W k`，宽度不变） |
| 5 | `toSlot0`：左扫 `{o,w,z,x}` 停在前地标 `s`，右 1 步 = 第 0 格第一个 `o`（`backToSep_run` 的同构推广） | 90–120 | ✅ `StepNavDir.lean` §1（151 行）。`toSlot0_run` / `toSlot0_run_state`：`A` 只有 `{o,w,z,x}` 时 `run (|A|+3) ⟨0, A ++ o :: s :: L, g, R⟩ = ⟨1, s :: L, o, (A.map slotId).reverse ++ slotId g :: R⟩`，`slotId` 即 `x ↦ z`（**上一块的坑按设计要求并进左扫**，见 §8）。超估价 31–61 行 = `toSlot0_run_state`（`seq` 用的前缀安全） |
| 6 | `dirStep`：dir=1 用 `moveRight`；dir=0 用 `moveLeft` + 两个「无 `z`」扫（§5） | 100–140 | ✅ `StepNavDir.lean` §2–§4（383 行）。`dirStepR_run`（= `moveRight_run` 正序写法）、`eraseSlot`（无 `z` 擦格，边界 `s`，`2v+5` 步）、`pushSlot`（无 `z` 推光标，边界 `s`，`4(v+1)+2` 步）、`dirStepL_run`（`moveLeft ▸ eraseSlot ▸ pushSlot`，`dirStepLsteps npad u v` 步）。**§5 断言验不过**（机器级理由见 §8）：两个扫必须作用在**左文**、边界是 `s` |
| 7 | 整趟 `oneStep_run`：`stepA(1–6) ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0`（原计划的 `slotWrite ▸ zMark` 不成立：`stepA` 出口头压在**最右**的源段终止符上、且第 0 格已被涂成 `x^(q+1) z w^fill`，`eraseCell` 状态 1 只吃 `o` ⇒ 见 §9），出口**逐字** = `phase12_run_cfg` 入口，步数显式 | 150–200 | 🟡 机器 4 台全证完（§9.3，`StepOneStep.lean`）+ 端到端 `#eval` 通（§9.4）；**只剩细化 `oneStep_run` 本体**（§9.5，约 5 处 `seq_round` 交接） |
| 8 | T9 总装（`stepTM` + T5 计数层） | 另计 | ⬜ |

**2/3/4 实测总行数 361**（189 + 128 + 44，含注释与 `decide` 验算；不含探针 `scratch/probe_step234.lean` 71 行）。
原估价 240–340，超 21–121 行，主要花在**第 2 步的「后缀无关往返」**（`decCfgW₂_append`：
`decCfgW` 内部的 match 得先掰成 `decCfgW_step` 才肯化简）——这钱必须花，第 7 步的带上配置段右边永远有东西。
剩 5/6/7 的估价仍是 340–460 行。

**合计 580–800 行**（含已完成的第 1 步），对比原计划的「F 250–320 + 左 260–320 + D ≥300 = 810–940」，
省 250–350 行，且**零破坏面**。顺序上的硬要求：**2 → 3 → 5 → 6 → 7**（3 依赖 2 的镜像格位置，
7 依赖 3/5/6 的逐字形状）；第 7 步之前不要碰任何 T9 的东西。

---

## 7. 口径（别哄）

- **时间**：选定方案每趟多一次 O(区宽) 的走（`toSlot0`）。但阶段 2 本来就走 `A.length * W` 且**来回**
  （`findAndBack_run` 的步数），所以这是**常数因子**（约 ×2），不是新的渐进因子。
  T5 计数层按「每趟 O(`|vs|·W`)」写即可（与 `bridge3` 的 `tSeg P k A` 同量级）。
- **空间**：多一格（镜像格）+ 无残留（`copyRun` 不动源段，源段就是镜像格本身）⇒ 空间只 +`W`
  （编码常数），**不随时步增长**。这一点比候选 3（每趟 +`W`，O(s·W) 增长）干净。
- **没做**：候选 2/3 **没有**写成机器（只做判定）；`stepA` 的 `a + 2 = W` 限制能否在第 3 步一般化掉
  是本设计最大的未定项 —— 抽不出一般引理就**多带一条前提**，但**绝不许削弱 `stepA` 既有定理**。
- **不许**：为了让 F / 左分支「看起来接上了」去改 `stepB` / `tail3` 的陈述、加前提、或删掉 `z`。
  （`b3Right_noZ` 那条假想形状已经证过「删 `z` 也不行」，那条否证要留着。）

---

## 8. 施工记录（2026-11-26 下午，第 2/3/4 步落地）

* **第 2 步**（`StepCfgW2.lean`，189 行）：`encCfgW₂ W q m vs = encCellW W q ++ s :: (encCellW W m ++ encCellsW W vs)`。
  关键便宜处：镜像格**就是** `vs` 的第 0 格 ⇒ `encCfgW₂_eq` 是 `rfl` ⇒ `decCfgW_encCfgW` 一条不改就能用。
  `decCfgW₂` = 读定宽配置后 `List.tail`（丢镜像）。前地标 `s` 不进编码（`cfgW₂In` 的左文 = `s :: L'`）。
* **第 3 步**（`StepSlotWrite.lean` §1，128 行）：`slotWrite = eraseCell.seq (pushx.seq copyRun)`。
  **`a + 2 = W` 一般化成功**，新前提 `v + 2 ≤ W`（旧值）+ `k + 2 ≤ W - 1`（新值走 `copyRun`，`pad = W-1`）。
  两处非平凡：填充补齐 `w^(v+1) ++ w^(W-(v+2)) = w^(W-1)`（`omega` 一句），出口物理序借 `slotOut_rev`。
* **第 4 步**（同文件 §2，44 行）：`zMark`（`x→z`，1 步）+ `zMark_tape`（`encHeadW W k` → `encCellW W k`，同宽）。
* **`#eval` 实测**（`scratch/probe_step234.lean`，真跑，不是推）：
  * `W=5, v=1, k=1`：65 步 → `z | o,o,X,w,w | s | o,o,z`（`X` 在新格内第 `k+2` 位）；
  * `W=6, v=1, k=0`（**`v+2 < W`，正是 `stepA` 做不到的一般情形**）：50 步 → `z | o,X,w,w,w,w | s | o,z`；
  * `W=6, v=0, k=2`：84 步 → `z | o,o,o,X,w,w | s | o,o,o,z`；
  * 左文非空时左文逐字不动；`zMark` 后整带 = `encCellW W k`。
* **⚠ 第 7 步的接线坑（别哄）**：`slotWrite` 出口头停在**源段终止符 `z`** 上（`copyRun` 的出口），
  **不在**新格的 `x` 上。所以 `slotWrite ▸ zMark` 中间必须有一步「把游标挪到那个 `x`」；
  或者把 `x→z` 并进第 5 步 `toSlot0` 的左扫（左扫本来就要踩过 `{o,w,z,x}`，顺手改写最省）。
  两种都不削弱任何既有定理，但**第 7 步的 150–200 行估价要按「多一趟格内定向」理解**。
* **口径**：`decCfgW₂` 丢弃镜像格（设计原话），镜像的值源语义由第 7 步装配负责摆对；本块不碰 `stepB`/`tail3`。


---

## 8（续）. 施工记录 · 第 5、6 步落地（2026-11-26 下午，子代理 `pvnp-build5-6`）

文件：`PvsNP/StepNavDir.lean`（590 行，含注释与探针说明；探针 `scratch/probe_step56.lean` 90 行）。
commit：`e19f4ea`（§1 `toSlot0` + §2 `eraseSlot`）、`2ca342c`（§3 `pushSlot` + §4 `dirStepR/L` + 探针 + 本记录）。
`PvsNP.lean` / `Audit.lean` 已挂；`bash tools/gate.sh` 三项全过（构建 3284 jobs、70 条定理公理全白、文档核对过）。

### 8.5 第 5 步 `toSlot0`（§1，151 行）

* 机器 4 状态：`0` 左扫、`1` 接受、`2` 拒绝。`δ` 在 `0` 上分五支：`s` → 写 `s` + 右移 + 进接受；
  `x` → **写 `z`** + 左移；`o`/`w`/`z` → 原样 + 左移；其余（只有 `y`）→ 拒绝。
* 主定理 `toSlot0_run`：`A` 只含 `{o,w,z,x}`、`g` 同类 ⇒
  `run (|A|+3) ⟨0, A ++ o :: s :: L, g, R⟩ = ⟨1, s :: L, o, (A.map slotId).reverse ++ slotId g :: R⟩`。
  注意两处**逐字**细节：① 右文里的 `g` 也过一遍 `slotId`（机器离开脚下那格时会写回，`x` 就变 `z`）；
  ② 落点是 `s` 右边那个 `o`，**不是** `A` 里的元素。
* `toSlot0_run_state`：`|A|+3` 步之内状态恒 `0`（接 `TM.seq` / `branch` 必须的那半句）。
* **上一块的坑怎么处理（按要求并进左扫，没另开「挪游标」机）**：`slotWrite` 出口游标停在源段
  终止符 `z` 上，新格里的 `x` 在它左边；`toSlot0` 从那个 `z` 起往左扫，路过新格时把 `x` 写成 `z`，
  于是「挪游标」和「`x → z`」和「回槽位」三件事一台机一次做完。**没有**削弱 `zMark`，
  `zMark` 那台仍在（`dir = 1` 的收尾还能单用）。
* `#eval` 实测（`scratch/probe_step56.lean` §1，真跑，不是推）：
  * `A = []`：`w z s ⟨o⟩ o w s o z` → 3 步后 `w z s ⟨o⟩ o w s o z`（头就是那格第一个 `o`）；
  * `A = [w,x]`：`w z s o x w ⟨o⟩ w s o z` → `w z s ⟨o⟩ **z w** o w s o z`（`x → z`，且落在 `o` 上）；
  * `A = [z,o,w,x,o,x]`（两个 `x`）：→ `s ⟨o⟩ z o z w o z w o z`（右文 = `(A.map slotId).reverse ++ slotId g :: R` 逐字）；
  * 走 `|A|+2` 步时仍停在 `⟨s⟩`（状态 0）⇒ 步数确实是 `|A|+3`。

### 8.6 第 6 步：`dirStepR` / `dirStepL`（§2–§4，383 行）

* `dirStepR_run`：`moveRight_run` 的**正序**写法（出口左文写成 `o^(u+1) w^npad z :: L`，与 `dirStepL` 出口同形），
  `dirStepR_run_state` 直接引 `StepBSafety.moveLeft_run_state`/`PhaseSafe.moveRight_run_state`（原文已有）。
* `eraseSlot`（`Fin 5`，`2v+5` 步）：`o^(v+1) s :: L` 且头在 `x` 上 → `w^(v+1) s :: L`，
  头回 `x`，**右文一个符号不动**（比 `eraseCell` 少一个 `pad` 参数）。
* `pushSlot`（`Fin 6`，`4(v+1)+2` 步）：`w^(v+1) s :: L` 且头在 `x` → `s :: L` 且头在 `x`，
  右边积出 `w^(v+1)`（`copyRun` 要的「空格全在游标右边」）。
* `dirStepL = moveLeft.seq (eraseSlot.seq pushSlot)`，`dirStepL_run` 用 `seq_round` 串三段，
  步数 `dirStepLsteps npad u v`。出口形状（`#eval` 逐字核，npad=1,u=1,v=1，24 步）：
  `o z s ⟨x⟩ w w w o o z o o z w s o`，状态 `inr (inr 1)`。
* **§5 断言：验不过（机器级理由，别哄）**。§5 说 `moveLeft` 出口右文能当「无 `z`」扫的入口。
  `#eval` 真跑（npad=1,u=1）：`moveLeft` 出口 = `s o o ⟨x⟩ w o o z o o z w`，右文第一段是
  **本格填充 `w`**、再才是下一格的一元段 `o o z`，**不是** `o` 打头的一元段；`w` 打头的串喂不进
  任何「删 `o`」扫（第一个符号就不对）。同时左文末尾 `o o s` 才是「`o`-run + `s` 边界」的形状。
  ⇒ 两个扫只能作用在**左文**、边界取 `s`（`dir=0` 时游标正站在新头格的终止符位上，那个 `z`
  已经被 `moveLeft` 吃成 `x`，剩下能当边界的只有前地标/分隔符 `s`）。本块就是这么写的，
  `dirStepL_run` 已机器级验过，**不需要**退回镜像 `copyRun` 方案（也就没多那 +140 行）。
* 代价（老实说）：设计估 100–140，实际 383。超的原因不是断言错，是三条：
  ① 两台「无 `z`」扫各要一台机 + `run` + **前缀安全**（`seq_round` 必须），安全证明占一半；
  ② `dirStepL` 是三段 `seq`，步数/交接要显式记账；
  ③ `pushSlot` 的安全证明要按 `4j + r` 拆相位。若后面嫌重，可以只留 `_run` 不留 `_run_state`
  （但那样第 7 步就没法用 `seq_round` 接）。
* 口径未变：`stepA` 的 `v+2 ≤ W` 前提一条没动，`slotWrite` / `zMark` 一条没动。
* **`readDir.branch dirStepR dirStepL` 接不上（机器级理由，第 7 步别踩）**：`ReadDir.readDir_run_right/_left`
  的出口头停在**表区 `dir` 段的终止符 `z`** 上，而 `moveRight` / `dirStepL` 的入口要求头压格区的 `x`。
  所以「读 `dir` → 按方向走」之间**还需要一台表区→格区的导航机**（缺件 D 的另一半，本块没造）。
  `ReadDir.readDir_branch_accept` / `_reject` 那两条只能说明「分支状态怎么换」，换不了带子形状；
  硬写 `dirStep = readDir.branch …` 会得到一条**证不出来**的 `_run`，本块没有伪造它。

### 8.7 判据

`#print axioms`：`toSlot0_run` / `toSlot0_run_state` / `eraseSlot_run` / `eraseSlot_run_state` /
`pushSlot_run` / `pushSlot_run_state` / `dirStepR_run` / `dirStepL_run` 全部只
`[propext, Classical.choice, Quot.sound]`（多数连 `Classical.choice` 都没有）。零 `sorry`。

---

## 9. 第 7 步（`oneStep_run`）施工记录：两个阻塞怎么解的（2026-11-26 18:0x–19:1x）

### 9.1 阻塞 A：表区 → 格区的导航机（结论：**`oneStep` 路径上不需要**）

`§8.6` 那条警告（`readDir` 出口头停在表区 `dir` 段的 `z` 上，接不上 `dirStep`）**成立**，
但它属于**分支/索引阶段**（T9 的 `readDir ▸ dirStep`）。第 7 步的 `oneStep` 路径是

```
stepA(1–6) ▸ [导航] ▸ 写槽 ▸ 回槽
```

**里面没有 `readDir`** —— `stepA` 自己已经跑完了 `readState ▸ phaseFindHead ▸ moveRight ▸
eraseCell ▸ pushx ▸ copyRun` 六段，出口整带留在**格区**（`stepAOut`），根本不去表区。
`#eval` 实测（`scratch/probe_e2e_step7.lean`，`W=4,q=1,k=1,a=2,v=1,A=[(1,false)],L=[s]`）：

```
stepAIn 入口右带  = o z w s o o z w o o o x o o z w s o o z
stepA 出口        = left "oosw xooz ooow z oos w z xx s"   head z   right ""   state=accept
```

即出口是 `... | x^(q+1) z w^fill | ...`（`x,x,s` 收尾 = `q+1` 个 `x` 再是 `L` 前的地标 `s`），
头压在**源段终止符 `z`** 上、在整带**最右**；而写槽/回槽要的头在格区**最左**。
⇒ 需要的不是「表区→格区」那一台，而是**格区内部的两次导航**：

1. `toMark3`：左走数 **3 个 `s`**，停在第三个（= `L` 头的地标）上。格内编码一律不含 `s`，
   所以「数三个」是**形状可判**的、与 `P`(=左文) 内容无关；第三个 `s` 用 `Dir.stay` 接受，
   头正落在它上面（否则 `P=[]` 时继续左走会撞 blank 不终止）。
2. `slotNavX`：写槽完毕头停在源段终止符 `z`，新格在左边，左走到那个 `x` 为止。

**不引入 `y` 地标**：插 `y` 会把入口改成 `L' = y :: P`，`cfgW₂In` 的逐字形状（`L := s :: L'`）
就对不上了；数 `s` 版本入口保持 `L' = P` 不变。

### 9.2 阻塞 B：第 0 格被两方争用（选 **(c)**：同宽反涂 + `s` 边界写槽）

**根因（代码坐实，不只是 `toSlot0` 的问题）**：`StepErase.eraseCell` 在状态 1 **只吃 `o`**
（`o → w`）并要求撞 `z`；`stepA` 涂过的格是 `x^(q+1) z w^fill`，第一个符号是 `x`
⇒ **进不去**，直接 `reject`。所以只改 `toSlot0` 的边界条件不够，方案 (a) 单独不成立。

选 (c) = 两台小机器，工具链**只实例化既有定理**：

* `rearm`（`Fin 4`，**约 40 行**）：在地标 `s` 上右移一格，把 `x^(q+1) z w^fill`
  **就地、同宽**改写成 `o^(q+1) x w^fill`（`x → o` 一路右移，最后把那个 `z` 写成 `x`）。
  这正好是 `eraseSlot` 的入口形状，宽度守恒（不搬符号 ⇒ 不用右移插入机）。
* `slotWriteS` = `eraseSlot.seq (pushSlot.seq StepWrite.copyRun)`：三段**原样实例化**，
  唯一区别是**边界取 `s`**（第 0 格左边的地标就是 `s`，格内不含 `s`），而 `Carry.copyRun_slot`
  的 `L` 是全称量化的（不要求 `z :: L`）⇒ 不需要新机器、不需要改 `slotWrite`。

**没削弱任何既有定理**：`stepA` / `toSlot0` / `slotWrite` / `zMark` / `eraseSlot` / `pushSlot`
的陈述一条没动，全是实例化 + 组合。

### 9.3 本块新增（`PvsNP/StepOneStep.lean`，零 `sorry`）

| 机器 | 行数 | 出口 |
|---|---|---|
| `toMark3`（`Fin 5`） | ~120 | `run (|X1|+|X2'|+|X3'|+6) ⟨0, X1 ++ s :: (a2 :: X2' ++ s :: b2 :: X3' ++ s :: P), g, R⟩ = ⟨3, P, s, …⟩` |
| `rearm`（`Fin 4`） | ~90 | `run (m+3) ⟨0, P, s, x^(m+1) z :: R⟩ = ⟨2, o^(m+1) ++ s :: P, x, R⟩` |
| `slotWriteS`（`Fin 5 ⊕ (Fin 6 ⊕ Fin 10)`） | ~80 | `run (2v+5 + 1 + (4(v+1)+2 + 1 + csteps k (W-1))) ⟨inl 0, o^(v+1) ++ s :: L, x, w^(W-v-2) ++ s :: encU k ++ R⟩ = ⟨inr (inr 8), slotOut k (W-1) (s :: L), z, R⟩` |
| `slotNavX`（`Fin 3`） | ~80 | `run (|K|+2) ⟨0, K ++ x :: A, g, R⟩ = ⟨1, A, x, K.reverse ++ g :: R⟩`（`K` 不含 `x`） |

每台都带 `_run_state`（前缀不停机），`seq_round` 直接可用。`#print axioms` 全部
`[propext, Quot.sound]`（`slotWriteS_run_aux` 另含 `Classical.choice`）。

### 9.4 端到端 `#eval` 复核（`scratch/probe_e2e_step7.lean`）

`oneStep = stepA.seq (toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0))))`，
基线实例真跑：

```
入口 (stepAIn)         右带 = o z w s o o z w o o o x o o z w s o o z
stepA 出口             left=oosw xooz ooow z oos w z xx s        head z
整趟 oneStep 出口      left="s"   head=o   right=ozw s oozw oooz ooxw s ooz   state=accept
                       且 run 400 = run 401（已停）
```

出口右带逐字解码 = `encCellW 4 1 ++ s :: encCellW 4 1 ++ encCellW 4 2 ++ encHeadW 4 1
++ s :: encU 1`，配 `left = s :: []`、`head = o`：

```
= cfgW₂In W q' k [(a,true)] P (s :: encU k)     （q'=1, k=1, a=2, P=[]）
```

即**逐字**等于 `phase12_run_cfg` 的入口（`cfgW₂In_readState` 是 `rfl`）。
这与 `§2` 的编码口径、`§0` 的「状态槽钉第 0 格」结论一致。

### 9.5 还差什么（下一步接手点）

* `oneStep_run` 的**细化证明**（把 9.4 的 `#eval` 变成定理）：五处 `seq_round` 交接 +
  三段区间拆分（`toMark3` 的 `X1/X2'/X3'` 实例化要 `W-k-2 ≥ 1`、`W-q-2 = 0` 与 `> 0` 两种情况）
  + `slotWriteS` 的 `pad = W-1` 记账。步数写成
  `stepAsteps W q k a v A + 1 + (toMark3steps + 1 + (m+3) + 1 + swsSteps v k W + 1 + (|K|+2) + 1 + (q'+3))`。
* 结构性发现（T9 要记）：`stepA` **消耗** trailer 格（`A ++ (a,true)::(v,false)::[]`
  → `A ++ (a,false)::(g',true)::[]`），下一轮 `stepA` 入口需要多一格 ⇒ 循环对 `phase12`
  形状闭合、对 `stepA` 不闭合，T9 必须补 padding/备用（零）格。
