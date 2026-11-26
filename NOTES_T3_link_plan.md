# NOTES_T3_link_plan — 查表命中 → `stepB` 之间那段：三端实测 + 缺口账

日期：2026-11-26 12:3x · 工作副本 `/tmp/pvnp_link_a`，分支 `link_261126`，HEAD `6b26cc1`
（`StepB` 已合并）。下面**每一行形状都是 `#eval` 真跑出来的**（探针 `scratch/Link7_probe.lean`），
不是读代码推的。数字一律指回定理名。

探针里 `showTape` 打印的是 `left`（近端在前）`⟨head⟩` `right` 三段，`o2` = `oo`、`w3` = `www`。

---

## 1. 8c 命中出口（`RoundFinal.round_full_run_hit_nohM`）

`#eval`（γ=1, q1=1, L=[], Rest=[]）：

```
zo2zo2zo2 ⟨o⟩
```

`#eval`（γ=1, q1=1, L=[w], Rest=[w,z]）：

```
zo2zo2zo2w ⟨o⟩ wz
```

逐字（定理原文，`k` 不起作用）：

```
⟨Sum.inr (Sum.inl (Sum.inr (1 : ℕ))),
 z :: (o^(q1+1) ++ (z :: (o^(γ+1) ++ z :: (o^(γ+1) ++ L)))),
 o,  Rest⟩
```

即**物理带**（左→右）`L  o^(γ+1) z  o^(γ+1) z  o^(q1+1) z  [o]  Rest`：
头压在一个 `o` 上，它**左边紧挨 `z`**、右边就是 `Rest`（五段表的残余）；
三段（`o^(γ+1) z`、`o^(γ+1) z`、`o^(q1+1) z`）在头**后面**（左），顺序是「先远后近」。

## 2. `bridge3`（`GapBridge3.bridge3_run`）

`#eval`（P=6, k1=k2=k3=0, A=[], L=[], R=[]，`155` 步）：

```
入口  ⟨x⟩ w6tozozoz
出口  sososo ⟨x⟩ zozozoz     状态 Sum.inr 8
```

逐字（定理原文）：

```
入口 ⟨inl(inl(inl(inl 0))), L, x,
      w^P ++ A ++ t :: (o^(k₁+1) ++ z :: (o^(k₂+1) ++ z :: (o^(k₃+1) ++ z :: R)))⟩
出口 ⟨Sum.inr 8,
      s :: (o^(k₃+1) ++ (s :: (o^(k₂+1) ++ (s :: (o^(k₁+1) ++ L))))), x,
      w^(P-k₁-k₂-k₃-6) ++ A ++ z :: (o^(k₁+1) ++ z :: o^(k₂+1)) ++ z ::
        (o^(k₃+1) ++ z :: R)⟩
```

要点（物理带）：入口是 `[x] w^P A t o^(k₁+1) z o^(k₂+1) z o^(k₃+1) z R`；
出口是 `L o^(k₁+1) s o^(k₂+1) s o^(k₃+1) s [x] z o^(k₁+1) z o^(k₂+1) z o^(k₃+1) z R`。
即**三段被抄成 `s` 分隔的一元段搁在左边**，源段原样留在右边（抄写不改源），头回到游标 `x`。

## 3. `stepB`（`StepB.stepBIn / stepBOut / stepB_run`）

`#eval`（k=1, pad1=3, k1=k2=k3=0, npad=1, u=0, pad2=3, kk=0, L=[w], R=[]，`124` 步）：

```
入口  sw ⟨y⟩ yzw3sozw3sozw3sozwozw3soz
出口  sw2xo2wzosw2xo2sw2xo2sw2xo3sw ⟨o⟩ z     状态 Sum.inr 1
```

逐字见 `StepB.stepBIn` / `StepB.stepBOut`（本文件不重抄，免得抄错）。

要点（物理带）：

* 入口 `s L [y] y^k z  w^pad1 s o^(k₁+1) z  w^pad1 s o^(k₂+1) z  w^pad1 s o^(k₃+1) z
  w^npad o^(u+1) z  w^pad2 s o^(kk+1) z R`（头压在 `y` 上，`y` 是「源段还源」的标记）；
* 出口 头回到锚点 `s` **右边一格**（`o`），左文是 `slotOut` 三摞（每摞带 `x` 标记 + `w` 填充）。

## 4. 三方比对表

| | 头压 | 左文（近端→远） | 右文 | 三段在哪 |
|---|---|---|---|---|
| 8c 命中出口 | `o`（紧左是 `z`） | `z o^(q1+1) z o^(γ+1) z o^(γ+1) L` | `Rest` | 左，`z` 分隔 |
| bridge3 入口 | `x` | 任意 `L` | `w^P ++ A ++ t :: encU k₁ ++ encU k₂ ++ encU k₃ ++ R` | 右，紧贴 `t` |
| bridge3 出口 | `x` | `s o^(k₃+1) s o^(k₂+1) s o^(k₁+1) L` | 表残余（源段原样） | 左，`s` 分隔 |
| stepB 入口 | `y` | `s :: L` | `y^k z w^pad1 s encU k₁ w^pad1 s encU k₂ w^pad1 s encU k₃ …` | 右，`w^pad1 s` 分隔 |
| stepB 出口 | `o` | `s w^(pad2-kk-1) x o^(kk+1) … slotOut 三摞` | `o^kk z :: R` | 左，`slotOut`（`x`+`w`）形 |

**逐对判定**

| 相邻对 | 判定 | 依据（实测） |
|---|---|---|
| 8c 命中出口 → bridge3 入口 | 🟡 **可接，但需要「往左走 + 补写游标」的适配机** | 头位置：一个在表**右端**、一个在表**左端**；标记：`o` vs `x`；还要有一个 `t` 紧贴第一段。三段的**物理排布本身是兼容的**（8c 出口左文读成物理序恰好是 `o^(γ+1) z o^(γ+1) z o^(q1+1) z` = `encU γ ++ encU γ ++ encU q1`），所以适配机只需「左走固定步数 + 在落点写 `x`」，见 §5。 |
| bridge3 出口 → stepB 入口 | 🔴 **接不上** | 不是同一阶段：`bridge3` 已经**做了** stepB 阶段 8（`carry3`）的活（把三段抄进格区）。stepB 入口要的是「三段还在右边、`w^pad1 s` 分隔、头压 `y`」——那是阶段 7 的入口。桥的出口里三段在左边、右边是表残余，两者差一整块数据搬移方向。 |
| bridge3 出口 → stepB 阶段 9（`sB4` 入口） | 🟡 左文已接（缺件 E 消解）/ 🔴 右文**已被否证**（缺件 F，机器级定理） | 左：实测 `moveRight`/`copyRun` 左文参数任意、`backToSep` 只认 `copyRun` 自造的 `s` ⇒ 三摞形状无关，`tail3_run` 证明（§7 14:2x）。右：**不是「差一格」**——`b3Right_ne_tail9` 证明两者永不相等（`A=[]`，全参数），`b3RightNoZ_ne_tail9` 证明删掉那个多余的 `z` 后**仍**不相等，见 §7 15:0x。 |
| bridge3 出口 → stepB 出口 | 🔴 **接不上** | stepB 出口左文 `s w^(pad2-kk-1) x o^(kk+1) …`，bridge3 出口左文 `s o^(k₃+1) …`：要往 `s` 与 `o` 串之间**插入** `w^.. x`，TM 不能插入。 |

## 5. 适配机设计（8c 命中出口 → bridge3 入口）：`walkX`

**输入形状**（= `round_full_run_hit_nohM` 的出口，`L` 取 `t :: w^P ++ c :: W` 这个实例）：

```
⟨inr(inl(inr 1)), z :: o^(q1+1) ++ z :: o^(γ+1) ++ z :: o^(γ+1) ++ (t :: w^P ++ c :: W),
  o, Rest⟩
```

**输出形状**（= `bridge3` 的入口，`k₁=γ, k₂=γ, k₃=q1, A=[], L'=W, R'=o::Rest`）：

```
⟨inl(inl(inl(inl 0))), W, x, w^P ++ t :: encU γ ++ encU γ ++ encU q1 ++ (o :: Rest)⟩
```

**做法**：把 `A' := z :: o^(q1+1) ++ z :: o^(γ+1) ++ z :: o^(γ+1) ++ t :: w^P` 整个当成「要左走的块」，
左走 `|A'| = q1+2γ+P+6` 格，落点那格（`c`）改写成 `x`，再交接给 `bridge3`。
`|A'|+1` 步。左走用的机器状态是计数（`ℕ`），一步一格。

**为什么成立**（关键恒等式，`List.reverse` 就算）：

```
A'.reverse = w^P ++ t :: encU γ ++ encU γ ++ encU q1
```

所以落点右文逐字对上 `bridge3` 入口的 `w^P ++ A ++ t :: encU k₁ ++ …`。**没有偷假设**：
`L` 在 `round_full_run_hit_nohM` 里是全称量化的，取 `t :: w^P ++ c :: W` 是**代入**，
不是削弱；`P` 的下界（`γ+3 ≤ P` 等，见 §6 表）是 `bridge3` 自己的前提，必须照抄。

## 6. 缺口清单

| 缺口 | 卡在哪 | 为什么贵 | 预估 |
|---|---|---|---|
| **缺件 E：格区布局二 → 布局一（`s o^k` → `slotOut`）** | `bridge3` 出口左文 vs `stepB` 阶段 9 入口左文 | ~~要把 `o^(k+1) s` 改成 `o^(k+1) x w^(pad-k-1) s`，每摞都要额外两个格，而 TM 不能插入格~~ **2026-11-26 14:2x 已消解：这三摞对阶段 9–11 是死重，`slotOut` 形非必要，见 §7 与该日条目（`PvsNP/StepBFree.lean` 的 `tail3_run`）** | 0（原来是估 150–250） |
| **缺件 F：写状态的第二种 `copyRun`** | `bridge3` 出口右文是表残余，没有目标格 | **2026-11-26 15:0x 已验伪（属 (c) 类）**：`PvsNP/StepBGapF.lean` 的 `b3Right_ne_tail9`（`A=[]`、`npad u pad2 kk R'` 全称）证明出口右文**永不**是 `tail9`；`b3RightNoZ_ne_tail9` 证明「把那个多出来的 `z` 删掉」也**仍不**相等 ⇒ 差的不是一格，是**整个目标格** `w^pad2 s`（外加其后 `encU kk` 源格），而表残余必须保留（TM 不能插入）。两条出路都不便宜：造格机 / 按 `bridge3` 布局直接写（或往左写，同下行镜像）。见 §7 15:0x。 | 250–320 行（没做） |
| 缺件 D（老账）：表区 → 格区导航 | `carry3` 要三段摆在「`w^pad s` 分隔」的格区右边 | 真实表布局是 `w^G` 缝、无 `s`；要把三段围着 `w^pad s` 重排。 | 已在 `NOTES_T3_stepB_plan.md` §3/§5 记着 |
| 左分支（`dir = 0`） | `copyRun` 的镜像机 | **判定：真缺口，但当前仓库零消费者**。已有：`StepMove.moveLeft` + `moveLeft_run` + `StepBSafe.moveLeft_run_state`；`ReadDir.readDir_branch_accept` / `readDir_branch_reject` 给出 `readDir.branch moveRight moveLeft` 的两条接线。没有：任何 `moveLeft ▸ copyRun` 之类的消费者（`grep` 无命中），`stepB`/`tail3` 都硬接 `moveRight`（`dir = 1` 那支）。实测（`scratch/probe_gapF.lean`）：`moveLeft` 出口右文 = `w^npad o^(u+1) z :: R`，**不是** `copyRun` 入口（`w^pad s :: …`，实测 `isCopyRunEntry` 判 `false`）⇒ 左移后不能直接喂 `copyRun`。要不要镜像取决于缺件 D 的最终格区布局（状态槽固定在格区起点、还是贴着新头），现在还没设计，**不要硬写**。 | 260–320 行（若需要） |

> **口径补充（别哄）**：本文件的适配机**不造** `t`，也不造 `w^P`——它假定格区左边已经是
> `t :: w^P`（`t` 是 `bridge3` 的游标）。造这两样的机器仍然**不存在**（就是缺件 D 的另一半）。
> **变体（没做）**：让适配机自己写 `t`（走 `q1+2γ+6` 格落笔）再写 `P` 个 `w`，最后写 `x`；
> 代价是要假定那 `P+1` 格是**草稿区、内容可被覆盖**（当前形状假定它们是 `w`，更弱也更安全）。

**结论**：`8c 命中 → bridge3 入口` 这一段**能接**（本文件的 `link_run`）；
`bridge3 出口 → stepB 入口/阶段 9` **接不上**，中间是缺件 E/F（数据重排 + 造目标格），
不是「差一个标记」那种便宜活。所以本文件证的是「命中 → 三段抄进格区（阶段 8 完成）」，
不是「命中 → stepB 出口」。

---

## 7. 进度（逐条追加）

- 12:4x 三端 `#eval` 实测完成（`scratch/Link7_probe.lean`），比对表 + 判定见 §4；下一步：写 `walkX` 适配机。
- 13:0x `PvsNP/Link7.lean` 落地并绿（commit `852eb80`，后并入全量构建）：`walkX`（左走计数 + 落点写 `x`）/
  `walkX_step_left` / `walkX_step_write` / `walkX_step_state` / `walkX_state_iter` / `walkX_run` /
  `walkX_safe`；块 `blk`（`blk_rev` / `blk_len`）；`b3_run`（`bridge3_run_safe` 代入）；主定理
  `link_run_aux` / `link_run` / `link_run_safe` / `link_run_from_hit`。零 sorry，
  `#print axioms link_run` = `[propext, Classical.choice, Quot.sound]`。
- 13:0x `bash tools/gate.sh` 三项全过：**3278 jobs** / **49 条定理**公理全白名单 / 153 files 文档核对 OK。
- 13:0x 实测（`scratch/Link7_probe.lean` + 临时探针）：`blk 0 0 9` 长 16；`b3steps 0 0 9 = 203`；
  `linksteps 0 0 9 = 222`（`decide` 全程真跑核对通过，出口
  `sososo ⟨x⟩ w3zozozozow`，状态 `inr(inr 8)` = `link.accept`）。`linksteps 1 2 12 = 405`。
- 下一步（**没做，缺口**）：bridge3 出口 → stepB 入口/阶段 9 = 缺件 E（格区布局二 → 布局一）+ 缺件 F
  （写状态的第二种 `copyRun`），见 §6；另：8c 出口态 → `link.start` 的「状态嵌入组合子」也是老账。
- **2026-11-26 14:2x｜缺件 E 消解（不是「造机」，是「不需要」）**。路线选择：**路线 3 的更便宜变体**——
  不改 `bridge3`、不改 `stepB` 任何既有陈述，只**新写一台把携带左文留成变量的尾机**；
  理由：`#eval` 实测（`scratch/probe_slotfree.lean`）证明 `moveRight` / `copyRun` 的左文参数本来就是任意的、
  `backToSep` 只认 `copyRun` 自己新造的那个 `s`，所以三摞是 `slotOut` 形还是 `s o^k` 形对这三台机**毫无影响**；
  路线 1（原地重排）要 O(带长) 的移位、路线 2（改 `bridge3` 出口）要动 `pullSeg` 的写格逻辑，两者都比「不造」贵。
  交付：新文件 `PvsNP/StepBFree.lean`（+`PvsNP.lean` 一行 import、`Audit.lean` 四条）——
  `tail3`（= `moveRight ▸ copyRun ▸ backToSep`）/ `tail3steps` / `tail3_start` / `tail3_accept` / `tail3_reject` /
  **`tail3_run`**（左文 `L0` 全称量化）/ **`b3Triple`**（`bridge3` 出口那三摞，`s` 分隔、无 `x`/无 `w`）/
  **`tail3_run_b3`** / **`tail3_run_b3_safe`** / **`tail3_run_slotOut`**（`L0` 取回 `slotOut` 三摞时与 `stepBOut`
  出口字段**逐字相同**——证明这是同一个机器的精确推广，不是换机）。零 sorry，
  `#print axioms tail3_run` = `[propext, Classical.choice, Quot.sound]`。
  `#eval` 实测（`scratch/probe_gapE_e2e.lean`，P=7、k₁=k₂=k₃=0）：`bridge3` 真跑 **171 步**，出口
  `sososo ⟨x⟩ wzozozoz`、左文 `== b3Triple 0 0 0 []` 为 `true`、状态 `8`；把这条真实左文喂 `tail3`（`npad=1,u=0,pad2=3,kk=0`，
  **34 步**）落点 `sw2xo2wzsososo ⟨o⟩ z`、状态 `1`，与 `tail3_run_b3` 逐字对上；另用一条完全不像 `slotOut` 的
  左文 `[o,o,s,w,x,s]` 真跑，出口同样逐字符合（`L0` 任意）。`bash tools/gate.sh` 三项全过：**3279 jobs** /
  **53 条定理**公理全白名单 / **154 files** 文档核对 OK。commit `f01105a`。
  ⚠️ **剩下的不是 E 而是 F**：`bridge3` 出口**右文**是表残余（`w^.. A' z o^.. z o^.. z o^.. z R`），
  阶段 9 要的右文是 `w^npad o^(u+1) z :: w^pad2 s :: encU kk :: R`（多一个 `z`、且没有目标格）——
  所以「命中 → `stepB` 出口」还差**缺件 F**（造目标格 / 第二种 `copyRun`），与左文无关。
  另：`slotOut` 的 `x`/`w` 填充在本仓库内**没有任何下游读机**需要（三摞在阶段 9–11 里纯属被搬运），
  若将来有「读回槽位」的机，才需要那套标记；这一点本文件不给结论，只标口径。
- **2026-11-26 15:0x｜缺件 F 验伪：属实且属 (c) 类（不是「差一格」）**。路线：照上一块的做法先证「接不上」再谈造机。
  交付：新文件 `PvsNP/StepBGapF.lean`（+`PvsNP.lean` 一行 import、`Audit.lean` 两条）——
  `takeRun`（同符号前缀解包器）/ `takeRun_rep_prefix` / `takeRun_of_head_ne` / `takeRun_o_rep_w_s`；
  `b3Right`（`bridge3_run_safe` 出口右文逐字）/ `b3Rest` / `b3RightNoZ`（假想：删掉那个 `z`）/ `tail9Rest`；
  `tail3_entry_right`（`tail3_run` 入口右文 = `tail9`，rfl）；
  **`b3Right_ne_tail9`**：`b3Right P k1 k2 k3 [] R ≠ tail9 npad u pad2 kk R'`（全部参数全称量化）；
  **`b3RightNoZ_ne_tail9`**：删掉那个 `z` 之后**仍**不相等。零 sorry，两条定理 `#print axioms` = `[propext, Quot.sound]`。
  `#eval` 实测（`scratch/probe_gapF.lean`）：`bridge3` 真跑 **171 步**（P=7、k 全 0、A=[]），出口右文 `wzozozoz`；
  `b3Right 7 0 0 0 [] []` 与真实右文 `decide` 逐格相等（`true`）；`tail9 1 0 3 0 []` = `wozw3soz`；
  逐段解包：剥 `w` 后 `bridge3` 剩 `zozozoz`（首符号 `z`）、`tail9` 剩 `ozw3soz`（首符号 `o`）⇒ 第一段就岔；
  删掉 `z` 后（`w^m o^k1+1 z …`）两边剥 `w` 剥 `o` 都能对上，但再剥 `o`：左边 `k₂+1 ≥ 1` 个 `o`、右边 `w^pad2 s` 0 个 ⇒ 仍岔。
  `bash tools/gate.sh` 三项全过：**3280 jobs** / **55 条定理**公理全白名单 / **155 files** 文档核对 OK。commit `e25602e`。
  **结论**：缺件 F 不是「口径没写清」（否证 (a)），也不是「差一个标记/一格」（否证 (b)）；要补得造/写目标格，
  估价 250–320 行 > 本块预算，按约定**停下汇报**，不硬改既有定理。
- **2026-11-26 15:0x｜左分支（`dir = 0`）判定：真缺口，当前零消费者，先不写**。
  已有零件：`StepMove.moveLeft` / `moveLeft_run`（`u+npad+3` 步）、`StepBSafe.moveLeft_run_state`；
  接线：`ReadDir.readDir_branch_accept` / `readDir_branch_reject`（`readDir.branch moveRight moveLeft` 的两支）。
  缺的：左移方向的「写状态」机（`copyRun` 镜像）。证据（不是读代码推的）：
  ① `grep -rn "moveLeft.seq\|seq moveLeft\|branch moveRight" PvsNP/*.lean` 只命中 `ReadDir.lean` 的**注释**；
  ② `stepB`/`tail3` 的机器定义里只有 `moveRight`（`sB4 = sB3 ▸ moveRight`、`tail3 = moveRight ▸ copyRun ▸ backToSep`）；
  ③ `#eval`：`moveLeft` 出口右文 = `w^npad o^(u+1) z :: R`（实测 `wwooz`），`isCopyRunEntry` 判 `false`——
  即「左移之后直接喂 `copyRun`」不通（`copyRun` 入口要 `w^pad s :: …`）。
  要不要镜像取决于缺件 D 的最终格区布局（状态槽固定在格区起点、还是贴着新头）；现在没有布局，写出来只能瞎猜，
  所以本块**不做**，估价 260–320 行（= `copyRun` 的镜像：`phaseA`/`toSep`/`skipY`/`backToX`/`copy_restore` 全套反过来）。
- 下一步（真缺口，按贵→便宜排）：① 缺件 D（表区 → 格区导航）——它决定 F 与左分支的机器形状，最该先设计；
  ② 缺件 F 的写状态机（250–320 行）；③ 左分支镜像（若 D 的布局要求，260–320 行）；
  ④ 状态嵌入组合子（8c 出口态 → `link.start` 的整链总定理）。


- **2026-11-26 14:2x｜缺件 D 设计定案：状态槽 = 配置段第 0 格（固定）**。详见新文件
  `NOTES_T3_gapD_design.md`（三候选 + 打分 + 施工顺序）。要点：
  ① 仓库里是**两套格子约定**（阶段 1–6 的 `encCfgW`/`encCellsW` 均匀定宽、无分隔；阶段 8–11 的
  `slotOut` 每格带 `x`+`s`）——**F/E/左分支的缺口全从这条缝来**；
  ② 新定理 `StepBGapD.slotOut_rev`：`slotOut` 倒过来（物理序）= `X.reverse ++ encHeadW (pad+1) k ++ s :: o^(k+1)`
  ⇒ 两套约定在格子这一层**是同一个东西**（只差 `x↔z` 与那个 `s`）；
  ③ 新定理 `StepBGapD.b3Right_ne_mrEntry`：把 `copyRun` 从行尾整个拿掉、只留 `moveRight ▸ backToSep`，
  `bridge3` 出口右文**仍接不上** ⇒ 缺件 F 不是「目标格」一件家具，是**整格** ⇒ **F ⊂ D，不是独立缺口**；
  ④ 选定方案下 **F 需 0 行**（目标格 = 第 0 格自己的预留空白，源头 = 其后的「状态镜像格」，
  写 = `eraseCell▸pushx▸copyRun` 原地完成，`#eval` 真跑过）；**左分支下调到 100–140 行**
  （`copyRun` 方向无关，只有 `eraseCell`/`pushx` 两个 1 格扫要镜像）；
  ⑤ 施工 580–800 行，零破坏面（前地标 `s` 藏在各入口定理全称量化的 `L` 里）。
  本块交付 `PvsNP/StepBGapD.lean`（+`PvsNP.lean` 一行 import、`Audit.lean` 两条），零 sorry，
  `#print axioms` = `[propext, Quot.sound]`。commit `e901ffd`。

- **2026-11-26 15:4x｜缺件 D 装配第 2/3/4 步落地（commit `549ca46`）**。
  新文件 `PvsNP/StepCfgW2.lean`（189 行）+ `PvsNP/StepSlotWrite.lean`（266 行），零 sorry，
  `#print axioms` 全在 `[propext, Classical.choice, Quot.sound]`；`lake env lean` 单文件 + `lake build` + `bash tools/gate.sh` 全绿（**3283 jobs / 57 条定理公理全白名单 / 158 files 文档核对 OK**）。
  ① **第 2 步**：`encCfgW₂`/`decCfgW₂`（状态格 `|` `s` `|` 镜像格 `|` 数据格）。
  `encCfgW₂_eq` 是 **`rfl`**（镜像格 = `vs` 第 0 格）⇒ 旧的 `decCfgW_encCfgW` 原样管用，
  往返 `decCfgW₂_encCfgW₂` 15 行就完；另给 `decCfgW₂_append`（后缀无关，第 7 步的带上形状）
  和 `cfgW₂In_band`（前地标 `s` 只在左文里，编码不含它）。
  ② **第 3 步**：`slotWrite = eraseCell.seq (pushx.seq copyRun)` 抽成组合引理，
  **`stepA` 内建的 `a + 2 = W` 成功一般化成 `v + 2 ≤ W`（+ `k + 2 ≤ W - 1`）**，
  既有定理一条未改；出口物理序 `slotWrite_phys` 用 `StepBGapD.slotOut_rev` 收口。
  ③ **第 4 步**：`zMark`（`x→z` 1 步）+ `zMark_tape`（`encHeadW W k` → `encCellW W k`，同宽）。
  ④ `#eval` 真跑（`scratch/probe_step234.lean`）：`W=5,v=1,k=1` 65 步、`W=6,v=1,k=0`（`v+2<W` 的一般情形）50 步、
  `W=6,v=0,k=2` 84 步，形状与定理逐字一致。
  ⑤ **⚠ 给第 7 步留的坑**：`slotWrite` 出口头在源段 `z` 上，不在新格 `x` 上 ⇒ 第 7 步要补一趟
  「游标挪到那个 `x`」，或把 `x→z` 并进 `toSlot0` 的左扫。下一步 = 第 5 步 `toSlot0` + 第 6 步 `dirStep`。

- 15:0x（子代理 `pvnp-build5-6`，worktree `/tmp/pvnp_stepB_a`）缺件 D 装配**第 5、6 步落地**：
  `PvsNP/StepNavDir.lean`（590 行）。第 5 步 `toSlot0_run` / `toSlot0_run_state`（左扫 `{o,w,z,x}`
  停前地标 `s`，`x ↦ z` 并进扫描，`|A|+3` 步，落点 = 第 0 格第一个 `o`）；
  第 6 步 `dirStepR_run`（= `moveRight` 正序写法）/ `eraseSlot_run`（无 `z` 擦格，边界 `s`）/
  `pushSlot_run`（无 `z` 推光标，边界 `s`）/ `dirStepL_run`（`moveLeft ▸ eraseSlot ▸ pushSlot`）。
  **§5 断言验不过**（`moveLeft` 出口右文以 `w` 打头，喂不进「无 `z`」扫）⇒ 两个扫改作用在左文、
  边界取 `s`，`#eval` 逐字核过，**没**退回镜像 `copyRun`。零 sorry，八条定理公理全白名单。
  `scratch/probe_step56.lean` 真跑形状记在 `NOTES_T3_gapD_design.md` §8（续）。
  ⚠️ 留给第 7 步的坑：`stepA` 出口的 `cell 0` 被 `phase1` 涂成 `x^(q+1) z w^fill`，
  而 `toSlot0` 会把扫过的 `x` 全改成 `z` ⇒ 第 7 步装配**不能**让 `toSlot0` 的左扫覆盖
  `cell 0` 里那些标记（要么另加一台 `x → o`，要么让 `slotWrite` 在 cell 0 上重建）。
- 18:0x–19:1x（子代理 `pvnp-build7`，worktree `/tmp/pvnp_stepB_a`）**第 7 步的两个阻塞判完 + 机器落地**：
  `PvsNP/StepOneStep.lean`（§1 `toMark3` 数三个 `s` 停地标、§2 `rearm` 同宽反涂
  `x^(q+1) z w^fill → o^(q+1) x w^fill`、§3 `slotWriteS` = `eraseSlot ▸ pushSlot ▸ copyRun`
  取 `s` 边界、§4 `slotNavX` 左走到新格 `x`），每台带 `_run_state`，公理全白名单。
  **A 判：`oneStep` 路径上不需要「表区→格区」导航机**（`stepA` 出口已在格区；`readDir` 不在这一趟里，
  它属于分支阶段）；**B 判 (c)**：`rearm` + `s` 边界写槽，不动 `stepA`/`toSlot0`/`slotWrite` 的陈述。
  端到端 `#eval` 通（`scratch/probe_e2e_step7.lean`）：出口逐字 = `cfgW₂In W q' k [(a,true)] P (s :: encU k)`。
  余下：`oneStep_run` 细化本体（5 处 `seq_round` 交接）。详见 `NOTES_T3_gapD_design.md` §9。
