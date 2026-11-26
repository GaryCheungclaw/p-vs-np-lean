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
| bridge3 出口 → stepB 阶段 9（`sB4` 入口） | 🔴 **接不上** | stepB 阶段 9 要左文是 `slotOut` 三摞（`o^k s w^.. x o^k`，**带 `x` 标记和 `w` 填充**），bridge3 给的是 `s o^k s o^k s o^k`（无 `x`、无 `w`）。差的是「格区布局的第二种形态」，见 §6。 |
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
| **缺件 E：格区布局二 → 布局一（`s o^k` → `slotOut`）** | `bridge3` 出口左文 vs `stepB` 阶段 9 入口左文 | 要把 `o^(k+1) s` 改成 `o^(k+1) x w^(pad-k-1) s`，**每摞都要额外两个格**，而 TM 不能插入格；要么假设格区预留了 `w` 填充（那就得改 `bridge3` 的出口形状），要么新写一台「原地重排」机（左走 + 写 `w`/`x` 计数器）。 | 150–250 行 |
| **缺件 F：写状态的第二种 `copyRun`** | `bridge3` 出口右文是表残余，没有目标格 | 阶段 10 `copyRun` 要 `x w^pad2 s encU kk` 目标格；`bridge3` 之后带上没有这个格。要先造格（= 缺件 B/E），或者新写一台按 `bridge3` 布局写状态的机。 | 200+ 行 |
| 缺件 D（老账）：表区 → 格区导航 | `carry3` 要三段摆在「`w^pad s` 分隔」的格区右边 | 真实表布局是 `w^G` 缝、无 `s`；要把三段围着 `w^pad s` 重排。 | 已在 `NOTES_T3_stepB_plan.md` §3/§5 记着 |
| 左分支（`dir = 0`） | `copyRun` 的镜像机 | 不存在。 | 老账 |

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


