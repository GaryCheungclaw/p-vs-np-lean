# T3 · `stepB`（阶段 7→11）装配计划（2026-11-26 12:1x，子代理 `pvnp-stepB-2`）

> 规则：本文件里所有「形状」一行都是 `#eval` 真跑出来的（`scratch/probe_stepb.lean`），不是读代码推的。
> 数字一律指回定理名；注释只写形状。

## 1. `stepA` 的真实出口（`#eval`，`W=4 q=1 k=1 a=2 v=1 A=[(1,false)]`，`81` 步）

```
xxzwsoozwooozooxwsoo ⟨z⟩       状态 (inr^5 8)
```

摊开（左→右）：

```
L  x^(q+1) z w^(W-q-2)  s  encCellsW W A  o^(a+1)  z  o^(k+1) x w^(W-k-2)  s  o^(k+1)  ⟨z⟩  R6
```

与 08:5x 审计（`NOTES_T3_stepB_audit.md` §1）逐字一致：头在 `z` 上、整条带**无 `y`**。
⇒ 阶段 7 接不上（`restore` 要头压在 `y` 上）；阶段 8c 接不上（要头压在 `o` 上）；
阶段 11 能接（`StepAJoin.stepAback`，`#eval` 出口 `oozwws ⟨…⟩` 与定理一致）。

## 2. 逐段实测形状（全部 `#eval`）

记号：`encU v = o^(v+1) z`；`slotOut k pad X = o^(k+1) :: s :: w^(pad-(k+1)) :: x :: o^(k+1) :: X`；
`↑` = 该段在 `seq` 里的状态层数。

| 段 | 定理 | 入口逐字 | 出口逐字 | 步数 | 实测（小参数） |
|---|---|---|---|---|---|
| 7 还源 | `StepWrite.restore_run` | `⟨0, L, y, y^k z :: R⟩` | `⟨1, o^(k+1) :: L, z, R⟩` | `k+2` | `k=1,L=[s,w]`：`ws ⟨y⟩ yzo` → `wsoo ⟨z⟩ o` ✓ |
| 适配 **a** | `Carry.markX_run` | `⟨0, L, z, R⟩` | `⟨1, L, x, R⟩` | `1` | `ws ⟨z⟩ oz` → `ws ⟨x⟩ oz` ✓ |
| 8 搬运 | `Carry.carry3_run` | `⟨0, L, x, w^pad s :: encU k₁ ++ (w^pad s :: encU k₂ ++ (w^pad s :: encU k₃ ++ R))⟩` | `⟨8, slotOut k₃ pad (slotOut k₂ pad (slotOut k₁ pad L)), z, R⟩` | `carry3steps pad k₁ k₂ k₃` | `pad=3,(0,1,0)`：`s ⟨x⟩ wwws…` → `soxwwsoooxwsoooxwwso ⟨z⟩ oozwwsooz` ✓ |
| 适配 **b** | `Carry.markX_run` | 同上出口作入口（头 `z`） | `⟨1, 同左, x, 同右⟩` | `1` | 同上 ✓ |
| 9 移头（右） | `StepMove.moveRight_run` | `⟨0, L, x, w^npad ++ o^(u+1) ++ z :: R⟩` | `⟨2, (w^npad ++ o^(u+1)).reverse ++ z :: L, x, R⟩` | `npad+u+3` | `(2,1)`：`s ⟨x⟩ wwooz…` → `szwwoo ⟨x⟩ wwwsooz` ✓ |
| 10 写状态 | `Carry.copyRun_slot`（= `StepWrite.copyRun_run`） | `⟨0, L, x, w^pad ++ s :: encU k ++ R⟩` | `⟨8, slotOut k pad L, z, R⟩` | `csteps k pad` | `k=1,pad=3,L=[s,o,o]`：→ `oosooxwsoo ⟨z⟩` ✓ |
| 11 回锚点 | `StepBack.backToSep_run` | `⟨0, A'' ++ b :: s :: L, g, R⟩`（`A''`、`b`、`g` 均不含 `s`） | `⟨1, s :: L, b, A''.reverse ++ g :: R⟩` | `|A''|+3` | `[o,o,o,s,w,x], z` → `xws ⟨o⟩ oozo` ✓ |

## 3. 能不能直连（逐对判定）

| 相邻对 | 判定 | 依据 |
|---|---|---|
| 7 → 适配 a | ✅ 直连 | 7 的出口头在 `z`，正是 `markX` 的入口 |
| a → 8 | ✅ 直连 | `markX` 出口头在 `x`、右文原样 = `carry3` 入口（`carry3In` 左文任意） |
| 8 → 适配 b | ✅ 直连 | `carry3` 出口头在 `z` |
| b → 9 | ✅ 直连 | 头 `x`，右文 = 调用方给的 `w^npad ++ o^(u+1) ++ z :: R` |
| 9 → 10 | ✅ 直连 | 9 的出口头 `x`、右文 = `R`；让 `R = w^pad ++ s :: encU k ++ R'` 即可 |
| 10 → 11 | ✅ 直连 | 10 的出口左文 = `o^(k+1) :: s :: …` ⇒ `A''=o^k`、`b=o`（`o ≠ s`） |
| **stepA → 7** | ❌ | 出口无 `y`（`StepAJoin` 的 `decide` 否证） |
| **8c（`hitDir`）→ 9** | ❌ | `hitDir` 出口头在 `dir` 段的 `z`，左文是「表项的镜像」；9 的入口要格区布局。**缺件 D 的导航机仍不存在** |
| **11 → 外层** | ✅ | 出口 = `⟨1, s :: L', b, …⟩`，与 `StepAJoin`/`RestoreBack` 同形 |

结论：**7 → 适配a → 8(搬运) → 适配b → 9 → 10 → 11 是一条形状逐字可接的链**；
接不上的只有「stepA → 7」（方向不同）和「8c 查表 → 9」（缺导航），这两处不在本链里。

## 4. `stepB` 的装配（7 台机、6 次交接）

```
stepB := restore ▸ markX ▸ carry3 ▸ markX ▸ moveRight ▸ copyRun ▸ backToSep
        (7)      (适配a)  (8 搬运)  (适配b)  (9)         (10)       (11)
```

各中间机：`sB1 = restore ▸ markX`、`sB2 = sB1 ▸ carry3`、`sB3 = sB2 ▸ markX`、
`sB4 = sB3 ▸ moveRight`、`sB5 = sB4 ▸ copyRun`、`stepB = sB5 ▸ backToSep`。

参数（全部显式）：`k`（源段）、`pad1, k₁, k₂, k₃`（搬运布局）、`npad, u`（移头）、
`pad2, kk`（写状态）、`L, R`（带子两端）。

带子（逐字）：

```
入口 ⟨0, s :: L, y,
      y^k z :: w^pad1 s :: encU k₁ ++ (w^pad1 s :: encU k₂ ++ (w^pad1 s :: encU k₃ ++
        (w^npad ++ o^(u+1) ++ z :: (w^pad2 s :: encU kk ++ R)))))⟩
出口 ⟨1, s :: w^(pad2-(kk+1)) x :: o^(kk+1) ++ ((w^npad ++ o^(u+1)).reverse ++ z ::
        slotOut k₃ pad1 (slotOut k₂ pad1 (slotOut k₁ pad1 (o^(k+1) :: s :: L)))), o,
      o^kk z :: R⟩
```

步数（`stepBsteps`）：`(k+2) + 1 + 1 + 1 + carry3steps pad1 k₁ k₂ k₃ + 1 + 1 + 1
+ (npad+u+3) + 1 + csteps kk pad2 + 1 + (kk+3)`（`1` 是每次 `seq` 交接）。

前提只有四条：`k₁+2 ≤ pad1`、`k₂+2 ≤ pad1`、`k₃+2 ≤ pad1`、`kk+2 ≤ pad2`。

## 5. 这条链**是什么 / 不是什么**（口径，别哄）

* 是：一台真机 `stepB`，从「阶段 7 的入口」（头压在被涂 `y` 的源段上）跑到「阶段 11 的出口」
  （头回到锚点 `s` 右边一格），全程不停机；每一段的形状都逐字对上，`decide` 真跑验算。
* 不是：这里**没有**用 `dir` 派分支。本链是 `dir = 1`（向右）那支；向左那支的写状态要一台
  `copyRun` 的镜像（`markX` 左移版 + 反向抄写），**不存在**（缺 X）。
* 不是：`carry3`（阶段 8 的落地 = 把 `q'`/`g'`/`dir` 抄进格区）要求三段就摆在格区右边；
  把「表区的三段」导航到那个位置的是缺件 D 的导航机，**不存在**。本文件证明的是机器级 run 等式
  （带子形状逐字写出），不是「整条算法在真实布局上跑通」。

## 6. 进度

- [x] `#eval` 实测各段形状（§1/§2），逐对判定（§3）
- [x] 写 `PvsNP/StepB.lean`：`stepB` / `stepBIn` / `stepBOut` / `stepBsteps` / `stepB_run` / `stepB_run_safe`
- [ ] 左分支（缺镜像 `copyRun`）
- [ ] 表区 → 格区导航（缺件 D）

## 7. 落地进度（逐条追加，防掐线失忆）

- 12:3x `PvsNP/StepB.lean` 落地并绿（commit `3672aa9`）：`stepB` / `stepBIn` / `stepBOut` /
  `stepBsteps` / `stepB_run` / `stepB_run_safe` / `stepB_run_aux`，零 sorry，
  `#print axioms stepB_run` = `[propext, Classical.choice, Quot.sound]`；链路 7 台机逐段 `sB1_run`…`sB5_run` 都带「全程不停机」。
  `decide` 实例：`stepBsteps 1 3 0 0 0 1 0 3 0 = 124`，全程真跑核对通过。
- 12:4x `bash tools/gate.sh` 三项全过：3277 jobs / 37 条公理审计干净（4 条 sorryAx 是 Collapse·Main 那两处真 sorry 的下游）/ 152 files 文档核对 OK。
- 下一步（若要继续）：① 左分支（`dir = 0`）的写状态需要 `copyRun` 的镜像机（缺 X，没做）；
  ② 缺件 D 的导航机（表区 → 格区）没做，`carry3` 的三段仍要求调用方摆在格区右边。
- 12:5x `Audit.lean` 收录 `stepB_run` / `stepB_run_safe` / `sB1_run`…`sB5_run` 共 7 条，
  `gate.sh` 三项全过：**44 条定理、公理全白名单**、152 files 文档核对 OK、3277 jobs。
