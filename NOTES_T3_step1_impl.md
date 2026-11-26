# T3 · 缺件 C 交付：扫整张表的单机 `step1`（`Fin K`，2026-11-26）

> 结论：**缺件 C 做成了**。一台 `Fin 31` 机器 `step1Lt`（+ 镜像 `step1Gt`）把
> `cmpU ▸ branchLoop(hitFin, backSeg ▸ skipF 4 ▸ toGap)` 全部重编号进**一个**状态集，
> 入口/出口同形，于是整表循环和「扫完 → 拒绝」都拿到显式步数定理。零 sorry、公理只有
> `propext / Classical.choice / Quot.sound`。

---

## 1. 带子约定：**预填副本**（这是跟 8c 设计稿的唯一偏离，原因见 §5）

```
L | w | o^γ z  o^(b+1) z  seg1 seg2 seg3 | w^(G+1) | o^γ z  o^(c+1) z ... | ... | s  R
      ↑项首（头站在副本第一个 o）
```

* 一项 = **4 段** `q | g | q' | g'`（`q` = 表项自己的值，`o^(q+1) z`），后面 `w^(G+1)` 分隔；
* 每项前面**常驻一份查询副本** `o^γ z`（右对齐贴在 `seg0` 左邻）；
* `cmpU` 比较完把两段**原样写回**（`CmpUnary.cmpU_eq` 的收尾契约），所以副本不会被吃掉，
  **不需要 `clearGap`**（这正好绕开了「清场后下一项没副本」的死结）。

表区（`PvsNP/Step1.lean` 里的 `entP` / `entE`）：

```lean
entP G γ [] R = R
entP G γ ((b,t)::rest) R =
  o^γ z :: (o :: (o^b z :: (groups t ++ (w :: (w^G ++ (o :: entP G γ rest R))))))
--                         ↑ cfg 的右边（头在副本第一个 o 上）
entE γ b t R = o^γ z :: (o :: (o^b z :: (groups t ++ (s :: R))))   -- 表尾那一项
```

## 2. 机器（全部 `Fin` 状态，无 `ℕ`）

| 名字 | 类型 | 内容 |
|---|---|---|
| `SkipFin.skipF k` | `TM (Fin (k+2))` | `SkipK.skipZ` 的有限状态版（`st k j` = 夹到 `k+1` 的状态） |
| `Step1.hitFin` | `TM (Fin 3 ⊕ Fin 3)` | `stepRight ▸ skipF 1`（命中落点：`q'` 段第一个 `o`） |
| `Step1.adv5` | `TM (Fin 6 ⊕ Fin 3)` | `skipF 4 ▸ toGap`（走完一项 4 段，扫到下一项副本） |
| `Step1.advLt` | `TM (Fin 3 ⊕ (Fin 6 ⊕ Fin 3))` | `backSeg ▸ adv5` |
| `Step1.advGt` | 同上 | `backSegGt ▸ adv5` |
| **`Step1.step1Lt`** | **`TM StepQ`，`StepQ = Fin 13 ⊕ ((Fin 3⊕Fin 3) ⊕ (Fin 3⊕(Fin 6⊕Fin 3)))`（= 31）** | **`cmpU.branchLoop hitFin advLt cmpU.start`** |
| `Step1Run.step1LtFin` | `TM (Fin 31)` | `step1Lt.reindex eStep`（`eStep : StepQ ≃ Fin 31`） |

`branchLoop` 的关键：**`advLt` 一进接受态就跳回 `cmpU.start`** —— 这就是「不等 → 推进到下一项 →
回到项首」那一步，也是 `hstep`（跑 `P` 步回到起始态）能成立的原因。

## 3. 定理（全部零假设、显式步数）

记号：`Σ = (b :: t).sum`（项的五段值之和）、`γ` = 查询值、`G` = 缝宽。

| 定理 | 入口 → 出口 | 步数 |
|---|---|---|
| `SkipFin.skipF_run` | `⟨st k 0, L, o, o^a z :: groups t ++ c :: R⟩` → `⟨st k k, groups.reverse ++ L, c, R⟩` | `Σ + 2k` |
| `SkipFin.skipF_safe` | 前 `Σ+2k` 步状态 `≠ accept/reject` | — |
| `Step1.hitFin_run` | `cmpU_eq` 落点 → `q'` 段第一个 `o` | `1 + 1 + (q1+2)` |
| `Step1.adv5_run` | 项首 → 下一项副本第一个 `o` | `(Σ+8) + 1 + (G+2)` |
| `Step1.adv5_run_s` | 项首，后面是 `s` → **拒绝态** | `(Σ+8) + 1 + 1` |
| `Step1.advLt_run` | `cmpU` 拒绝落点 → 下一项副本 | `(γ+3) + 1 + ((Σ+8)+1+(G+2))` |
| `Step1Run.step1Lt_run_miss` | `⟨inl 0, w::L0, o, entP γ ((b,t)::rest) R⟩` → **`⟨inl 0, w^(G+1) ++ (groups.reverse ++ z :: o^(γ+1) ++ (w::L0)), o, entP γ rest R⟩`** | `costLt γ G b t` |
| `Step1Run.step1Lt_miss_not_halted` | 整个 miss 回合（`costLt` 步内）不进接受/拒绝 | — |
| `Step1Run.step1Lt_run_hit` | `q` 相等 → `q'` 段第一个 `o`（下游读 `q'/g'/dir` 的入口） | `costHit γ q1` |
| `Step1Run.step1Lt_run_end` | 最后一项后面 `s` → **拒绝态** | `costEnd γ b0 t` |
| `Step1Run.step1Lt_loop` | `entP pre R` → `entP [] R`（连吃 `k` 项，状态回 `start`） | `Σ_{e∈pre} costLt e` |
| `Step1Run.step1Lt_scan_none` | 整表（`pre` + 表尾项 + `s`）→ **拒绝态**（「没有」） | `Σ costLt + costEnd` |
| `Step1Run.step1Gt_run_miss` | `b < a` 分支的同一条 | `costGt γ G b t` |
| `Step1Run.step1LtFin_run_miss` / `step1LtFin_loop` | 同上，在 `Fin 31` 机器上 | 同上 |

步数展开：

```
costLt γ G b t = ((γ+4) + (γ*(2γ+9) + (2γ+9))) + 1 + ((γ+3) + 1 + ((Σ+8) + 1 + (G+2))) + 1
costHit γ q1   = ((γ+4) + (γ*(2γ+9) + (2γ+10))) + 1 + (1 + 1 + (q1+2))
costEnd γ b t  = ((γ+4) + (γ*(2γ+9) + (2γ+9))) + 1 + ((γ+3) + 1 + ((Σ+8) + 1 + 1))
```

手算一处（`γ=0, G=2, b=1, t=[1,1,1]`，Σ=4）：`13 + 1 + (3+1+ (12+1+4)) + 1 = 36`；
文件里 `step1Lt_run_miss` 的 `example` 就是这条（`decide` 不用，直接套定理）。

## 4. `#print axioms`（原样）

```
'PvsNP.SkipFin.skipF_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.SkipFin.skipF_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.TM.bl_run_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.TM.bl_safe_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1.hitFin_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1.adv5_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1.advLt_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Lt_run_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Lt_miss_not_halted' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Lt_run_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Lt_run_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Lt_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Lt_scan_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1LtFin_run_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1LtFin_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'PvsNP.Step1Run.step1Gt_run_miss' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`gate.sh` 三项：构建绿（3271 jobs）、公理审计 26 条全清白（4 条 `sorryAx` 是
`Collapse`/`Main` 的历史遗留，不在本次文件里）、文档核对 146 文件全过。

## 5. 没做成的点 / 跟设计稿的偏离（照实写）

1. **没做 `fillQ` / `fillG`（缺件 B 依旧缺）**。设计稿 §1.1 是「每回合把查询抄进缝」，
   而 `GapFill.fillGap` 的入口是 `x | w^pad | s | 源`，表的家是 `… QHOME s GHOME s …`，
   中间那台镜像适配器**仍然不存在**。本条交付改用「**副本常驻**」布局绕开它：
   `cmpU` 比较后原样写回，`skipF`/`toGap` 不动副本，所以副本一直在。
   代价是：**这张表必须事先把每个缝都填好副本**（这是一次性布局工作，不是每项成本）；
   如果将来要做真表（空白缝 + 每项 `fillQ`），还得补缺件 B。
2. **lt / gt 是两个机器**（`step1Lt` / `step1Gt`），不是一个。因为 `cmpU` 的拒绝态对
   「`a<b`」和「`b<a`」是同一个（`12`），要一台机器自己分叉必须**读带子判方向**，
   而那个判别器还不存在（RoundOne 也是这个做法：`roundOneLt` / `roundOneGt`）。
3. **每项步数不同**，所以没有单一常数 `P`。`Lookup5.advance_loop` 的 `hstep` 要求
   「每跑 `P` 步回到起始态」，这里 `P` 必须逐项算（`costLt` 依赖项的五段值之和）。
   本文件给的 `step1Lt_loop` 用「总步数 = 每项 `costLt` 之和」，比 `hstep` **强**
   （`hstep` 那一套只能套在「所有项一样长」的表上）。
   注意：`TM.run n` 是**恰好** n 步（停机态是不动点，但 `start` 不是停机态），
   所以「≤ P」不能替代精确步数 —— 多跑一步就会进下一项。
4. **`dir` 段（缺件 A）没接进来**：本文件的项只有 4 段（`q|g|q'|g'`），命中后停在
   `q'` 段第一个 `o`。`ReadDir`（缺件 A 已交付）吃的是 `dir` 段，装配时还要
   `skipF 1` 从 `q'` 走到 `g'`、再 `skipF 1` 到 `dir`（这一步的微码 `skipF k` 现在有了，
   接线是机械活，本轮没做）。
5. **`carry3`（缺件 D）没接进来**：命中后 `q'/g'/dir` 从表区搬进格区那一段没串。

## 6. 文件

| 文件 | 行数 | 内容 |
|---|---|---|
| `PvsNP/SkipFin.lean` | 277 | `skipF k` + `skipF_run` + `skipF_safe` |
| `PvsNP/BranchLoop.lean` | 266 | `branchLoop` 的 `run`/安全引理（`bl_*`） |
| `PvsNP/Step1.lean` | 384 | 段机器（`hitFin`/`adv5`/`advLt`/`advGt`）+ 表区 `entP`/`entE` + 各段 `run` |
| `PvsNP/Step1Run.lean` | 513 | `step1Lt_run_miss` / `_hit` / `_end` / `_miss_not_halted` / `_loop` / `_scan_none` / `step1Gt_run_miss` + `Fin 31` 重编号 |

## 7. 质检（真跑，不套定理）

用 `#eval` 直接跑总机（`W` 无关，只跑带子），三处独立核对：

```
-- 1) miss：γ=0,G=2,项=(1,[1,1,1])，`costLt 0 2 1 [1,1,1] = 36`
run 36 ⟨inl 0, [w], o, entP 2 0 [((1,[1,1,1]))] []⟩
  → state = Sum.inl 0（回到项首 ✓） head = 1 = o ✓  right = [] = entP [] [] ✓  len(left) = 18
     （定理预测 w^(3) ++ groups[1,1,1,1]^rev(12) ++ z ++ o ++ w = 18 ✓）

-- 2) hit：γ=0,q1=1，`costHit 0 1 = 20`
run 20 ⟨inl 0, [], o, o^0 z :: o :: (o^0 z :: (o^2 z :: o :: []))⟩
  → state = Sum.inr (Sum.inl (Sum.inr 1)) = `step1Lt.accept` ✓  head = o（`q'` 段第一个 o ✓）

-- 3) end：γ=0,b0=1,t=[1,1,1]，`costEnd 0 1 [1,1,1] = 32`
run 32 ⟨inl 0, [w], o, entE 0 1 [1,1,1] []⟩
  → state = Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))) = **reject** ✓  head = s ✓（「没有」）
```

另外 `step1Lt_run_miss` 的 `example`（`decide` 之外的那条）与 `step1LtFin_loop` 的
两项 `example` 都在全量构建里跑过。
