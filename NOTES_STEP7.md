# NOTES_STEP7 — 缺件 D 装配第 7 步：整趟 `oneStep`（2026-11-26 傍晚，子代理 `pvnp-step7-b3`）

> 文件：`PvsNP/StepOneStep.lean`（403 → 1134 行，41 → 89 定理，单文件编译绿，零 sorry）
> 提交：`442f757`（§3 `slotWriteS`）· `d76c2ec`（§4 `slotNavX`）· §5 见本文件末尾「提交」
> 探针：`scratch/probe_step7b.lean`（`#eval` 真跑，不是推）
> 工作副本 `/tmp/pvnp_stepB_a`，分支 `stepb_261126`

---

## 0. 结论先说

**第 7 步的四台机全部落地、单文件零 sorry**：

| 件 | 定理 | 步数（`#eval` 实测） |
|---|---|---|
| `slotWriteS`（`eraseSlot ▸ pushSlot ▸ copyRun`，`s` 边界） | `slotWriteS_run` / `slotWriteS_run_state` | 65（`W=5,v=1,k=1`） |
| `slotNavX`（源段 `z` 左走回新格 `x`） | `slotNavX_run` / `slotNavX_run_state` | 5（`K=[s,w,w]`）= `\|K\|+2` |
| 整趟 `oneStep` | `oneStep_run` / `oneStep_run_aux` / `oneStep_run_state` | **226**（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`）<br>**251**（`W=6,q=3,m=1,k=1,a=4,v=2,A=[(1,f)]`，`L=[w,z]`、`R6=[y]`） |

**接线（照你上一轮认的方案，字面照做）**：

```
oneStep = stepA ▸ toMark3 ▸ rearm ▸ slotWriteS ▸ slotNavX ▸ toSlot0
```

**设计表 §6 第 7 行字面上的 `stepA ▸ slotWrite ▸ zMark ▸ toSlot0` 串不通**，实测理由是三条硬形状：
`stepA` 出口①第 0 格被涂成 `x^(q+1) z w^fill`、②新符号 `k` 写在**格区最后那格**、③头停在**最右源段 `z`**。
`slotWrite` 的入口要求「目标格 = `o^(v+1) ⟨x⟩ w^fill`、右边紧跟 `s :: o^(k+1) z`」——那只有在**第 0 格**
成立（第 0 格右边就是镜像格）。所以中间必须补 `toMark3`（数三个 `s` 回前地标）+ `rearm`（就地反涂
`x^(q+1) z w^fill → o^(q+1) x w^fill`，正好就是 `slotWrite` 的入口形状）。

---

## 1. `stepA` 出口的物理形状（实测，`W=5,q=1,k=1,a=3,v=2,A=[(0,f)]`）

```
s | x x z w w | s | o z w w w | o o o o | z | o o x w w | s | o o ⟨z⟩
```

读法：前地标 `s` ｜ 第 0 格（`x^(q+1) z w^fill`，`readState` 涂的）｜ `s` ｜镜像格（`encCellW W m`）
＋ `A` 的格 ｜ 头格擦剩的 `o^(a+1)`（`a+2=W` ⇒ 格尾就是那个 `z`）｜ 新写的格 `o^(k+1) x w^(W-k-2)` ｜
`s` ｜ 还源的源段 `o^(k+1)` ｜ `⟨z⟩`（头）｜ `R6`。

**关键事实（第 7 步全靠它）**：`stepA` 出口的带上**恰好三个 `s`**（前地标 / 第 0 格后 / 源段前），
格内一律无 `s` ⇒ `toMark3` 的「数三个 `s`」是形状可判的，与格数（`|A|`）无关。实测 `A=[]` 与
`A=[(1,f)]` 两家都对（见探针 (a)/(b)）。

---

## 2. `slotWriteS`（§3，commit `442f757`）

`slotWriteS : TM (Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ΓL := eraseSlot.seq (pushSlot.seq copyRun)`

* **入口**：`⟨inl 0, o^(v+1) ++ s :: L, x, w^(W-(v+2)) ++ s :: (encU k ++ R)⟩`
  （= `rearm` 出口；第 6 步 `eraseSlot`/`pushSlot` 的边界就是那个 `s`）
* **出口**：`⟨inr(inr 8), Carry.slotOut k (W-1) (s :: L), z, R⟩`
  ——物理序 = 新格 `o^(k+1) ⟨x⟩ w^(W-k-2)` 后跟 `s` 和**原样还源**的 `o^(k+1)`，头停源段 `z`。
* **步数** `swsSteps v k W = (2v+5) + 1 + ((4(v+1)+2) + 1 + Carry.csteps k (W-1))`；实测 65。
* **安全半句两条**（这是上一轮撞车那份草稿缺的那条）：`slotWriteS_run_aux` 的第二条同时给
  `≠ accept`（`inr(inr 8)`）和 `≠ reject`（`inr(inr 9)`）。做法：内层 `seq_round pushSlot copyRun`
  （`pushSlot_run_state` + `Carry.copyRun_slot_state`）→ 外层 `seq_round eraseSlot (...)`
  （`eraseSlot_run_state` + 内层两条）。`seq_round` 的结论自带两半，直接用，不用手搓。
* ⚠️ 上一轮那份 12 KB 草稿（`/tmp/step7_foreign_two_authors.patch`）的 `slotWriteS` **不能直接用**：
  ①安全半句只证了 `≠ accept`；②它的 `copyRun` 入口左文写成 `w^(v+1) ++ s :: L`（`pushSlot` 出口
  **不是**这个形状——`pushSlot` 出口左文是 `s :: L`、`w` 全在右边），它靠一条 `hout` 把多出来的
  `w^(v+1)` 抹掉，那是假证。本块的入口左文逐字取 `s :: L`。

---

## 3. `slotNavX`（§4，commit `d76c2ec`）

`slotNavX: 0` 左走、撞 `x` 上接受（`1`）、`2` 拒绝。格内只有 `{o,w,z,s}`（无 `x`）⇒ 形状可判。

* `slotNavX_run K hK A R g hg : run (|K|+2) ⟨0, K ++ x :: A, g, R⟩ = ⟨1, A, x, K.reverse ++ g :: R⟩`
* `slotNavX_run_state`：`i < |K|+2` 时 `≠ 1 ∧ ≠ 2`（走 `nx_scan_state`：扫段时状态恒为 `0`）。
* 实测：`K=[s,w,w]`、头在 `z` → 5 步落到 `⟨x⟩`，右文 `s o o ⟨x⟩ w w s z`（正确）。

---

## 4. 第 0 格争用：**选 ②「先写状态再扫描」**（你要求写清理由）

`toSlot0` 的左扫把扫过的 `x` 全改 `z`（`slotId`）。第 0 格在 `stepA` 出口是 `x^(q+1) z w^fill`，
若此时直接左扫，`x` 被抹成 `z` ⇒ 第 0 格变成 `z^(q+1) z w^fill`（废）。

**选定顺序**：`rearm`（把第 0 格反涂成 `o^(q+1) ⟨x⟩ w^fill`）→ `slotWriteS`（**先把新状态 `m` 写进第 0 格**，
那时它已经是 `encHeadW W m` 形状）→ `slotNavX`（头回新格的 `x`）→ `toSlot0`（左扫，顺手把那个
**唯一**的 `x` 收成 `z`，第 0 格正好复原成 `encCellW W m`）。

* **为什么不选 ①「`toSlot0` 止步第 0 格之前」**：`toSlot0_run` 是第 5 步已证的机、陈述对 `A`/`g`
  全称量化（`A` 只许 `{o,w,z,x}`）。「止步第 0 格之前」= 给它加一条额外前提或改扫描语义
  ⇒ **削弱既有陈述**，红线。
* **为什么不选 ③**：另造一台「不扫第 0 格」的机 = ①的成本 + 新机，且 `toSlot0` 现存版本就没消费者了。
* **附带的红利用尽**：这一步把「上一块记的第 7 步接线坑（`x→z` 谁做）」直接消解——`toSlot0` 的
  `slotId` 本来就是干这个的，不需要新机、不需要改陈述。

---

## 5. 整趟 `oneStep`（§5）

```lean
def oneStep : TM Qone ΓL :=
  StepA.stepA.seq (toMark3.seq (rearm.seq (slotWriteS.seq (slotNavX.seq toSlot0))))
```

* 状态空间：`Qone = QstepA ⊕ Qrest`，`QstepA` = `stepA` 的、`Qrest` = `Fin 5 ⊕ (Fin 4 ⊕ ((Fin 5 ⊕ (Fin 6 ⊕ Fin 10)) ⊕ (Fin 3 ⊕ Fin 4)))`。
  ⚠️ **6 层 `Sum` ⇒ `synthInstance.maxSize` 默认 128 不够（`DecidableEq` 合成失败），文件里设 2000**。
  这是本轮唯一的环境坑，症状是 `failed to synthesize instance of type class DecidableEq (...)`。
* **入口** `oneStepIn W q m k a v A L R6` = `StepA.stepAIn W q k a v ((m,false)::A) (s::L) R6`
  = `⟨inl(inl 0), s :: L, o, (encCfgW W q (((m,false)::A) ++ (a,true)::(v,false)::[])).tail
     ++ (s :: o^(k+1) ++ z :: R6)⟩`
  ——即：配置段 = 状态格 `q` ｜ `s` ｜ **镜像格 `m`** ｜ `A` 的格 ｜ 头格 `(a,true)` ｜ 被写格 `(v,false)`；前地标 `s` 在 `L` 头。
* **出口** `oneStepOut W q m k a v A L R6`
  = `⟨inr(inr(inr(inr(inr 1)))), s :: L, o,
     (encCfgW W m (((m,false)::A) ++ (a,false)::(k,true)::[])).tail ++ (s :: o^(k+1) ++ z :: R6)⟩`
  ——**逐字**是 `phase12_run_cfg` 的入口形状（`L := s :: L'`、头压第 0 格第一个 `o`、状态槽回第 0 格）；
  配置段的格串从 `(a,true),(v,false)` 变成 `(a,false),(k,true)`：头格变普通格、被写格装新符号 `k` 并带 `x` 标记。
  **`v` 在出口里完全消失**（它只进前提与步数），这是对的：那一格的内容本来就被改写。
* **步数** `oneStepSteps W q m k a v A = stepAsteps(…) + 1 + ((k+1 + W*(A.length+3) + W + 4) + 1
  + ((q+3) + 1 + (swsSteps q m W + 1 + ((W+2) + 1 + (m+3)))))`
  ——写成右嵌套、**定义成与 `seq_round` 自然嵌套逐字相同**，这样 `hsteps : … := rfl`，末端不用做算术。
* **前提**：`hq : q+2 ≤ W`、`haW : a+2 = W`、`hv : v+2 ≤ W`、`hk : k+2 ≤ W-1`、**`hm : m+2 ≤ W-1`**、
  `hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W`。`hm` 比「装得下」（`m+2 ≤ W`）多一格，原因是新状态要走
  `slotWriteS` 里 `copyRun` 的 `k+2 ≤ pad = W-1`（**逐字同前提**，不是本块加的私货）。
* **全程不停机**：`oneStep_run_aux` 的第二条（`i < oneStepSteps` 时 `≠ oneStep.accept ∧ ≠ oneStep.reject`），
  五段各自的安全半句 + `seq_round` 的第二条逐层合成；实测「少一步」还在跑（`inr^5 0`）。

### 5.1 五段的落点（`midA`…`midF`）与桥

| 段 | 入口 → 出口 | 步数 | 关键桥 |
|---|---|---|---|
| `toMark3` | `midA`（`stepA` 出口）→ `midB`（头停前地标 `s`） | `(k+1) + W*(|A|+3) + W + 4` | `stepAOut_left_form`（左文逐字 = 三段 `s` 形状）+ `swCells_rev`/`swC0_rev` |
| `rearm` | `midB` → `midC`（第 0 格 `o^(q+1) ⟨x⟩ w^fill`） | `q+3` | `swC0` 劈成 `x^(q+1) ++ z :: w^fill` |
| `slotWriteS` | `midC` → `midD`（第 0 格装 `m`，头回源段 `z`） | `swsSteps q m W` | **`swCells_split`**：`swCells ++ X = encU m ++ (w^(W-(m+2)) ++ …) ++ X`（镜像格的头就是源段） |
| `slotNavX` | `midD` → `midE`（头回新格 `x`） | `W+2` | `seg_nav_entry`（`slotOut` 展开 + `W-1-(m+1) = W-(m+2)`） |
| `toSlot0` | `midE` → `midF`（状态槽回位） | `m+3` | `es_rep_shift`（`o^m ++ o :: s :: L`） |

`midF` 的右文与 `oneStepOut` 的右文由 **`oneStepOut_right`**（`encCfgW`/`encCellsW`/`encCellW`/`encHeadW` 展开 + `haW`）
收口——这一步是本块唯一需要「真算」的算术活（`(a+1)+1+(k+1)+1+(W-k-2) = 2W`，`haW` 杀掉 `w^0`）。

---

## 6. `#eval` 实测账（`scratch/probe_step7b.lean`）

| 场景 | 步数 | 出口物理 |
|---|---|---|
| `slotWriteS`（`W=5,v=1,k=1`） | 65 | `s o o x w w s o o ⟨z⟩`（`inr(inr 8)`）；少一步 → `inr(inr 7)` |
| `slotNavX`（`K=[s,w,w]`） | 5 | `s o o ⟨x⟩ w w s z` |
| `oneStep`（`W=5,q=1,m=2,k=1,a=3,v=2,A=[]`） | **226** | `s ⟨o⟩ o o z w s o o o z w o o o o z o o x w w s o o z` |
| 同上，少一步 | 225 | 还在跑（`inr^5 0`） |
| `oneStep`（`W=6,q=3,m=1,k=1,a=4,v=2,A=[(1,f)]`，`L=[w,z]`、`R6=[y]`） | **251** | `z w s ⟨o⟩ o z w w w s o o z w w w o o z w w w o o o o o z o o x w w w s o o z y` |

两家 `decide` 实例（写进文件，不用 `native_decide`——会引 `Lean.ofReduceBool`，超白名单）：
`oneStep.run (oneStepSteps 5 1 2 1 3 2 []) (oneStepIn …) = oneStepOut …` 与 `W=6` 那家，都 `by decide` 过。
另：探针里 `showCfg(run) == showCfg(oneStepOut)` 两家都 `true`（逐字同形，不是只同步数）。

公理：`#print axioms` 对 `slotWriteS_run` / `slotWriteS_run_state` / `slotNavX_run` / `slotNavX_run_state` /
`tm3_run3` / `oneStep_run` / `oneStep_run_state` **全部 = `[propext, Classical.choice, Quot.sound]`**。

---

## 7. 口径（别哄，五条）

1. **出口状态不是 `inl 0`**：`oneStep` 的接受态是 `toSlot0.accept`（`inr^5 1`）。要做 T7 的循环，
   得用 `TM.seq` 交接一步（`oneStep ▸ oneStep` 会把 `inr^5 1` 自动换成下一趟的 `inl(inl 0)`），
   或者另造一台「交接机」。**本块没做循环**，也没改任何既有陈述。
2. **出口的 `R` 区里躺着旧源段 `s :: encU k :: R6`**（逐字形如入口需要的那个 `s :: encU k' :: R6'`）。
   下一趟 `stepA` 要的是**新**符号的源段 ⇒ 查表阶段必须在原地把它改写成 `encU k'`。
   **本块没证**「查表阶段改写的长度账」（`k' = k` 时零成本，一般情形要 `encU` 等长重写或让 `R` 吸收）。
   这是 T9 总装要正面处理的一条，别当它已经解决。
3. **镜像格每趟不被 `oneStep` 更新**：`slotWriteS` 把镜像的值 `m` **抄**进第 0 格，源段原样保留
   ⇒ 出口的镜像格仍然装着 `m`（= 刚写进状态格的值）。所以循环不变量得是
   「第 0 格 = 当前状态、镜像格 = **下一个**状态（由查表阶段填）」。否则下一趟会死循环在同一状态。
   **这是语义约定，本块没证**（没有查表机就证不了）。
4. **`m + 2 ≤ W - 1` 是硬前提**（见 §5）。别在 T9 里偷偷放宽成 `m + 2 ≤ W`——那会过不了 `copyRun`。
   若将来把 `copyRun` 一般化（`pad` 由调用方给到 `W`），这条能松一格。
5. **`stepA` 出口的 `x` 不止一个**（第 0 格 `x^(q+1)` + 新格一个 `x`）。本块的处理是
   `rearm` 只吃第 0 格那一串（它从地标右移一格开始、吃到 `z` 就停），`toMark3` 数 `s` 不看 `x`。
   **将来任何「全带唯一 `x`」的老直觉在第 7 步不成立**，别拿去套。

---

## 8. 新增定理（本块，按文件顺序）

§3：`slotWriteS` · `slotWriteS_accept/reject` · `swsSteps` · `sws_fill` · `slotWriteS_run_aux` · `slotWriteS_run` · `slotWriteS_run_state`

§4：`slotNavX` · `slotNavX_accept/reject` · `nx_ns` · `nx_hit` · `nx_scan` · `nx_scan_state` · `slotNavX_run` · `slotNavX_run_state`

§5：`QstepA`/`Qrest`/`Qone` · `oneStep` · `oneStepIn` · `oneStepOut` · `oneStepSteps` · `exists_cons` · `tm3_run3` ·
`tm3_run3_state` · `swC0` · `swCells` · `swCells_ne_nil` · `swC0_ne_nil` · `swC0_ne_s` · `swCells_ne_s` ·
`swC0_length` · `swCells_length` · `swC0_rev` · `swCells_rev` · `stepAOut_left_form` · `swCells_split` ·
`oneStepOut_right` · `midA`…`midF` · `swTail` · `liftR` · `seg_tm3_steps` · `seg_tm3_entry` · `seg_tm3` ·
`seg_tm3_state` · `seg_rearm` · `seg_rearm_state` · `seg_sws_right` · `seg_sws` · `seg_sws_state` ·
`seg_nav_K` · `seg_nav_entry` · `seg_nav_Kmem` · `seg_nav_Klen` · `seg_nav` · `seg_nav_state` ·
`seg_slot0` · `seg_slot0_state` · `oneStep_run_aux` · `oneStep_run` · `oneStep_run_state`

（注释里只写形状；步数一律指回 `swsSteps` / `oneStepSteps` / `#eval` 实测，不在正文写死数字当定理。）

---

## 9. 提交

* `442f757` §3 `slotWriteS`（+ 探针 `scratch/probe_step7b.lean` 首版）
* `d76c2ec` §4 `slotNavX`
* §5（本节所在提交）：整趟 `oneStep` + 五段件 + 探针补全 + 本文件
