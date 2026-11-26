# NOTES_T3_gapB2 — `pullSeg` 全段打通（缺件 B 的「抄进格区」内核）

日期：2026-11-26 · 文件：`PvsNP/GapBridge.lean`（758 行，零 `sorry`）· 已进 `PvsNP.lean` import 与 `Audit.lean`

## 0. 一句话

`entP` 表命中之后「把源段抄进格区」的那台机器 `pullSeg` **从入口到接受态全证完了**：
`ps_run` 给出一条逐字的入口/出口等式（段长任意 `k`、格区宽 `P`），零 `sorry`、公理只有 `propext`/`Quot.sound`、gate 三项全过。
**还没接上的**：三次连续抄写之间的「挪游标 + 补标记」机器（下面 §5 写清了缺什么、怎么补、代价多大）。

## 1. 为什么是「改写 `copyRun` 的变体」而不是「布局预处理机」

`copyRun` / `carry3` 跑的是 `Lookup5.tabGap` 的五段布局（段间有 `w^G` 缝），`step1` 跑的是 `entP` 的四段紧贴布局（`q|g|q'|g'`，段间无缝）。
上一手已经把「改 `entP` 的 `z` 变 `s` 分隔符」判为死路：`copyRun` 的 state 5 只吃 `y`/`z`，而 `entP` 项内根本没有 `w` 缝可造。

真正省下大头的判断是：**不造「右移插入」原语**（仓库里没有 shift/insert 机器，造一台要全新不变式 + O(n²) 步数证明），
而是**从源位置把内容往左抄**——左抄只需要「就地改写」+「消耗已有的 `w`」，正好是 `copyRun` 那套机械的局部改写。
所以 `pullSeg` 是 `copyRun` 的**变体**（分隔符换成 `t`，写入口从「源段被搬到格区」改成「源段留在原地、内容往左搬」）。

## 2. `pullSeg : TM (Fin 10) ΓL`

`start=0, accept=8, reject=9, blank=z`。字母表 `ΓL = Fin 7`：`z=0, o=1, s=2, x=3, w=4, y=5, t=6`。

- `0`：脚下不是 `t` 就一直右移（就地写回）——**右扫到源段左边界 `t`**
- `1`：`y` 跳过、`o` 改写成 `y` 并停（吃掉一个单位）、`z`/`t` 转 `5` 左移、其余拒绝——**吃一个 `o`**
- `2`：左扫回游标 `x`
- `3`+`4`：消耗一个 `w`、写一个 `o`（2 步）——**在格区里落一个 `o`**
- `5`：左扫，`y`→`o`、`t`→`z` 还原，撞 `x` 转 `6`
- `6`：`x`→`s` 右移；`7`：`w`→`x` 并接受——**收尾：写段终止符 `s`、把游标挪到下一个格**

## 2.5 槽位读回（配套）

`takeOnes : List ΓL → ℕ × List ΓL`（数开头连续 `o`）、`decSlotL : List ΓL → Option (ℕ × List ΓL)`；
`decSlotL_slot` 给往返、`ps_run_readback` 把它接到 `ps_run` 的出口。

## 3. 主定理（逐字）

```lean
theorem ps_run (P k : ℕ) (A L R : List ΓL) (hA : OZW A) (hP : k + 3 ≤ P) :
    pullSeg.run ((k + 1) * (2 * P + 2 * A.length + 8) + (2 * P + 2 * A.length + 7))
        ⟨0, L, x, List.replicate P w ++ A ++ t :: (List.replicate (k + 1) o ++ z :: R)⟩
      = ⟨8, s :: (List.replicate (k + 1) o ++ L), x,
          List.replicate (P - (k + 1) - 1) w ++ A ++ z ::
            (List.replicate (k + 1) o ++ z :: R)⟩
```

- **入口**：状态 `0`、头在游标 `x`、左文 `L`；右文 `w^P ++ A ++ t :: (o^(k+1) ++ z :: R)`
  （`w^P` 是空格区，`A` 是已抄好的内容，`t` 是源段左边界，源段 = `k+1` 个 `o` 再 `z` 收尾）
- **出口**：状态 `8`（接受）、头仍在 `x`；左文 `s :: (o^(k+1) ++ L)`（段终止符 `s` + 抄来的 `k+1` 个 `o`）；
  右文 `w^(P-k-2) ++ A ++ z :: (o^(k+1) ++ z :: R)`——**源段原样还原，只把 `t` 换成正规的 `z`**
- **步数**：`(k+1) * (2P + 2|A| + 8) + (2P + 2|A| + 7)`（每轮 `2P+2|A|+8`，收尾趟少 1）
- **前提**：`OZW A`（`A` 里只有 `o`/`z`/`w`，不含 `t`/`x`/`y`/`s`）、`k + 3 ≤ P`（格区至少比段长 3 格）

分件：`ps_round_zero`（首轮）、`ps_round_pos`（第 `j≥1` 轮）、`ps_rounds`（`j` 轮复合）、`ps_fin`（收尾趟）、`pInv_zero_eq`（入口形状）。

## 4. 关键记号与「缝」的处理

- `t`（6）= 源段左边界（**不是** `Lookup5` 的 `w` 缝，是符号标记）；`x` = 游标；`y` = 「已吃」记账；`s` = 段终止符
- 轮不变式 `pInv`：`⟨0, o^j ++ L, x, w^(P-j) ++ A ++ t :: (y^j ++ (o^(k+1-j) ++ z :: R))⟩`
- 每轮：右扫过 `w^(P-j) ++ A` → 吃一个 `o`（记成 `y`）→ 左扫回 `x` → 消耗一个 `w`、落一个 `o`
- 收尾：源段吃完后靠 `5 → 6 → 7` 写 `s`、把 `x` 挪进剩下的 `w` 区，接受
- ⚠️ `List.replicate` 是 tail-recursive：`replicate 1 o ≠ [o]`（不是定义等价）、`replicate 0 x ++ l = l` 才是定义等价。
  本版本 `++` **左结合**、`List.append_assoc` 朝向是 `(l1++l2)++l3 = l1++(l2++l3)`。
  这两个坑吃掉了本次大半调试时间，GapBridge 里 `assoc_sym`/`push_through`/`rev_concat`/`rev_rep`/`pad_cons` 就是为此造的抓手。

## 5. 还没做成的（要接「三次连抄」还差什么）

1. **`markX`：连抄之间的挪游标机（核心缺件）**
   `ps_run` 的出口是**接受态 8**，且左文变成 `s :: o^(k+1) ++ L`、右文开头是 `w^(P-k-2) ++ A ++ z :: …`。
   下一段要再抄，需要把右文里「第二个 `z`」（紧挨下一段的那一个）改写成 `t`，并把头退回 `x`。
   需要的机器（设计已定，约 120–160 行证明）：
   - 状态 0：右移跳过 `w`/`o`/`s`，见第一个 `z` 进 1
   - 状态 1：跳过 `o`，见第二个 `z` 改写成 `t`，进 2
   - 状态 2：左移回 `x`，停
   - 前提：`A` 里没有 `z`（格区内容用 `o`/`s`，天然满足）；步数约 `2*(P + |A| + k)`
2. **`bridge3`**：`markX` 有了以后，`pullSeg ▸ markX ▸ pullSeg ▸ markX ▸ pullSeg`，
   三次的格区预算要 `P ≥ (k1+1)+(k2+1)+(k3+1)+3`，组合用 `TM.seq` + `Search5Run.seq_round`（或 `.left/.head/.right` 投影交接）
3. ~~与 `Carry` 读回的接口~~ **已解决**：`Carry.decSlotC (o^n s :: X)` 要 `o^n` 在前、`s` 在后，
   而 `ps_run` 的出口左文是 `s :: o^(k+1) ++ L`（`s` 在前）。已补镜像版读回 `takeOnes` / `decSlotL`：
   `decSlotL_slot`（`s :: o^n ++ X ↦ (n, X)`，前提 `X` 不以 `o` 开头）与配套的 `ps_run_readback`。
   前提成立的理由：左文是一摞槽位，每摞最近的格子都是 `s`（或格区原样的 `w`）。
4. **`ps_safe`（全程不停机）**：`ps_run` 只证了「跑完到接受」，没证「中途不进 9」。要组合进 `TM.seq` 需要它。
   窗口划分已定：状态 0 走 `ps_go`、1 走 `ps_skip`/`ps_skipToE`、2 走 `ps_back`、3/4 两步 `ps_write`、5/6/7 末段。约 40 行/窗口。
5. **`prevGap`（三缝连锁回退，`a+m+4` 步）、`dir` 扩到三值（含「不动」）**：本次未动。

## 6. 质检

- `#print axioms GapBridge.ps_run` → `[propext, Quot.sound]`（`ps_fin`/`ps_rounds`/`ps_sweep` 同）
- `bash tools/gate.sh`：
  ```
  == 1/3 全量构建 ==   绿：Build completed successfully (3274 jobs).
  == 2/3 公理审计 ==   干净：30 条定理，公理全在白名单内
                        ⚠ 仍有 4 条依赖 sorryAx（已知：Collapse/Main 那两处真 sorry 的下游）
  == 3/3 文档核对 ==   OK: 149 files, no false claims
  == 全部通过 ==
  ```
- commit：`5135aae`（两轮引理）· `b861222`（收尾趟）· `c46d5e2`（`ps_rounds`/`ps_run` + import + Audit）
