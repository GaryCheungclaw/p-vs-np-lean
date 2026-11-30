# L207 · 前后段带子对齐的最后卡点（精确化，给下一卡直接照做）

文件：计划 `PvsNP/MulVarPolyFinal.lean`（本轮**未落成**，见下「为什么没交出」）。
本 NOTES 把「唯一剩的那一处」从「非平凡算术」压成**一条精确的、可证明的、带最小前提的对齐引理**，
下一卡照抄即可，不需要再探索。

## 1. 关键结构性事实（这几条是硬约束，先记住）

1. **终机必须用 `mvEraseFin b`，不能用 `mvErase b`**。
   `MulVarPolyAssemble.mulPolyPolyErase` 的后段写死成 `mvErase b`（accept 不可达 ⇒ 后段 Station 不存在，
   即 `MulVarPolySeam.mulPolyPolyErase_back_station_absent`）。所以终机要**自己拼**：
   ```lean
   mulPolyTM (hornerPolyTM (c :: cs') b) (mvEraseFin b) encBlk decBlk
   ```
   （`mulPolyTM = (blockSimFin M).seq (blockSimFin N)`，见 `MulVarPolyAssemble.lean:46`。）
   `mulPolyPolyErase_station_of_segments` 那条接缝**用不了**（它吃 `mvErase b`）。

2. **`bz` 的输出没有任何 `none` 格**。`bz M e c` 用 `encLeft4 e` / `encList4 e`（都是 `e x` 的 4 格，
   `encBlk hz = some false×4`）拼；机器 `blockSimFin` 的空白是 `none`，但补白 `padCfg … i j` 补的是
   **`M.blank = hz`**（内层机的空白），再经 `bz` 编成 `some false×4`。
   ⇒ **`PaddedTape` 的 `none` 加宽在两段接口上根本「吃不掉」任何东西**：前段出口 `Out` 与后段入口
   `In` 必须**块带逐字相等**（`p = q = 0` 的那种 `PaddedTape`，本质是等式）。

3. 因此 `Mid` 只能是 **同一个块带**，既要等于前段 `bz`-出口，又要等于后段 `bz`-入口。
   `Mid` 是 `Triple`（`tap` 掉了状态），所以只需 **`left/head/right` 三个 list 逐字相等**，状态不必理。

## 2. 前段出口的精确形状（`hornerPoly_run` + `padCfg` + `bz`）

前段机 `Mh := hornerPolyTM (c::cs') b`，入口
`cInF n := cfS (HSt.running (c::cs').length mulEntry) (L n) (hw^^(an) ++ hx :: hw^^b ++ [hz])`，
`N n := runLenR (c::cs') b (c::cs').length (an)`。跑 `N n` 步后（`hornerPoly_run`）：
```
runF n = cfS (HSt.running 0 (Sum.inr 0)) (hz^^blankR ++ L n) (hw^^valR ++ hx :: hw^^b ++ [hz])
blankR := blankR (c::cs') b (c::cs').length (an)   -- ≥ 2（每轮加 a+b+2）
valR   := valR   (c::cs') b (c::cs').length (an)
```
`blockSim_run_full Mh encBlk decBlk · hdec (N n) (cInF n) (hhalt)` 给 `iF n jF n`（≤ N n），使
```
frontExit n := tap (bz Mh encBlk (padCfg Mh (runF n) (iF n) (jF n)))
```
它的三段（`cfS` 语义：`valR=0` 时 head=`hx`、right 里没有 `hw`；`valR≥1` 时 head=`hw`）：
* `left  = encLeft4 e ((hz^^blankR ++ L n) ++ hz^^(iF n))`
* `head  = (e (if valR=0 then hx else hw)).c0`
* `right = (e hd).c1 :: c2 :: c3 :: encList4 e (runF.right ++ hz^^(jF n))`
  ，其中 `runF.right ++ hz^^(jF n)` 在 `hw^^b` 之后统一是 `hz^^(jF n + 1)`。

## 3. 后段入口必须「按前段出口反推」（`c := cc n`）

后段机 `Me := mvEraseFin b`。取入口
```
cInB n := cfH 0 (hz :: P' n) (hw^^(m n) ++ hx :: hw^^b ++ hz^^(cc n))     -- 要求 1 ≤ cc n
NB n    := 后段的对称补白（station 里 N 参数，要 > 0）
backIn n := tap (bz Me encBlk (padCfg Me (cInB n) (NB n) (NB n)))
```
`backIn` 的三段：
* `left  = encLeft4 e ((hz :: P' n) ++ hz^^(NB n))`
* `head  = (e (if m=0 then hx else hw)).c0`
* `right = (e hd).c1 :: c2 :: c3 :: encList4 e (hw^^(m n)|_tail ++ hx :: hw^^b ++ hz^^(cc n + NB n))`

## 4. 对齐（`frontExit n = backIn n`）的**精确解法**

取
```
m n  := valR (c::cs') b (c::cs').length (an)         -- 与 valR 对齐 ⇒ head 自动相等（含 valR=0 分支）
cc n + NB n := jF n + 1                               -- right 的 hz 计数
NB n ≤ iF n                                           -- left 的 hz 计数（见下）
P' n := hz^^(blankR - 1) ++ L n ++ hz^^(iF n - NB n)  -- left 前缀（blankR ≥ 1 保证首格是 hz）
```
逐字核对：
* `head`：`m = valR`，两边的 `if _=0` 分支完全同形 ⇒ `rfl` 级相等。
* `right`：两边都是 `hw^(valR-1) hx hw^b hz^{jF+1}`（`valR=0` 时退化 `hx hw^b hz^{jF+1}`）；
  需要 `cc n + NB n = jF n + 1`。取 `cc n + NB n = jF n + 1` 即成立（`encList4 e` 单射由 `decBlk_encBlk` 给）。
* `left`：`hz::P' n ++ hz^^(NB n) = hz^^blankR ++ L n ++ hz^^(iF n)`
  ⟺ `hz :: (hz^^(blankR-1) ++ L n ++ hz^^(iF n - NB n)) ++ hz^^(NB n)`（用 `hz::P' = hz^^blankR ++ L ++ hz^{iF-NB}` 那一支）
  ⟺ `hz^^(blankR) ++ L n ++ hz^^(iF)`。逐字对。

**最小前提**：存在 `1 ≤ NB n ≤ iF n` 且 `1 ≤ cc n = jF n + 1 - NB n`
⇔ **`1 ≤ iF n` 且 `1 ≤ jF n`**（取 `NB n := 1` 最省；`cc n := jF n`）。
即「块模拟在前段出口两侧各剩 ≥1 个补白块」。

## 5. 为什么没交出（诚实交代）

`blockSim_run_aux` 只保证 **`iF, jF ≤ N`**（`i + k ≥ n` 在 `k=n` 退化成 `i ≥ 0`），
**不保证 `iF ≥ 1` 或 `jF ≥ 1`**（每步补白可掉 1，跑满 `N` 步理论上能掉到 0）。
所以在「前段入口 = `bz(padCfg cInF N N)`（station_blockSimFin_p 的规范形）」下，
对齐的**无前提**版本是假的；必须二选一：

* **(A) 条件版（本卡推荐、最省）**：终定理带 `hIJ : ∀ n, 1 ≤ iF n ∧ 1 ≤ jF n`。
  这是**真定理**（不是假命题），把缺口压成一条纯数论前提，下游若能证这两条就立即闭合。
* **(B) 无前提版（下一卡的「正解」）**：把前段 Station 的**入口补白从 `N` 抬到 `N+1`**。
  用 `blockSim_run_aux Mh encBlk decBlk hdec (N n + 1) (N n) (cInF n) hhalt`
  （`k = N ≤ n = N+1`）⇒ 不变式 `iF + N ≥ N+1` ⇒ **`iF ≥ 1`，`jF ≥ 1`** 免费拿到。
  代价：`blockSimFin_station/_exit/_ph_ne/_run_agree` 全部写死了 `padCfg c N N`，
  要在新文件里**复制一份 `N+1` 补白版**（`blockSimFin_station_padSucc` 等，约 5 个引理的平行版），
  但证明逐字同构（只把 `padCfg c Nf Nf` 换成 `padCfg c (Nf+1) (Nf+1)`，跑 `11*Nf` 步）。
  **这是无前提闭合的唯一干净路，纯机械，下一卡优先做 (B)。**

## 6. 已可直接落地的部分（下一卡照写）

* **前段 Station**：`station_blockSimFin_p Mh encBlk decBlk Enc10.decBlk_encBlk
  cInF (fun n => N n) OutF iF jF hN hstart hhalt hacc hland hout`，其中
  - `hstart := fun n => rfl`（`cfS` 的 state 就是首参）
  - `hhalt := fun n => MulVarPolyStationFix.hornerPoly_noHalt c cs' b (an) (L n)`
  - `hacc  := fun n => MulVarPolySeam.hornerPoly_lands_accept c cs' b (an) (L n)`
  - `hland` 由 `blockSim_run_full Mh encBlk decBlk · (N n) (cInF n) hhalt` 的 `Classical.choose` 给出
  - `hN : 0 < N n`：`(c::cs').length = cs'.length+1`（rfl）后 `unfold runLenR; omega`
  - `hout`：`OutF n := tap (bz Mh … (iF n) (jF n))`，`PaddedTape` **自反**（`⟨rfl,0,0,by simp,by simp⟩`）
* **后段 Station**：`station_blockSimFin_p Me encBlk decBlk Enc10.decBlk_encBlk
  cInB NB OutB iFB jFB hN hstart hhalt hacc hland hout`，其中
  - `hhalt := fun n => MulVarErasePad.mvEraseFin_noHalt_gen (m n) b (cc n) (hcc n) (P' n)`
  - `hacc  := fun n => MulVarErasePad.mvEraseFin_run_gen …` 的 `.state`（= `4+b` = accept）
  - `hland` 由 `blockSim_run_full Me …` 的 `Classical.choose`；`hN : 0 < NB n`（取 `NB := 1`）
  - `hout`：`OutB n := tap (bz Me … (iFB n) (jFB n))`，自反
* **复合**：`MulVarStationWire.mulVar_comp_station hFront hBack`
  （或 `MulVarPolyAssemble.mulPoly_station_block encBlk decBlk hFront hBack`），
  步数 `fun n => (11*N n + 1) + 1 + (11*mvEraseSteps (m n) b + 1)`。
* **`mulVarPoly_final`**：对上面复合 Station 用 `MulVarPolyAssemble.mulPoly_run`
  （`Station` 两条 ⇒ `∃ L a R, run (p+1+q) … = ⟨accept,L,a,R⟩ ∧ PaddedTape (Out n) ⟨L,a,R⟩`），
  再补「四次步数界」（`mulVar` 路线已有的四次界在 `MulVarStationWire.mvSteps` 一带）+ 出口带形。

## 7. 口径

* 公理目标仍 ⊆ `{propext, Classical.choice, Quot.sound}`（`Classical.choose` 取 `iF/jF` 会用到 `choice`）。
* 零 sorry / 零 admit。绝不写假定理 ⇒ 条件版必须**显式**带 `hIJ`；无前提版必须走 (B)。
* gate：`export PATH="$HOME/.elan/bin:$PATH"; nice -n 10 lake env lean PvsNP/MulVarPolyFinal.lean`。
* 缺 olean 先 `-o`：`MulVarErasePad.olean` 依赖 `MulVarPolyStationFix.olean`（L203 NOTES 已记）。

---

## 8. L210 追加更正（路线 B 的两处修正，下一卡必读）

1. **`NB` 不是 1，而是 `mvEraseSteps (m n) b`。** `station_*` 模板把「入口补白」与「模拟步数」
   绑成同一个参数：入口补 `P`、跑 `11*N` 步，且 `blockSim_run_aux` 要求 `P ≥ N`。
   后段要跑到 `accept = 4+b`，必须 `N = mvEraseSteps (m n) b`，于是入口补白 `NB = mvEraseSteps`。
   §4 里「取 `NB := 1`」只在 `N` 能自由取时才成立，实际不行。
2. **所以前段补白要抬到 `N + NB + 1`（不是 `N+1`），且前段 `hout` 不是 `PaddedTape` 加宽而是
   两段块带*逐字相等***（`p = q = 0`）：
   * 左：`hz^blankR ++ L ++ hz^iF = hz :: (hz^{blankR-1} ++ L ++ hz^{iF-NB}) ++ hz^NB`
   * 右：前段 `out.right ++ hz^jF` 与后段 `right ++ hz^NB` 逐字相等（`m := valR`，`cc := jF+1-NB`，需 `jF ≥ NB`）
   * 头：`valR = 0` 时 `hx`，否则 `hw`（两边同形）。
   由 `blockSim_run_aux Mh … (N+NB+1) N` 免费得 `iF, jF ≥ NB+1`。
3. **已落地**（`PvsNP/MulVarPolyFinal2.lean`，gate 零错）：
   `blockSimFin_*_succ`（`N+1` 版）、`blockSimFin_*_pad`（一般 `P ≥ N` 版 + `Station` 模板）、
   `hornerPoly_front_station` / `mvEraseFin_back_station`（`hstart/hhalt/hacc` 全部填死，
   只剩 `hland`/`hout`）、以及 `cfS_left_rep` / `cfS_head_rep` / `runF_shape`。
4. **剩余下一步**（纯列表代数，不需再探索结构）：`cfS` 右尾公式（`m=0` / `m≥1` 两支）、
   `align_left`、右带对齐、`hland`（两段各用 `Classical.choose` 取 `iF,jF,iFB,jFB`），
   再 `mulPoly_station_block` 复合 + `mulPoly_run` 出 `mulVarPoly_final`。
   ⚠️ `runLenR` 的四次界需要系数上界（`pc` 取值无约束），与 `meSteps_le_four` 不同源。
