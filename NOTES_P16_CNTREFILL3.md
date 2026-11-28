# P16 第二棒：`CntRefill3H`（`lwTM` 清场 + ① `addG` + ② `cntRefill3`）

起点 `64936cf` → 终点 `b4c40e4`。`lake build PvsNP.CntRefill3H` ✅、`lake build PvsNP` ✅。
零 sorry / 零 admit；`#print axioms`：`propext, Quot.sound`（`Classical.choice` 只经
`mulTape_run` / `moveBlk_run` 既有引理间接进来，和仓库现状一致）。

## 0. 🔴 先纠正上一棒的一条结论（已写进 `NOTES_P16_PREP.md` 顶部）

`NOTES_P16_PREP.md` ② 的「直接上 `cntRefillH`（`N` 进 `start`）」**不成立**：
`codeOracle2` 的 `s : SpaceDecider` 是从查询串里解出来的（`CodeOracleRoute.lean:99` +
`codeQuery`），所以 `q`（状态数）、`m`（带数）、`g`（头位置）**随输入变化**，
不能当状态参数 ⇒ 一致性是硬要求，`mulTape` 那条路必须走完。

仍然可用的东西（别一起扔掉）：
* `CntRefillH.stamp_countRun`：把 `hw^N` 当计数块喂 `skipMul` 的**计数相**，`N+1` 步后
  状态/左带/读头与喂 `cntRev` 逐字相同 —— 这是「冲压块可替换 `cntRev`」的形式化；
* `CntRefillH.cntRefill_count_matches`：同上，给整机版的接口。

## 1. 交付（全部在 `PvsNP/CntRefill3H.lean`，新文件）

### 1.1 `TapeEq`：只比带子，不比状态

```lean
def TapeEq (c : Cfg Q ΓH) (c' : Cfg Q' ΓH) : Prop :=
  c.left = c'.left ∧ c.head = c'.head ∧ c.right = c'.right
```

`seq` 的接缝本来就是「状态换、带子不动」。所以三段串接写成「每段自己的 `run` 定理
（各自起始状态）+ `TapeEq` 缝」。本文件的三条缝全是 `⟨rfl, rfl, rfl⟩`（**逐字**，
没有 `simp`、没有隐式转换）。

### 1.2 `srTM`：右移一格（缝 1）

```lean
teorem sr_run (x R) : srTM.run 1 ⟨1, [], hz, x :: R⟩ = ⟨0, [hz], x, R⟩
theorem sr_run_rep (n) (1 ≤ n) (R) :
  srTM.run 1 ⟨1, [], hz, List.replicate n hw ++ R⟩
    = ⟨0, [hz], hw, List.replicate (n-1) hw ++ R⟩
```

要点：`mulTape` 出口的头压在乘积块**左侧那格 `hz`** 上、左带空；`moveBlk` 入口要求
头**在块内第一格**。右移一格正好，代价是左带留下那格 `hz`（见 1.3 为什么要吃两种底）。

### 1.3 `lwTM`：左走清场（本文件的新机器，无参数）

状态：`1` 起步（头在块右侧 `hz` 上，左移一格）、`2` 在块里左移（读 `hz` 即到最左端，
停机）、`0` 停机、`3` 占位 `reject`。

```lean
theorem lw_run (B) (hB : B = [] ∨ B = [hz]) (n) (T) :        -- ◀ 两种底通吃
  lwTM.run (n + 2) ⟨1, List.replicate n hw ++ B, hz, T⟩
    = ⟨0, [], hz, List.replicate n hw ++ hz :: T⟩

theorem lw_steps  / lw_space  (B = [])   : 带长恰 +1
theorem lw_space_one (B = [hz])          : 带长一点不长（+0）
```

**书写经验**（下次照抄）：
1. 单步引理用 `simp [TM.step, TM.halted, TM.move, lwTM, lwδ]` 一把过，**别**学
   `CntRefillH` 的 `unfold TM.step; rw [if_neg]`（在「`δ` 是 `match` 出来的」
   情况下 `rw` 匹配不上，本次踩到：`lwδ s g` 的模式在目标里长成
   `match lwTM.δ s g with | (s,a,d) => …`）。
2. `run 1 c` 与 `step c` **定义相同**，所以 `from lw_kick_cons …` 可以直接喂给
   形如 `run 1 … = …` 的 `show`。
3. `List.replicate (k+1) x` 与 `x :: List.replicate k x` 定义相同，但 `rw` 的模式匹配
   **看不出来** ⇒ 先把目标里的 `replicate (k+1)` 用 `rw [List.replicate_succ, List.cons_append]`
   摊开，再 `rw` 具体引理；摊开会同时改到**目标右边**，末尾补一句 `rfl` 收掉。
4. `cellCount` 的算术：`show` 成 `[] .length + 1 + …` 显式形再 `omega`。
   （我第一次把 `lw` 的空间写成 `+2`，实际 `+1`：起步那步左带 −1、右带 +1，不增不减。）

### 1.4 ① `addG_run`

```lean
theorem addG_run (Q q m g) (1≤Q) (1≤q) (1≤m) (1≤g) (L0 T) (hL0 : L0 = [] ∨ L0 = [hz]) :
    moveBlk.run (moveBlkSteps Q q m g) (mbIn Q q m g L0 T) = mbOut Q q m g L0 T
  ∧ TapeEq (mbOut Q q m g L0 T) ⟨1, hw^(Q+g) ++ L0, hz, hz^(q+m+2) ho :: T⟩
  ∧ lwTM.run (Q+g+2) ⟨1, hw^(Q+g) ++ L0, hz, hz^(q+m+2) ho :: T⟩
      = ⟨0, [], hz, hw^(Q+g) ++ hz :: (hz^(q+m+2) ho :: T)⟩
```

即「把 `hw^Q` 与 `hw^g` 相加（`moveBlk` 本体）+ 摆成清场后的入口形」。
`mbIn/mbOut` 就是 `moveBlk_run_pretty` 的两头，本文件只是把它接到 `lwTM` 上。

### 1.5 ② `cntRefill3_run`（三段真跑 + 1 步缝）

```lean
theorem cntRefill3_run (q m g) (1≤q) (1≤m) (1≤g) (T) :
  ∃ t1,
    mulTape.run t1 (c3In q m g T) = c3MulOut q m g T          -- 段 1：自己数 q*m
  ∧ TapeEq (c3MulOut …) (c3SrIn …)
  ∧ srTM.run 1 (c3SrIn …) = c3SrOut …                       -- 缝：右移一格
  ∧ TapeEq (c3SrOut …) (c3MbIn …)
  ∧ moveBlk.run (moveBlkSteps (q*m) q m g) (c3MbIn …) = c3MbOut …   -- 段 2：hw^g 并进乘积块
  ∧ TapeEq (c3MbOut …) (c3LwIn …)
  ∧ lwTM.run (q*m+g+2) (c3LwIn …) = c3Out …                 -- 段 3：清场
```

入口 / 出口（逐字）：

```
入口  ⟨1, [], hw, hw^q ho hw^m ho hw^g ho T⟩
出口  ⟨0, [], hz, hw^(q*m+g) ++ hz :: (hz^(q+m+2) ++ ho :: T)⟩
```

`c3In / c3MulOut / c3SrIn / c3SrOut / c3MbIn / c3MbOut / c3LwIn / c3Out` 都是命名格局，
接缝三条 `c3_tape1/2/3 : TapeEq … := ⟨rfl, rfl, rfl⟩`。

## 2. 🔴 两个卡点（下一棒先读这段再动手）

### 2.1 `seq` 复合体的阻塞点：`moveBlk_noHalt`（+ `mulTape_noHalt`、`lw_noHalt`）

`TM.seq` 的 `seq_run_accept_from'`（`PvsNP/Seq.lean:253`）要求前段**沿途一步不停机**：

```
∀ i < t, (M.run i c).state ≠ M.accept ∧ … ≠ M.reject
```

`mulTape` / `moveBlk` 都**没有** `_noHalt`（`PrepClose.stepHTM_noHalt` 是为 `stepHTM` 单独
重放证明体做的，不能通用）。所以本轮只能交格局级串接。

**推荐做法（省时、可分段 commit）**：把 `moveBlk_run` 的 15 段 `rw` 链拆成 15 个
**命名中间格局引理**（每段一条 `moveBlk.run k ⟨…⟩ = ⟨…⟩`），然后 `noHalt` 就是
「每段中间格局的 `state` 显式给出、逐段 `by decide`/`by simp` 判 ≠ 0」——纯书写量。
`mulTape` 那边同理，但它已经有 `init_phase / inner_loop_le / round_step / chain /
final_phase` 的分段（`MulOnTapeH.lean` §6–§7），可以复用这些引理的**入口出口**而不必重证。

代价估计：`moveBlk_noHalt` 一条棒；`mulTape_noHalt` 半条（外循环 `chain` 的归纳要给
「每轮入口状态 ≠ 0」）。

### 2.2 ⚠️ 几何问题：`lwTM` 这一步到底要不要？（**下游入口需先确认**）

任务卡要的出口是「左带空 + 头在最左格 + 右带 `hw^(q*m+g) :: T`」，本文件按卡交了。
但**如果下游是 `SkipMul.skipMulTM`（P11 的计数相）**，它的入口是

```
⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH tbl ++ rest⟩      -- hm = hctr（SkipDynTM.lean:67）
```

即**计数器在左带、`hm` 紧挨在读头左边、读头压 `hz`**——和 `lwTM` 的出口正好是镜像。
那种情况下正确的接法是：

* 段 1 `mulTape` → 缝 `srTM` → 段 2 `moveBlk`，**到此为止**：
  `moveBlk` 出口 `⟨0, hw^(q*m+g) ++ L0, hz, hz^(q+m+2) ho :: T⟩`（`L0 = [hz]` 时左带是
  `hw^N ++ [hz]`）已经是「计数器在左带 + 一格非 `hw` 墙在读头左边」的形状，
  只差墙的符号是 `hz` 而不是 `hm`（`skipMul` 的计数相是「读非 `hw` 就停」，`hz` 也认）；
* 若必须逐字 `hm`，再加**一格写**（把读头左边那格 `hz` 改成 `hm`，1 步、1 个状态）；
* 另外 `hw^N`（`N = q*m+g`）与 `cntRev q m g`（长度 `g+1+q*(m+1)`）**格子数不同**，
  所以整机步数不能照抄 `cntSteps q m g`；`CntRefillH.stamp_countRun` /
  `cntRefill_count_matches` 给的正是「换成 `hw^N` 后状态/左带/读头不变」，
  下游要么改用 `N+1` 步的变体，要么先做这一步对齐。

⇒ **下一棒开工第一件事**：`#check` 下游到底吃哪个入口形（`InterpRound` 侧），再决定
`lwTM` 是保留、还是换成「写一格 `hm`」的小段。两条路的证明都已经在本文件里了。

## 3. ③ `prepLoopTM` 没做（有意）

`phaseTM → skipTraceTM → revCellsH → cntRefill3` 的串接依赖 §2.1 的 `_noHalt`，
在 `moveBlk_noHalt` 补上之前串了也证不出 `_run`。已确认的三段状态类型（照抄
`NOTES_P16_PREP.md` ③，未变）：

| 段 | 机器 | 状态类型 | 关键引理 |
|---|---|---|---|
| ① rename | `RoundH.phaseTM` | `QT` | `phaseTM_run`（1 步、带子不动） |
| ② 跳弃置区 | `CarrierH.skipTraceTM N` | `ℕ` | `skipTrace_run` / `skipTrace_noHalt` / `skipTrace_space` |
| ③ 格串搬左 | `RevCellsH.revTM` | `QH = Option (ℕ × ΓH)` | `walk_swap` / `walk_swap_noHalt` |
| ④ 重灌 | 本文件 `mulTape→srTM→moveBlk→lwTM` | `ℕ`（四段） | `cntRefill3_run`（格局级） |

命名坑照旧：`prepTM` 已被 `PvsNP/PrepTM.lean:27` 占用（`TM (Fin 4) Γ₅`，老链 Chain2 用），
新回合链请另起名。

## 4. 覆盖范围 / 未覆盖

* 全部定理要求 `1 ≤ q`、`1 ≤ m`、`1 ≤ g`（`moveBlk` 的入口形需要三块都非空），
  且 `q*m ≥ 1`（由前两条自动）。
* **`g = 0` 没做**（`hw^0` 空块 ⇒ `moveBlk` 入口形塌掉，需要一条变体：
  乘积块直接接 `ho`）。若布局能保证 `g ≥ 1`（机器头位置 ≥ 1）就不必补；
  否则补一条 `moveBlk_run_g0`（擦 `hx` + 两块，规模约 `moveBlk` 的一半）。
* 时间账：`cntRefill3` 总步数 `t1 + 1 + moveBlkSteps(q*m,q,m,g) + (q*m+g+2)`，
  `mulTape` 的 `t1 ≤ 100*(q*m+q+m+2)^4`（`mulTape_steps`）。足够多项式，没有单独打包成
  `cntRefill3_steps`——等 §2.2 的接法定下来再包，免得白写。

## 5. 状态

* `lake build PvsNP.CntRefill3H` ✅ / `lake build PvsNP` ✅（umbrella 已挂 `import PvsNP.CntRefill3H`，
  紧跟 `import PvsNP.MoveBlkH`）
* 未动任何已绿文件（除 `PvsNP.lean` 加一行 import）。
