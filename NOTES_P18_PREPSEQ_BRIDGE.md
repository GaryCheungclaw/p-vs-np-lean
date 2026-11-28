# P18 第四棒：`BridgeH`（prep 出口 → 计数相入口的桥；方向①的结论 + `wallTM`）

起点 `572add2`（P20 RearmH，全绿）→ 本轮新增 `PvsNP/BridgeH.lean`，全量 3332 jobs 绿。
零 `sorry`、零 `admit`；新文件只 import（`CntRefill3H` / `SkipMulTM` / `NoHaltExtra`），未改任何已绿件
（除 `PvsNP.lean` 加一行 import）。

## 0. 接的缺口（UB3 报告）

`PrepSeqH.prepRun_run` 出口 = `⟨·, S.reverse ++ hz^N ++ L0, hs, hm :: T⟩`（左带非空、头压 `hs`），
`prepRun_run` 的下游 `cntRefill3Seq_run` 入口 = `⟨1, [], hw, hw^q ho hw^m ho hw^g ho T⟩`（左带空、头压 `hw`）。
两侧带子不连续，`TM.seq` 接不上。

## 1. 🔴 第一步的结论：下游到底吃哪种墙、计数器在哪一侧（用 grep 逐条核实）

| 事实 | 出处（行号实测） |
|---|---|
| `skipMulTM`（= 计数相 + 跳项相）入口：`⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH tbl ++ rest⟩` | `SkipMulTM.lean:440-443`（`skipMulTM_run`） |
| 计数相对**左带**归纳：`⟨2c+1, v ++ (hctr :: L0), g0, t⟩`，`v` 只含 `hw`/`hz` | `SkipMulTM.lean:261-264`（`countAux`） |
| 只有撞 `hm` 墙才转身：`dA_wall : δ (2c+1) hctr = (2c, hctr, right)` | `SkipMulTM.lean:206-213` |
| `hz` 被当**分隔符**擦成 `hx`、计数不变、继续左移 ⇒ 没有 `hm` 墙会一路数下去 | `SkipMulTM.lean:199-205`（`dA_sep`） |
| 每读一个 `hw` 状态 `+3` ⇒ 计数器**平铺 `hw^N`** 也完全够用（`countAux` 对任意 `hw/hz` 串成立，`nH` 只数 `hw` 个数） | `SkipMulTM.lean:191-198`（`dA_hw`）、`:136`（`nH_cntRev`） |
| 真正的回合入口 `cfgIn` 也是这个形：`cntRev q m g ++ (hctr :: c0 :: C ++ hs :: L1)`，头 `hz` | `NOTES_P14_PLAN.md` §"出口/入口" |
| `cntRefill3` 出口：`⟨0, [], hz, hw^N ++ hz :: (hz^(q+m+2) ho :: T)⟩` ⇒ 计数器在**右带**、左带**空** | `CntRefill3H.lean:297-300`（`c3Out`） |
| `lwTM` 的方向是**左 → 右**（`⟨1, hw^n ++ B, hz, T⟩ ↦ ⟨0, [], hz, hw^n ++ hz :: T⟩`） | `CntRefill3H.lean:169-172`（`lw_run`） |
| `moveBlk` 出口：`⟨0, hw^N ++ [hz], hz, hz^(q+m+2) ho :: T⟩` ⇒ 计数器在**左带**、头已在 `hz` | `CntRefill3H.lean:287-289`（`c3MbOut`） |

**结论**：下游（`skipMul` / `cfgIn`）要的是 **计数器在左带 + 头压 `hz` + 计数器块末端有 `hm` 墙**；
`cntRefill3` 收尾那台 `lwTM` 把计数器推去右带，**方向正好相反**。

⇒ 走 **§2.2 的方向 ①**：停在 `moveBlk` 出口，`hw^N` 留左带（`lwTM` 不进这条链）；
**但要补一条修正**：`moveBlk` 出口左带末端是 `[hz]` 而不是 `hm`，`skipMul` 的计数相会把它当分隔符
一直数下去（`dA_sep`）⇒ 必须把末端那格 `hz` 改写成 `hm`。方向 ②（补两台搬移件：右→左搬块 + 写墙）
因方向 ① 只需一台即可，且 `cntRefill3`/`lwTM` 已绿不动，故选 ①/一台。

## 2. 交付：`wallTM`（本轮那一台）+ 对接定理

```lean
def wallδ : ℕ → ΓH → ℕ × ΓH × Dir
-- 1 起步左移；2 在 hw 块里左移（读非 hw ⇒ 写 hm、转 3、右移）；3 在 hw 块里右移（读非 hw ⇒ 停机）
def wallTM : TM ℕ ΓH   -- start 1 / accept 0 / reject 4 / blank hz
```

| # | 定理 | 内容 |
|---|---|---|
| 单步 | `wall_kick` / `wall_lstep` / `wall_write` / `wall_rstep` / `wall_halt` | 四类转移各一条（`simp [TM.step, TM.halted, TM.move, wallTM, wallδ]`，照 `lwTM` 的写法） |
| 走段 | `wall_lwalk` | `j+1` 步从「右端 `hw`」落到末端 `hz`，右带多 `j+1` 格 `hw` |
| 走段 | `wall_rwalk` | `j+1` 步从「写 `hm` 后的 `hw`」回到原位 `hz` |
| **主** | `wall_run` | `run (2n+3) ⟨1, hw^n ++ (hz :: L0), hz, R⟩ = ⟨0, hw^n ++ (hm :: L0), hz, R⟩` |
| 中间 | `wall_mid` | `run (n+2) c = ⟨3, hm :: L0, hw, hw^(n-1) ++ (hz :: R)⟩`（`n ≥ 1`，`wall_noHalt` 的分段点） |
| **不停机** | `wall_noHalt` | `NoHalt wallTM c (2n+3)` —— 四段：`nohalt`（kick, 态 1）/ `run_state_walkL`（左走, 态 2）/ 写墙（态 2）/ `run_state_walkR`（右走, 态 3） |
| 空间 | `wall_space` | 带长**净 `+0`**（左带走一格、右带补一格） |
| **对接** | `wall_from_mbOut` | `run (2N+3) (wallIn q m g T) = wallOut q m g T`，`N = q*m+g`，逐字接 `CntRefill3H.c3MbOut` |
| 缝 | `wall_tape` | `TapeEq (c3MbOut q m g T) (wallIn q m g T) := ⟨rfl, rfl, rfl⟩` |
| **下游** | `wall_countRun` | `skipMulTM.run (n+1) ⟨1, hw^n ++ (hctr :: L0), hz, R⟩ = ⟨2*(3n)+1, L0, hctr, hx^(n+1) ++ R⟩`（`countAux` 特化） |
| **下游** | `wall_then_count` | `wallOut` 直接喂 `skipMulTM` 的计数相（`q*m+g+1` 步） |
| 实例 | `demo_run` / `demo_run_zero` | `decide`：`n=2`（7 步）、`n=0`（3 步） |

出口逐字（这就是下一步要的）：
`⟨0, hw^(q*m+g) ++ [hctr], hz, hz^(q+m+2) ho :: T⟩` —— 与 `countAux` 的入口
`⟨2*0+1, v ++ (hctr :: L0), g0, t⟩`（`v := hw^N`, `L0 := []`, `g0 := hz`）逐字对上，
`wall_countRun` 就是这条吻合的形式化，`wall_then_count` 把它接到 `c3MbOut` 之后。

## 3. 坑（下次照抄）

1. `List.replicate_succ` 的 `n`/`a` **都是隐式**：要写 `List.replicate_succ (n := k) (a := hw)`。
2. 归纳 `wall_lwalk`/`wall_rwalk` 时 `R`（或 `L`）必须 `generalizing`，否则 `ih` 吃不了 `hw :: R`。
3. `simpa using step_lemma` 在这里会失败（`simp` 先把 `run 1 c` 归一成 `run 1 c`、不展开成 `step`）：
   直接 `show wallTM.run 1 c = … ; exact step_lemma …` 即可（`run 1 = step` 是 defeq，`exact` 能吃）。
4. `k+1+1` vs `1+(k+1)`：`rep_cons_rep` 给前者、目标里是后者 ⇒ 末尾补
   `rw [show k+1+1 = 1+(k+1) from by omega]`。
5. `hctr` 是 `SkipDyn.hctr`（`abbrev := hm`），`SkipMul` 里也是 `open … (hctr)`；
   在本文件 `open PvsNP.SkipDyn (hctr)` 后 `[hctr]` 与 `[hm]` 逐字相同（`wall_from_mbOut` 靠这条）。
6. `reject` 设成 `0`（与 `skipMulTM` 同惯例）：`TM.halted_iff_state_zero` 才能直接用于 `wall_noHalt`；
   否则 `halted ↔ state ∈ {0,4}`，得多带一条。
7. `run_state_walkL/R` 的步数界是 `pre.length + 1`，`pre.length` 不会自动算：`(by omega)` 会挂，
   要写 `(by simp only [List.length_replicate]; omega)`。

## 4. 还差什么（下一棒）

1. ~~`wall_noHalt`~~ **已补**（本轮第二次 commit）：`NoHalt wallTM c (2n+3)`，分段点用 `wall_mid`。
   ⇒ 本机已具备 `seq` 串接的前置条件（只需再接上/下游的不停机引理）。
2. **prep 出口 → `mulTape` 入口的 (c) 段**（P14 对账的第 2/3/5 条）：`S.reverse ++ hz^N ++ L0` 里的
   `q,m,g` 三块要搬回右带 `hw^q ho hw^m ho hw^g ho`、左带要清空 —— 这是**真正的大件**（跨块搬运 +
   `hs → c0` + 走到计数器位），需要一条按 `ho` 分块、状态里记块号的搬移机。本轮的 `wallTM`
   是它后面**必接**的一台（`mulTape ▸ srTM ▸ moveBlk ▸ wallTM`），先把这一段钉死了。
3. `cntRefill3` 走方向 ① 时**不要** `lwTM`；若哪天要给 `stampTM`（右带形）用，`cntRefill3_run`
   原样保留即可，两条路并存不冲突。
4. 步数账：`N = q*m+g` 时整条 = `mulTape_steps (≤ 100*(q*m+q+m+2)^4) + 1 + moveBlk_steps + (2N+3) + (N+1)`
   （最后一截是计数相）；多项式，没问题，等 (c) 段落定再打包。

## 5. 状态

* `lake build PvsNP.BridgeH` ✅ / `lake build PvsNP` ✅；`PvsNP.lean` 已挂 import（紧跟 `PrepSeqH`）。
* `Audit.lean` 已加 P18 段（8 条定理）。
* 未动任何已绿文件（除 `PvsNP.lean` 一行 import）。
