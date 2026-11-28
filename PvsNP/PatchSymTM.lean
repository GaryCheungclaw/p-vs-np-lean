import PvsNP.ApplyTM
import PvsNP.ApplyTMSafe
import PvsNP.ApplyCompose
import PvsNP.SpaceBound

/-!
# S4 `patchSymTM`：写符号 + 挪头标（哨兵口径，定稿）

`PatchSymTM` 是 `applyTM` 的**定稿外壳**：机器本体一字不动（`applyTM` 已绿），
本文件补三件卡片要求而 `ApplyTM` 没单独交付的东西：

1. **设计决策写死**（§0：为什么用哨兵而不是记距离，以及谁会踩坏它）；
2. **`decide` 三实例语义自检**（§4：`left / stay / right` 各跑一台具体机器，
   出口逐字断言 —— 先做这一步，它验的是「哨兵唯一 + 格宽不变」这套布局真的可执行）；
3. **步数闭式 + 空间界**（§3/§5：`2S + 2W + {5,4,4}` 与
   `∀ t ≤ T, totalLen ≤ 入口 + T`，复用 `SpaceBound.run_totalLen_le`）。

入口/出口用**现有构造子**写：`ApplyCompose.handSt ∘ Lookup.cfH`（`cfH` 展开即
`⟨q, L, a, r⟩`，与 `ApplyTM` 的入口形状逐字相同；见 §2 的 `patchSym_entry`）。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。

---

## §0 设计决策：哨兵（`hhd = 6`），不记距离

`read3TM` / `s1cTailTM` 的出口在**表段尾部**（物理右侧），要改写的格子在**配置段**
（左带更里面），中间隔着计数器墙 `hm` 与整段表项区。两条路：

| | 记距离 | 哨兵（**选这条**） |
|---|---|---|
| 做法 | `read3` 那趟把「走了多少格」记在一元段里，回来按距离走 | 头格占位写 `hhd`，回程「撞到即停」 |
| 驻留数据 | 一元距离必须活过 `cbTM` + `cfgWalk` 两趟 | 无（写完即被覆盖掉） |
| 对已绿件的义务 | 要给 `CarryBack*` 加一条「别踩那段距离」的新不变式 | 零 |
| 步数 | 每格一个减计数器相位 ⇒ 常数更大 | `S + 2` 步直达，无计数器相位 |
| 参数依赖 | 需要 `S`（配置段长度）在入口已知 | 不需要，撞到即停 |

三条理由说到底一句话：**距离是「活着的数据」，哨兵是「结构自带的」**。
`cbTM` 会把 `hm` 左边整段倒到右带（`ApplyCompose.cfgWalk`），任何驻留在一元段里的
距离都得在那一趟里保持不动 —— 那是给已绿的 `CarryBack*` 追加上下文，不是本块该付的成本。

### 谁会踩坏哨兵（边界条件，全部机器检查）

1. **`hhd` 必须全带唯一**：`hhd = 6 ∉ {hz=0, ho=1, hx=3, hm=7, hw=8, hs=9}`
   （表项区 / 擦痕 / 计数器 / 两道墙都不用 `6`），也不在副本区
   `{hw, embW=2, embY=4, hs}` 与旧头带 `{hy=5, hk1=2, hk2=4}` 里。见 §1 的 `decide` 引理。
2. **扫描不许越过 `hm`**：入口右带形如 `配置段 ++ hm :: rest`，而 `scan` 撞到 `hhd`
   的那一步立刻转 `wr`（`dScanHit`），所以到不了 `hm`；`hm` 右边即便有同形符号也不可能被当成头标。
3. **旧哨兵必须被销毁**：`wr` 相位写的是 `cell W g'`（占位 = `hz`），且 `g' ∈ {ho, hz}`
   ⇒ 任何一步**跑完之后**带上恰有一个 `hhd`（`stay` 情形是原地写回 `hhd`）。
   「跑到一半留下两个哨兵」这种中间态不会成为停机态：`ApplyTMSafe` 三条
   `applyTM_safe_*` 证明终点前不停机（唯一的停机读是 `home` 读到 `hs`）。
4. **唯一的破坏方式**：让配置段里出现第二个 `6`。流水线里除本机外只有
   `writeR`（写 `ho/hz`）与 `cbTM`（写 `hw/ho/hz`）会碰配置段附近 ⇒ 结构上不会。
   谁将来要在配置段里新加字形，必须回来改 §1 的清单。
-/

namespace PvsNP
namespace PatchSym

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.SpaceBound (totalLen run_totalLen_le)

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 哨兵的唯一性清单（全部 `decide`） -/

/-- 头标就是 `ΓH` 的 `6`。 -/
theorem hhd_eq : hhd = (6 : ΓH) := rfl

/-- 表项区 / 擦痕 / 计数器 / 两道墙都不含 `hhd`。 -/
theorem hhd_ne_all : hhd ≠ hz ∧ hhd ≠ ho ∧ hhd ≠ hx ∧ hhd ≠ hm ∧ hhd ≠ hw ∧ hhd ≠ hs := by
  decide

/-- 副本区（`hw`, `embW = 2`, `embY = 4`, `hs`）不含 `hhd`。 -/
theorem hhd_ne_copy : hhd ≠ hw ∧ hhd ≠ (2 : ΓH) ∧ hhd ≠ (4 : ΓH) ∧ hhd ≠ hs := by
  decide

/-- 旧头带（`hy = 5`, `hk1 = 2`, `hk2 = 4`）不含 `hhd`。 -/
theorem hhd_ne_head : hhd ≠ (5 : ΓH) ∧ hhd ≠ (2 : ΓH) ∧ hhd ≠ (4 : ΓH) := by
  decide

/-- 格子字母表只有 `{hz, ho}`：所以扫描在配置段里只可能撞到真哨兵。 -/
theorem hhd_ne_cellSym (g : ΓH) (h : g = hz ∨ g = ho) : g ≠ hhd := by
  rcases h with rfl | rfl
  · exact fun hh => hhd_ne_all.1 hh.symm
  · exact fun hh => hhd_ne_all.2.1 hh.symm

/-! ## 2. 机器与入口形状 -/

/-- **S4 机**：`W` 是格宽，`g'` 是待写符号（`0 = hz`、`1 = ho`），`d` 是头标挪向。

定义上就是 `ApplyTM` 的 `applyTM`（不改机器，只给流水线一个稳定名字）。 -/
abbrev patchSymTM (W g' : ℕ) (d : Dir) : TM ApplyTM.St ΓH := applyTM W g' d

/-- 入口/出口用的构造子：`handSt ∘ cfH`（`cfH` 展开就是 `⟨0, L, a, r⟩`）。 -/
theorem patchSym_entry (L : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨ApplyTM.St.scan, L, a, r⟩ : Cfg ApplyTM.St ΓH)
      = PvsNP.ApplyCompose.handSt ApplyTM.St.scan (PvsNP.HeadTM3.cfH 0 L (a :: r)) := rfl

/-- 出口形状（`halt` 态）。 -/
theorem patchSym_exit (L : List ΓH) (a : ΓH) (r : List ΓH) :
    (⟨ApplyTM.St.halt, L, a, r⟩ : Cfg ApplyTM.St ΓH)
      = PvsNP.ApplyCompose.handSt ApplyTM.St.halt (PvsNP.HeadTM3.cfH 0 L (a :: r)) := rfl

/-! ## 3. 步数闭式（写死，不是 big-O） -/

/-- 主规格步数：`2·S + 2·W + 常量`，常量按方向 `right = 5`、`stay = 4`、`left = 4`。 -/
def patchSymSteps (W : ℕ) (d : Dir) (S : ℕ) : ℕ :=
  match d with
  | Dir.right => 2 * S + 2 * W + 5
  | Dir.stay => 2 * S + 2 * W + 4
  | Dir.left => 2 * S + 2 * W + 4

theorem patchSymSteps_right (W S : ℕ) : patchSymSteps W Dir.right S = 2 * S + 2 * W + 5 := rfl
theorem patchSymSteps_stay (W S : ℕ) : patchSymSteps W Dir.stay S = 2 * S + 2 * W + 4 := rfl
theorem patchSymSteps_left (W S : ℕ) : patchSymSteps W Dir.left S = 2 * S + 2 * W + 4 := rfl

/-- 小实例的闭式落地（`S = 4`, `W = 4`）。 -/
theorem patchSymSteps_right_ex : patchSymSteps 4 Dir.right 4 = 21 := by decide
theorem patchSymSteps_stay_ex : patchSymSteps 4 Dir.stay 4 = 20 := by decide
theorem patchSymSteps_left_ex : patchSymSteps 4 Dir.left 8 = 28 := by decide

/-! ## 4. 主规格（三向逐字）+ `decide` 语义自检 -/

/-- **右移**：把 `headcell W v` 写成 `cell W g'`，头标挪到下一格（`headcell W u`）。
`S := |cellsL|`（头格左边的符号数）。 -/
theorem patchSym_run_right (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (patchSymTM W g' Dir.right).run (patchSymSteps W Dir.right (cellsOf W vsL).length)
      ⟨ApplyTM.St.scan, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨ApplyTM.St.halt, L1, hs,
        cellsOf W vsL ++ cell W g' ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ :=
  applyTM_right W g' v u vsL vsR L1 rest hW hWg hv

/-- **原地**：写 `g'`，头标留在本格（`headcell W g'`）。 -/
theorem patchSym_run_stay (W g' v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) :
    (patchSymTM W g' Dir.stay).run (patchSymSteps W Dir.stay (cellsOf W vsL).length)
      ⟨ApplyTM.St.scan, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨ApplyTM.St.halt, L1, hs,
        cellsOf W vsL ++ headcell W g' ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ :=
  applyTM_stay W g' v u vsL vsR L1 rest hW hWg hv

/-- **左移**：写 `g'`，头标挪到**上一格**（`headcell W w`）。要求左边至少一格。 -/
theorem patchSym_run_left (W g' v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g' + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W)
    (hne0 : vsL' ≠ []) :
    (patchSymTM W g' Dir.left).run (patchSymSteps W Dir.left (cellsOf W (vsL' ++ [w])).length)
      ⟨ApplyTM.St.scan, L1, hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨ApplyTM.St.halt, L1, hs,
        cellsOf W vsL' ++ headcell W w ++ cell W g' ++ cell W u
          ++ cellsOf W vsR ++ hm :: rest⟩ :=
  applyTM_left W g' v u w vsL' vsR L1 rest hW hWg hv hw hne0

/-! ### 4.1 `decide` 三实例（真跑一台具体机器，出口逐字）

参数固定：`W = 4`、`g' = ho = 1`、`v = 0`、`u = 0`、`hm` 收尾。
（`W = 4` 保证 `g' + 3 ≤ W` 与 `v + 2 ≤ W` 都成立。） -/

/-- 右移实例：`[cell 0] headcell 0 cell 0` → `[cell 0] cell 1 headcell 0`，21 步。 -/
theorem patchSym_ex_right :
    (patchSymTM 4 1 Dir.right).run 21
      ⟨ApplyTM.St.scan, [], hs, cellsOf 4 [0] ++ headcell 4 0 ++ cell 4 0 ++ [hm]⟩
    = ⟨ApplyTM.St.halt, [], hs, cellsOf 4 [0] ++ cell 4 1 ++ headcell 4 0 ++ [hm]⟩ := by
  decide

/-- 原地实例：`headcell 0` → `headcell 1`，20 步。 -/
theorem patchSym_ex_stay :
    (patchSymTM 4 1 Dir.stay).run 20
      ⟨ApplyTM.St.scan, [], hs, cellsOf 4 [0] ++ headcell 4 0 ++ cell 4 0 ++ [hm]⟩
    = ⟨ApplyTM.St.halt, [], hs, cellsOf 4 [0] ++ headcell 4 1 ++ cell 4 0 ++ [hm]⟩ := by
  decide

/-- 左移实例：头标落到左边那格（值 `0`），28 步。 -/
theorem patchSym_ex_left :
    (patchSymTM 4 1 Dir.left).run 28
      ⟨ApplyTM.St.scan, [], hs, cellsOf 4 [0] ++ headcell 4 0 ++ cell 4 0 ++ [hm]⟩
    = ⟨ApplyTM.St.halt, [], hs, headcell 4 0 ++ cell 4 1 ++ cell 4 0 ++ [hm]⟩ := by
  decide

/-! ## 5. 空间界（`totalLen` 每步至多 `+1`，整趟 `≤ 入口 + T`） -/

/-- **通用空间界**：跑 `t ≤ T` 步，带长 `≤ 入口带长 + T`。 -/
theorem patchSym_space (W g' : ℕ) (d : Dir) (T : ℕ) (e : Cfg ApplyTM.St ΓH) :
    ∀ t, t ≤ T → totalLen ((patchSymTM W g' d).run t e) ≤ totalLen e + T := by
  intro t ht
  have h := run_totalLen_le (patchSymTM W g' d) t e
  omega

/-- 右移主规格的空间界：`T = 2S + 2W + 5`。 -/
theorem patchSym_space_right (W g' S : ℕ) (e : Cfg ApplyTM.St ΓH) :
    ∀ t, t ≤ patchSymSteps W Dir.right S →
      totalLen ((patchSymTM W g' Dir.right).run t e)
        ≤ totalLen e + (2 * S + 2 * W + 5) := by
  intro t ht
  have h := patchSym_space W g' Dir.right (2 * S + 2 * W + 5) e t (by
    simpa [patchSymSteps] using ht)
  simpa using h

/-- 原地主规格的空间界：`T = 2S + 2W + 4`。 -/
theorem patchSym_space_stay (W g' S : ℕ) (e : Cfg ApplyTM.St ΓH) :
    ∀ t, t ≤ patchSymSteps W Dir.stay S →
      totalLen ((patchSymTM W g' Dir.stay).run t e) ≤ totalLen e + (2 * S + 2 * W + 4) := by
  intro t ht
  have h := patchSym_space W g' Dir.stay (2 * S + 2 * W + 4) e t (by
    simpa [patchSymSteps] using ht)
  simpa using h

/-- 左移主规格的空间界：`T = 2S + 2W + 4`。 -/
theorem patchSym_space_left (W g' S : ℕ) (e : Cfg ApplyTM.St ΓH) :
    ∀ t, t ≤ patchSymSteps W Dir.left S →
      totalLen ((patchSymTM W g' Dir.left).run t e) ≤ totalLen e + (2 * S + 2 * W + 4) := by
  intro t ht
  have h := patchSym_space W g' Dir.left (2 * S + 2 * W + 4) e t (by
    simpa [patchSymSteps] using ht)
  simpa using h

end PatchSym
end PvsNP

#print axioms PvsNP.PatchSym.hhd_ne_all
#print axioms PvsNP.PatchSym.patchSym_run_right
#print axioms PvsNP.PatchSym.patchSym_run_stay
#print axioms PvsNP.PatchSym.patchSym_run_left
#print axioms PvsNP.PatchSym.patchSym_ex_right
#print axioms PvsNP.PatchSym.patchSym_ex_stay
#print axioms PvsNP.PatchSym.patchSym_ex_left
#print axioms PvsNP.PatchSym.patchSym_space
#print axioms PvsNP.PatchSym.patchSym_space_right
#print axioms PvsNP.PatchSym.patchSym_space_stay
#print axioms PvsNP.PatchSym.patchSym_space_left
