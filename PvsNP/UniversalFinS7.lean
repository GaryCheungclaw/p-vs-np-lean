import PvsNP.UniversalFinS6

/-!
# L46 · 第 6 段：把「布局级一步」接到 Spec 上（`run_T` + `SimSpecAt` 落地面）

本文件接第 6 段（`PvsNP/UniversalFinS6.lean` 的 `simStepTape4` / `simStepTape4_step`）。
目标是把「布局级一步」升到「机器级 + `T` 步」，并给出 `SimSpecAt` 的落地。

**本文件严格按实情分层（零 sorry / 零假定理）：**

## §1 规范布局 API（成）

`layOfCfg w d dir c`：把配置 `c : Cfg (Fin k) (Fin 3)` 编码成 `layOf` 布局（入口/目标两处
都写 `c` 的状态/头符号，左右带取 `e3` 像，方向字段留 `dir`——解码不看它）。
`decLay4_layOfCfg`：该布局在 `mk4` 前锚下解码 = `cfgSym e3 c`。

## §2 机器级一步（**只在 `dir = stay` 时成**）+ 布局自动回正

`simStepTM4 d := copySpan4 d`，`simStepSteps4 w d := 5·roundSteps w d`。
`simStepTM4_run_tape`：从「起始格局」跑 `simStepSteps4 w d` 步后，**带子逐字 = 落盘布局**
`(layOf …).map f3`（不是只解码相等，而是带子逐字相等——这是「布局回正」的胶水，
第二步能从这条带子接着做）。`simStepTM4_next_stay`：`dir = stay` 时它逐字 = `layStep` 的像；
`simStepTM4_decode_stay`：解码 = `stepByEntry`（落盘）。

## §3 `run_T`：对 `T` 的解码定理（**布局级，全 `dir` 成；机器级只 `stay` 成**）

`run_T`：对任意 `T`，第 `T` 步的布局级一步解码 = `U.run (T+1)` 的配置（全 `dir`）。
它把 `simStepTape4_step` 在 `c := U.run T c₀` 上实例化（`run (T+1) = step (run T)`）。
**诚实分界**：这是**布局级**（纯函数 `layStep`）的 `T` 步；真正的**机器级** `T` 步还差
「把 `layStep` 换成真机 `run`」这一步，见 §5 的障碍。

## §4 `SimSpecAt` 落地（**非有限状态版**成；有限版仍开放）

`simSpecAt_trivial : SimSpecAt SimSt (simTM upspaceOracleC)`——这是 `UniversalSim` 已有的
那台「状态里带内存」的复现机（`Q = SimSt` 无限状态）。`UniversalSpaceSimFin`（有限状态）
**本文件不给**，见 §5。

## §5 诚实障碍：全 `dir` 的**机器级**一步需要第五符号（在现有解码下）

`shiftLeft_run`（S6）要求块被**两处** `mk4` 夹住（`[mk4] block [mk4] rest`）。
而 `layOf` 布局里唯一的 `mk4` 是**最左前锚**（`layOf_map_f3_no_mk4`：布局的 `f3` 像里
一个 `mk4` 都没有）。要在这套**定宽绝对下标**解码（`decLay`，S5b）里**插入**块边界标记，
就会把 `decLay` 读的所有绝对下标整体平移——等于改 `decLay`（已存在文件，禁改）。
所以：**在 4 符号 + 现有定宽解码下，全 `dir` 的机器级一步做不到，缺的是「布局内第二处
边界标记」= 第五符号**。（`NOTES_L22_S6.md` §5 已记：3 符号连一处都不够；4 符号够一处；
要两处得 5 符号 + 重定义布局。）

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivFinS7

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UniversalSim

/-! ## §1 规范布局 API -/

/-- 把配置 `c` 编码成 `layOf` 布局（方向字段留 `dir`；解码不看它）。
入口块和目标块都写 `c` 的状态/头符号，左右带取 `e3` 像。 -/
def layOfCfg {k : ℕ} (w d dir : ℕ) (c : Cfg (Fin k) (Fin 3)) : List (Option Bool) :=
  layOf w d ⟨(c.state : ℕ), (c.head : ℕ), dir⟩ (c.left.map e3) (c.right.map e3)

/-- **规范布局解码（全 `dir`）**：`mk4` 前锚下解码 = `cfgSym e3 c`。 -/
theorem decLay4_layOfCfg {k : ℕ} (w d dir : ℕ) (c : Cfg (Fin k) (Fin 3))
    (hst : (c.state : ℕ) + 1 < w) (hsym : (c.head : ℕ) + 1 < w) (hdi : dir + 1 < w)
    (hw1 : 1 < w) (hd : 5 * w + 1 ≤ d)
    (hL : c.left.length + 1 < w) (hR : c.right.length + 1 < w) :
    decLay4 k w d (mk4 :: (layOfCfg w d dir c).map f3) = some (cfgSym e3 c) := by
  unfold layOfCfg
  rw [decLay4_map_f3]
  rw [decLay_layOf k w d (c.state : ℕ) (c.head : ℕ) dir
      (c.left.map e3) (c.right.map e3) hst hsym hdi hw1 hd
      (by simp only [List.length_map]; exact hL)
      (by simp only [List.length_map]; exact hR) c.state.isLt]
  refine congrArg some ?_
  rw [Cfg.mk.injEq]
  exact ⟨Fin.ext rfl, rfl, decSym_fin3 c.head, rfl⟩

/-- `layStep` 的输出逐字 = 「下一步配置」的规范布局（**全 `dir`**）。
这正是「布局自动回正」的纯函数版：`layStep` 的输出是下一配置的规范布局。 -/
theorem layStep_eq_layOfCfg {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) :
    layStep U q a l r w d
      = layOfCfg w d (entryOf U q a).dir (stepByEntry U q a l r) := by
  unfold layStep layOfCfg
  rfl

/-! ## §2 机器级一步（`dir = stay`）+ 布局回正 -/

/-- 一步模拟机的「起始格局」：入口块编码 `e`，左/右带 = `l`/`r` 的 `e3` 像，目标区留空。 -/
def startCfg4 (w d : ℕ) (e : Ent) (l r : List (Fin 3)) :
    Cfg (Fin (3 * d + 5)) Sym4 :=
  cfgSym f3 (layCfg w d e (l.map e3) (r.map e3))

/-- 一步模拟机（带字母表 `Sym4`）：就是 `copySpan4`（五趟把入口搬进目标区）。 -/
def simStepTM4 (d : ℕ) : TM (Fin (3 * d + 5)) Sym4 := copySpan4 d

/-- 一步模拟的步数：五趟，各 `roundSteps w d` 步。 -/
def simStepSteps4 (w d : ℕ) : ℕ := 5 * roundSteps w d

/-- 状态总数 = `3d + 5`（`mapTM` 不动状态数，见 `copySpan4_states`）。 -/
theorem simStepTM4_states (d : ℕ) : Fintype.card (Fin (3 * d + 5)) = 3 * d + 5 :=
  copySpan4_states d

/-- `copySpan4` 跑满五趟后，**带子逐字 = 落盘布局** `(layOf …).map f3`。
（由 `mapTM_run` + `tapeOf_cfgSym` + `lay_run` 拼出。） -/
theorem copySpan4_run_tape (d w : ℕ) (e : Ent) (L R : List (Option Bool))
    (hif : EntFits w e) (hw : 2 ≤ w) (hd : 5 * w + 1 ≤ d)
    (hR : R.length + 1 < w) (hL : L.length + 1 < w) :
    PvsNP.UnivFinS4.tapeOf
        ((copySpan4 d).run (5 * roundSteps w d) (cfgSym f3 (layCfg w d e L R)))
      = (layOf w d e L R).map f3 := by
  have hrun : (copySpan4 d).run (5 * roundSteps w d) (cfgSym f3 (layCfg w d e L R))
      = cfgSym f3 ((copySpanTM d).run (5 * roundSteps w d) (layCfg w d e L R)) := by
    unfold copySpan4
    exact (PvsNP.UnivFinS6.mapTM_run f3 dec4 (copySpanTM d) dec4_f3 (5 * roundSteps w d)
      (layCfg w d e L R)).symm
  rw [hrun, tapeOf_cfgSym]
  have h := congrArg (List.map f3) (lay_run w d e L R hif hw hd hR hL)
  simpa only [layOf] using h

/-- **机器级一步的「布局回正」**（全 `dir` 的带子结论）：从起始格局跑 `simStepSteps4 w d`
步后，带子逐字 = `(layOf e (l.map e3) (r.map e3)).map f3`——第二步能在这条带子上接着做。 -/
theorem simStepTM4_run_tape (w d : ℕ) (e : Ent) (l r : List (Fin 3))
    (hif : EntFits w e) (hw : 4 ≤ w) (hd : 5 * w + 1 ≤ d)
    (hl : l.length + 2 < w) (hr : r.length + 2 < w) :
    PvsNP.UnivFinS4.tapeOf
        ((simStepTM4 d).run (simStepSteps4 w d) (startCfg4 w d e l r))
      = (layOf w d e (l.map e3) (r.map e3)).map f3 := by
  unfold simStepTM4 simStepSteps4 startCfg4
  exact copySpan4_run_tape d w e (l.map e3) (r.map e3) hif (by omega) hd
    (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)

/-- **`dir = stay` 时机器级一步 = `layStep` 的像**（带子逐字）：这就是「布局回正」的胶水，
把纯函数 `layStep` 与真机 `run` 接上。 -/
theorem simStepTM4_next_stay {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 2 < w) (hr : r.length + 2 < w)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay) :
    PvsNP.UnivFinS4.tapeOf
        ((simStepTM4 d).run (simStepSteps4 w d) (startCfg4 w d (entryOf U q a) l r))
      = (layStep U q a l r w d).map f3 := by
  rw [simStepTM4_run_tape w d (entryOf U q a) l r hif hw hd hl hr,
    layStep_stay U q a l r w d hdir]

/-- **`dir = stay` 时机器级一步的解码 = `stepByEntry`**（落盘）。
（等价于 S6 的 `simStepTape4_machine`，此处按本文件的机器名重新落一遍。） -/
theorem simStepTM4_decode_stay {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : l.length + 2 < w) (hr : r.length + 2 < w)
    (hdir : dirOfCode (entryOf U q a).dir = Dir.stay) :
    decLay4 k w d
        (mk4 :: PvsNP.UnivFinS4.tapeOf
          ((simStepTM4 d).run (simStepSteps4 w d) (startCfg4 w d (entryOf U q a) l r)))
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  simpa only [simStepTM4, simStepSteps4, startCfg4] using
    simStepTape4_machine U q a l r w d hif hw hd (by omega) (by omega) hdir

/-! ## §3 `run_T`：对 `T` 的解码定理（布局级，全 `dir`） -/

/-- `run (T+1) c = step (run T c)`（`run_add T 1` + `run 1 = step`）。 -/
theorem run_succ_eq {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (T : ℕ) (c : Cfg Q Γ) :
    M.run (T + 1) c = M.step (M.run T c) := by
  have h := TM.run_add (M := M) T 1 c
  rw [h]
  rfl

/-- **`run_T`（布局级，全 `dir`）**：对任意 `T`（只要 `U` 在第 `T` 步不停机），
第 `T` 步的布局级一步（`layStep`，纯函数）解码 = `U.run (T+1)` 的配置。

这就是「先跑 `T` 步、再走一步」的解码对账；`simStepTape4_step` 在其上是全 `dir` 的。 -/
theorem run_T {k : ℕ} (U : TM (Fin k) (Fin 3)) (w d : ℕ) (T : ℕ)
    (c : Cfg (Fin k) (Fin 3))
    (hif : EntFits w (entryOf U (U.run T c).state (U.run T c).head))
    (hw : 4 ≤ w) (hd : 5 * w + 1 ≤ d)
    (hl : (U.run T c).left.length + 2 < w) (hr : (U.run T c).right.length + 2 < w)
    (hnh : ¬ U.halted (U.run T c)) :
    decLay4 k w d
        (mk4 :: (layStep U (U.run T c).state (U.run T c).head (U.run T c).left
          (U.run T c).right w d).map f3)
      = some (cfgSym (fun s => e3 s) (U.run (T + 1) c)) := by
  rw [run_succ_eq U T c]
  exact simStepTape4_step U (U.run T c).state (U.run T c).head (U.run T c).left
    (U.run T c).right w d hif hw hd hl hr hnh

/-- **`run_T` 的规范布局写法**：`layStep` 的输出 = 下一配置的规范布局，故同一条定理
也可读作「下一步配置的规范布局解码 = 下一步配置」。 -/
theorem run_T_layOfCfg {k : ℕ} (U : TM (Fin k) (Fin 3)) (c : Cfg (Fin k) (Fin 3))
    (w d : ℕ) (hif : EntFits w (entryOf U c.state c.head)) (hw : 4 ≤ w)
    (hd : 5 * w + 1 ≤ d) (hl : c.left.length + 2 < w) (hr : c.right.length + 2 < w)
    (hnh : ¬ U.halted c) :
    decLay4 k w d
        (mk4 :: (layOfCfg w d (entryOf U c.state c.head).dir (stepByEntry U c.state c.head c.left c.right)).map f3)
      = some (cfgSym (fun s => e3 s) (U.step c)) := by
  rw [← layStep_eq_layOfCfg, simStepTape4_step U c.state c.head c.left c.right w d
    hif hw hd hl hr hnh]

/-! ## §4 `SimSpecAt` 落地（非有限状态版成） -/

/-- **`SimSpecAt` 实例（非有限状态）**：`SimSt`（状态里带内存）那台复现机满足逐字规格。
即 `∀ w, (∃ t, run 到接受态) ↔ upspaceOracleC w = true`。 -/
theorem simSpecAt_trivial : SimSpecAt SimSt (simTM upspaceOracleC) :=
  fun w => universalSpaceSim_run upspaceOracleC w

/-- **`SimSpecAt` 的存在式（非有限状态）**：`∃ Q [DecidableEq Q], ∃ U, SimSpecAt Q U`。 -/
theorem simSpecAt_exists :
    ∃ (Q : Type) (_ : DecidableEq Q), ∃ U : TM Q (Option Bool), @SimSpecAt Q _ U :=
  ⟨SimSt, inferInstance, simTM upspaceOracleC, simSpecAt_trivial⟩

/-! ## §5 障碍：全 `dir` 的**机器级**一步需要第五符号（在现有解码下）

下面只证**结构事实**：`layOf` 布局（及 `layStep` 的像）在 `f3` 编码下**一个 `mk4` 都没有**，
唯一的前锚 `mk4` 是解码时外接的（`decLay4` 里的 `seek`）。于是 `shiftTM` 的两处终止判据
（需块两侧各有 `mk4`）在布局内**找不到第二处标记**——插入它就得平移 `decLay` 的所有
绝对下标（改已存在文件）。这不是工程量问题，是 4 符号 + 定宽解码的结构缺口。 -/

/-- `layOf` 布局的 `f3` 像里没有任何 `mk4`。 -/
theorem layOf_map_f3_no_mk4 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    ∀ x ∈ (layOf w d e L R).map f3, x ≠ mk4 := by
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨o, _, rfl⟩ := hx
  exact f3_ne_mk4 o

/-- `layStep` 的像（`f3` 编码后）里也没有任何 `mk4`——变长移位机 `shiftTM` 在布局内
找不到块边界标记。 -/
theorem layStep_map_f3_no_mk4 {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) :
    ∀ x ∈ (layStep U q a l r w d).map f3, x ≠ mk4 := by
  unfold layStep
  exact layOf_map_f3_no_mk4 w d _ _ _

/-! ## §6 `d` 的显式下界 -/

/-- **`d` 的下界**：本文件所有一步/`T` 步定理都只要求 `d ≥ 5w + 1`（布局间隙装得下
`d - 5w` 个空格的 `lag` 距离）。由此 `w < d`。 -/
theorem d_lower_bound (w d : ℕ) (hd : 5 * w + 1 ≤ d) : w < d := by omega

end UnivFinS7
end PvsNP
