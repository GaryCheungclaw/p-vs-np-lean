import PvsNP.UniversalIsolate

/-!
# L101 · `step6TM_run` 总装：先交判断（内含一条机器级**证否**）

判断全文见 `NOTES_L101_STEP6.md`。本文件只放**能机检**、且直接决定「下一步该写什么」的结论。

## 结论（一句话）

L97 §5.6 说「δ 引擎是 `step6TM_run` 唯一真缺口」——**机器不缺**：`deltaEngine6`（L68）在，
`deltaEngine6_run_proj`（L83，零前提）也在。缺的是**精确落点**在锚世界里的版本，
而**「投影 lift 就够用」是假的**：

* 引擎最后一相 `wr` 在计数 `t = 3w` 时对**表项右侧那一格**做一次 `stay` 写回
  （`delta_wr_done`：`δ (wr q a (3w)) g = (haltAccept, g, stay)`）；
* 经 `mapTM f6 dec6` 抬升后，写回值恒为 `f6 (dec6 g)`（`mapTM` 的定义）；
* 对锚 `g = mkA`：`dec6 mkA = none`，于是写回 `f6 none`（**空白**）——锚被抹平。

⇒ 把 `deltaEngine6_run` 的落点逐字搬进 `layOf6` / `layIso6`（`T` 块右侧紧贴 `mkA`）是**假的**：
那一格是 `mkA`，跑完 `7w+3` 步后变成空白。（`tapeOf` 逐字：见 §2。）

修法（**本卡未实现**，见 NOTES §4）：
(i) 引擎跑到 `wr q a (3w)` 就停（这一步只读不写），或
(ii) 布局在 `T` 块右侧留一格可牺牲空白。
两条都要**再证一遍锚世界里的帧引理**（块内纯、块外任意，头不出窗口）——这是真正的缺口。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace PvsNP
namespace UnivStep6Asm

open PvsNP.UnivFinS4
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivStep6
open PvsNP.UnivRebase
open PvsNP.UnivDelta

/-! ## §1 引擎 `wr` 相的 `δ`（六符号层，含锚）

`deltaEngine6 = mapTM f6 dec6 deltaEngineTM`，所以 `δ q a = (r.1, f6 r.2.1, r.2.2)`，
其中 `r = deltaEngineTM.δ q (dec6 a)`。 -/

/-- `wr` 相在 `t = 3w` 的转移：写回 `f6 (dec6 g)`、方向 `stay`。**对任意** `g : Sym6`。 -/
theorem deltaEngine6_delta_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Sym6) :
    (deltaEngine6 U w).δ (DSt.wr q a (3 * w)) g = (DSt.haltAccept, f6 (dec6 g), Dir.stay) := by
  have hb : (deltaEngineTM U w).δ (DSt.wr q a (3 * w)) (dec6 g)
      = (DSt.haltAccept, dec6 g, Dir.stay) := delta_wr_done U q a (dec6 g)
  unfold deltaEngine6
  simp only [PvsNP.UnivFinS6.mapTM, hb]

/-- `wr` 相在 `t ≠ 3w` 的转移：写 `f6 (some (bitAt … t))`、方向 `right`。**对任意** `g : Sym6`。 -/
theorem deltaEngine6_delta_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {j : ℕ} (hj : j ≠ 3 * w) (g : Sym6) :
    (deltaEngine6 U w).δ (DSt.wr q a j) g
      = (DSt.wr q a (j + 1), f6 (some (bitAt U w q a j)), Dir.right) := by
  have hb : (deltaEngineTM U w).δ (DSt.wr q a j) (dec6 g)
      = (DSt.wr q a (j + 1), some (bitAt U w q a j), Dir.right) := delta_wr_go U q a hj (dec6 g)
  unfold deltaEngine6
  simp only [PvsNP.UnivFinS6.mapTM, hb]

/-! ## §2 单步：`wr` 相的 `step`（帧通用：`l`、`rest` 任取，可含锚） -/

/-- `deltaEngine6` 的接受/拒绝态（`mapTM` 不动状态集）。 -/
theorem deltaEngine6_accept {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (deltaEngine6 U w).accept = DSt.haltAccept := rfl

theorem deltaEngine6_reject {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (deltaEngine6 U w).reject = DSt.haltReject := rfl

/-- `deltaEngine6` 的空白（`mapTM` 沿 `f6` 抬升）。 -/
theorem deltaEngine6_blank {k w : ℕ} (U : TM (Fin k) (Fin 3)) :
    (deltaEngine6 U w).blank = f6 none := rfl

/-- `wr` 相非末步：左帧 `l` 原样保留，只在头格写 `f6 (some (bitAt …))` 并右移。 -/
theorem deltaEngine6_step_wr_go {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    {j : ℕ} (hj : j ≠ 3 * w) (g : Sym6) (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a j, l, g, rest⟩
      = ⟨DSt.wr q a (j + 1), f6 (some (bitAt U w q a j)) :: l,
          rest.headD (f6 none), rest.tailD []⟩ := by
  have hnh : ¬ (deltaEngine6 U w).halted ⟨DSt.wr q a j, l, g, rest⟩ := by
    simp [TM.halted, deltaEngine6, PvsNP.UnivFinS6.mapTM, UnivDelta.deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, deltaEngine6_delta_wr_go U q a hj g]
  cases rest with
  | nil => simp only [TM.move, List.headD_nil, List.tailD_nil]; rfl
  | cons b r' => rfl

/-- `wr` 相末步：写回 `f6 (dec6 g)`（**不是** `g`）。 -/
theorem deltaEngine6_step_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Sym6) (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, g, rest⟩
      = ⟨DSt.haltAccept, l, f6 (dec6 g), rest⟩ := by
  have hnh : ¬ (deltaEngine6 U w).halted ⟨DSt.wr q a (3 * w), l, g, rest⟩ := by
    simp [TM.halted, deltaEngine6, PvsNP.UnivFinS6.mapTM, UnivDelta.deltaEngineTM]
  unfold TM.step
  rw [if_neg hnh, deltaEngine6_delta_wr_done U q a g]
  rfl

/-- 末步作用在左锚 `mkA` 上：写回 `f6 none`（空白）。 -/
theorem deltaEngine6_step_wr_done_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩
      = ⟨DSt.haltAccept, l, f6 none, rest⟩ := by
  rw [deltaEngine6_step_wr_done U q a mkA l rest, dec6_mkA]

/-- 末步作用在右锚 `mkB` 上：写回 `f6 none`（空白）。 -/
theorem deltaEngine6_step_wr_done_mkB {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkB, rest⟩
      = ⟨DSt.haltAccept, l, f6 none, rest⟩ := by
  rw [deltaEngine6_step_wr_done U q a mkB l rest, PvsNP.UnivStep6Full.dec6_mkB]

/-! ## §3 证否：锚世界里的「逐字 lift」不成立

`deltaEngine6_run`（L68）的落点是 `⟨haltAccept, bits.reverse ++ pre, none, post⟩`：
**头停在表项右侧那格空白上**。把分隔空白换成锚（`layOf6`/`layIso6` 的几何），
那一步就把锚写成空白——所以「`proj6` 抹掉锚之后对 ⇒ 精确落点也对」**是错的**。 -/

/-- **★ 证否**：末步不保 `mkA`。 -/
theorem deltaEngine6_wr_done_not_preserve_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : Fin k) (a : Fin 3) (l rest : List Sym6) :
    ¬ ((deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩
        = ⟨DSt.haltAccept, l, mkA, rest⟩) := by
  rw [deltaEngine6_step_wr_done_mkA U q a l rest]
  intro h
  exact f6_ne_mkA none (congrArg Cfg.head h)

/-- **★ 证否**：末步不保 `mkB`。 -/
theorem deltaEngine6_wr_done_not_preserve_mkB {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : Fin k) (a : Fin 3) (l rest : List Sym6) :
    ¬ ((deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkB, rest⟩
        = ⟨DSt.haltAccept, l, mkB, rest⟩) := by
  rw [deltaEngine6_step_wr_done_mkB U q a l rest]
  intro h
  exact f6_ne_mkB none (congrArg Cfg.head h)

/-- **★ `tapeOf` 逐字**：`T` 块右侧那一格（原为 `mkA`）在末步后是空白 `f6 none`。 -/
theorem deltaEngine6_wr_done_tape_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf ((deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩)
      = l.reverse ++ f6 none :: rest := by
  rw [deltaEngine6_step_wr_done_mkA U q a l rest]
  rfl

/-- 推论：这个带子**不等于**「锚原地保留」的那个带子。 -/
theorem deltaEngine6_wr_done_tape_ne_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : Fin k) (a : Fin 3) (l rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf ((deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩)
      ≠ l.reverse ++ mkA :: rest := by
  rw [deltaEngine6_wr_done_tape_mkA U q a l rest]
  intro h
  have hh : f6 none = mkA := by
    have := congrArg (fun t => t.drop l.length) h
    simpa using this
  exact f6_ne_mkA none hh

end UnivStep6Asm
end PvsNP
