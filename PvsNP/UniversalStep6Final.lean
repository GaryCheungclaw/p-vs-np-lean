/-
# L115 · `step6TM_run` 第二次总装

本文件是**总装的机检记账**（新文件，不改任何已存在 `.lean`）。

## 结论（先给判词）

| 问题 | 答 |
|---|---|
| 零件（S0/S4/S5/S6/S8）齐了吗？ | 各自的**段定理**在（见各自文件），互不冲突 |
| `step6TM_run` 拼成了吗？ | ❌ **没有**。卡在 S1/S2，不在接线 |
| 卡点是什么？ | 引擎 `deltaEngine6` 的**精确 run 只对 `f6` 像带子成立**（`deltaEngine6_run` 的输入形是 `cfgSym f6 c`），而布局 `layOf6`/`layIso6` 含 `mkA`、**不是任何 `f6` 像带的抬升**（§1 机检）。投影版 `deltaEngine6_run_proj` 只给 `proj6`，反推不出带子（L101 §2） |
| 引擎末步还会吃什么？ | `wr q a (3w)` 相**写回读到的符号**；读到的若是 `mkA`，写回 `f6 none` ⇒ 锚被抹平（§2 机检） |
| 还缺什么？ | 一条**帧引理**：`deltaEngine6` 在「左帧任意 `Sym6`」上的精确 `run`（或 `7w+2` 早停版）。这是唯一真缺口；其余段只需接线 |

§1/§2 是把 L101 §2 的两条判断在本轮**重新机检**并写成可复用定理（供后续 L116 帧引理直接引用）。
-/
import PvsNP.UniversalShiftCfg
import PvsNP.UniversalShiftAsym
import PvsNP.UniversalSymRecode
import PvsNP.UniversalShiftSameFrame
import PvsNP.UniversalEngineLift

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivStep6Final

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivEngineLift

/-! ## §1 布局含 `mkA` ⇒ 不是任何 `f6` 像带子的抬升

`deltaEngine6_run` / `deltaEngine6_tape` 的输入形固定是 `cfgSym f6 c`，即
「整条带子都在 `f6` 的像里」。而 `f6` 的像**永不含 `mkA`**（`f6_ne_mkA`），
`layOf6`/`layIso6` 又**必含 `mkA`**。所以那条逐字定理**无法**在布局上实例化——
这不是记账失误，是结构性的。 -/

/-- `f6` 的像里没有 `mkA`（`List` 版）。 -/
theorem mkA_not_mem_map_f6 (l : List (Option Bool)) : mkA ∉ l.map f6 := by
  intro h
  obtain ⟨o, _, ho⟩ := List.mem_map.mp h
  exact f6_ne_mkA o ho

/-- `layOf6` 必含第一个 `mkA`。 -/
theorem mkA_mem_layOf6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    mkA ∈ layOf6 w d e L R := by
  unfold layOf6
  simp

/-- **★ 布局不是 `f6` 像带**：不存在 `Option Bool` 配置 `c` 使
`layOf6 = tapeOf (cfgSym f6 c)`。 ⇒ `deltaEngine6_run` 的输入形**喂不进** `layOf6`。 -/
theorem layOf6_no_f6_image {k w d : ℕ} (e : Ent) (L R : List (Option Bool)) :
    ¬ ∃ c : Cfg (Fin k) (Option Bool),
      layOf6 w d e L R = PvsNP.UnivFinS4.tapeOf (cfgSym f6 c) := by
  rintro ⟨c, hc⟩
  have hmem : mkA ∈ PvsNP.UnivFinS4.tapeOf (cfgSym f6 c) := by
    rw [← hc]
    exact mkA_mem_layOf6 w d e L R
  rw [PvsNP.UnivFinS6.tapeOf_cfgSym] at hmem
  exact mkA_not_mem_map_f6 _ hmem

/-- 同一判据的「带子形」：`layOf6` 不等于任何 `f6` 像带子。 -/
theorem layOf6_no_f6_image_tape {k w d : ℕ} (e : Ent) (L R : List (Option Bool))
    (t : List (Option Bool)) : layOf6 w d e L R ≠ t.map f6 := by
  intro h
  have hmem : mkA ∈ layOf6 w d e L R := mkA_mem_layOf6 w d e L R
  rw [h] at hmem
  exact mkA_not_mem_map_f6 t hmem

/-! ## §2 引擎末步在锚上：写回 `f6 none`，锚被抹平

`deltaEngine6 = mapTM f6 dec6 deltaEngineTM`；`delta_wr_done`：`wr q a (3w)` 相
`δ (wr q a (3w)) g = (haltAccept, g, stay)` —— **写回读到的符号**。抬到 `Sym6` 后
写回值是 `f6 (dec6 g)`（`mapTM` 的定义，`rfl`）。遇 `g = mkA`：`dec6 mkA = none`
⇒ 写回 `f6 none` = 空白。这就是 L101 §2 的第 1 条，这里写成可引用的定理。 -/

/-- `dec6 mkA = none`（本文件自足，不依赖 `UniversalRebase`）。 -/
theorem dec6_mkA_local : dec6 mkA = none := by decide

/-- **`wr` 末相（`Sym6` 版）**：`δ` 写回 `f6 (dec6 g)`、方向 `stay`。 -/
theorem deltaEngine6_delta_wr_done {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (g : Sym6) :
    (deltaEngine6 U w).δ (DSt.wr q a (3 * w)) g
      = (DSt.haltAccept, f6 (dec6 g), Dir.stay) := by
  have h : (deltaEngine6 U w).δ (DSt.wr q a (3 * w)) g
      = (fun r : DSt k × Option Bool × Dir => (r.1, f6 r.2.1, r.2.2))
          ((deltaEngineTM U w).δ (DSt.wr q a (3 * w)) (dec6 g)) := rfl
  rw [h, delta_wr_done]

/-- **★ 末步落在锚上 = 抹平**：`step ⟨wr q a (3w), l, mkA, rest⟩ = ⟨haltAccept, l, f6 none, rest⟩`。 -/
theorem deltaEngine6_step_wr_done_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩
      = ⟨DSt.haltAccept, l, f6 none, rest⟩ := by
  have hnh : ¬ (deltaEngine6 U w).halted ⟨DSt.wr q a (3 * w), l, mkA, rest⟩ := by
    show ¬ (DSt.wr q a (3 * w) = DSt.haltAccept ∨ DSt.wr q a (3 * w) = DSt.haltReject)
    rintro (h1 | h2)
    · cases h1
    · cases h2
  simp only [TM.step, if_neg hnh, deltaEngine6_delta_wr_done, dec6_mkA_local, TM.move]

/-- **★ 锚不被保住**：末步落点 ≠ 原配置（头符号被判成空白）。 -/
theorem deltaEngine6_wr_done_not_preserve_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3))
    (q : Fin k) (a : Fin 3) (l rest : List Sym6) :
    (deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩
      ≠ ⟨DSt.haltAccept, l, mkA, rest⟩ := by
  rw [deltaEngine6_step_wr_done_mkA]
  intro h
  have hh := congrArg (fun c : Cfg (DSt k) Sym6 => c.head) h
  exact f6_ne_mkA none hh

/-- 落点摊平：`l.reverse ++ f6 none :: rest`（锚格变空白，位置不变）。 -/
theorem deltaEngine6_tape_wr_done_mkA {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l rest : List Sym6) :
    PvsNP.UnivFinS4.tapeOf ((deltaEngine6 U w).step ⟨DSt.wr q a (3 * w), l, mkA, rest⟩)
      = l.reverse ++ f6 none :: rest := by
  rw [deltaEngine6_step_wr_done_mkA]
  simp [PvsNP.UnivFinS4.tapeOf]

end UnivStep6Final
end PvsNP

#print axioms PvsNP.UnivStep6Final.layOf6_no_f6_image
#print axioms PvsNP.UnivStep6Final.deltaEngine6_step_wr_done_mkA
#print axioms PvsNP.UnivStep6Final.deltaEngine6_wr_done_not_preserve_mkA
