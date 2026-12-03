/-
# L15u · 读集上界：δ 一圈内只读偏移 ≤ 10

只新建本文件 `PvsNP/ReadSetBound.lean`，不改任何已有文件（`BandOK` / `BandSuffices` 原封不动）。
零 `sorry` / `admit` / 新 `axiom`。

## 这一卡做的事

1. **`ReadsWithin c`（前提，明说：是假设不是定理）**：真机从 `c` 跑一圈（`35` 步），
   每一步读头所在的带面偏移都 `≤ 10`；外加 δ 在圈内实际读到的两条内容事实
   （偏移 `0` 空白 = 回扫刹车；偏移 `1..10` 非空白 = 回扫每格换一步）。
   **本库没有「δ 表读偏移」这一层符号对象，纯读偏移界（第一条）单独推不出 `BandOK`**
   （带面全空白时读数照样 ≤ 10）。所以 `ReadsWithin` 只能作为**假设**；
   真机上它是否成立由 `#eval` 实测（见 §6），不当作定理。
2. **`reads_in_lap` / `offsetBound_of_all`**：纯组合——读集全 `≤ 10` ⟹ 最大值 `≤ 10`、
   逐元素 `≤ 10`。
3. **`lap_reads_bound`**：`ReadsWithin c` ⟹ 整圈 `35` 个读偏移全 `< 11`，
   即 11 格前缀足以**容纳**整圈；回扫恰 `11` 步的计数只**引用** L15o 的
   `band_ok_implies_rewind11`（`rescan_eleven_cited`），不重证。
4. **`band_ok_follows`**：`ReadsWithin c → BandOK c`。带长 `11` 不是另立假设，
   而是从「偏移 `10` 读到非空白格」**推出**（有第 `10` 格 ⟹ 带长 `≥ 11`）。
5. **`arbitrary_width_suffices`**：`ReadsWithin cLap → 任意带长`下 `BandOK` 保持
   （`bandOK_extend`，真证明，任意 `w`）；`18..22` 的整圈保持引用 L15q 的
   `band_ok_lap_holds_param`，**没有**把 `BandOK` 换成 `ReadsWithin` 偷换。

## 数字（带 ≠，全部 `#eval`/`decide` 实测）
- 真机 `cLap` 一圈读偏移最大值 = **`10`**（`read_max_cLap`）；11 格前缀 `sPad` 也是 `10`。
- 5 格玩具 `sLap` 一圈读到 **`11`**（`t=14`，`read_max_sLap`）——超界 `1` 格，故不满足读集上界。
- `10 ≠ 11`（`num_read_max_ne`）、`18 ≠ 11`（真机带长 vs 回扫走廊）、`10 ≤ 10 < 11`（上界恰卡在 10）。
-/

import PvsNP.BandSuffices

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace ReadSetBound

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset
  SavitchBandPrecondition SavitchBandShort SavitchBandSuffices

/-! ## §1 一圈读偏移表与纯组合上界 -/

/-- 一圈的读偏移表：真机从 `c` 跑 `35` 步（一圈），每一步读头所在的带面偏移
    （`headPos24`，以带面左端为 `0`）。 -/
def lapReads (c : Cfg Q24 Alph) : List ℕ :=
  (List.range 35).map (fun i => headPos24 (realTM24.run i c))

/-- 列表最大值（`List.max?` 的 `ℕ` 版本，卡面允许的等价形式）。 -/
def listMax (L : List ℕ) : ℕ := L.foldr max 0

/-- **纯组合（卡面 1）**：读集全 `≤ 10` ⟹ 最大值 `≤ 10`。 -/
theorem reads_in_lap (L : List ℕ) (h : L.all (fun x => decide (x ≤ 10)) = true) :
    listMax L ≤ 10 := by
  induction L with
  | nil => simp [listMax]
  | cons a t ih =>
      have hmem : ∀ x ∈ a :: t, x ≤ 10 := fun x hx => of_decide_eq_true ((List.all_eq_true.mp h) x hx)
      have ha : a ≤ 10 := hmem a (by simp)
      have ht : t.all (fun x => decide (x ≤ 10)) = true :=
        List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (by simp [hx]))
      have ih' : listMax t ≤ 10 := ih ht
      simp only [listMax, List.foldr_cons]
      exact Nat.max_le.mpr ⟨ha, ih'⟩

/-- **纯组合（卡面 2）**：`all` 形式 ⟹ 逐元素上界。 -/
theorem offsetBound_of_all (L : List ℕ) (h : L.all (fun x => decide (x ≤ 10)) = true) :
    ∀ x ∈ L, x ≤ 10 :=
  fun x hx => of_decide_eq_true ((List.all_eq_true.mp h) x hx)

/-! ## §2 `ReadsWithin`：读集上界（**假设**，不是定理） -/

/-- **`ReadsWithin c`（具名前提前提）**：
1. `bound`：一圈读偏移全 `≤ 10`——这就是「δ 一圈内只读偏移 ≤ 10」；
2. `blank0`：偏移 `0` 是空白（回扫刹车）；
3. `corridor`：偏移 `1..10` 全非空白（回扫每格换一步）。

⚠️ **它是假设不是定理**：本库没有把这台机的 δ 表读偏移单列成符号对象，
`bound` 这一条无法从 δ 表符号推出，只能作为前提；`blank0` / `corridor` 是 δ
在圈内实际读到的内容事实。真机上的实测见 §6。 -/
structure ReadsWithin (c : Cfg Q24 Alph) : Prop where
  bound : (lapReads c).all (fun x => decide (x ≤ 10)) = true
  blank0 : cellAt (bandOf c) 0 = blankA
  corridor : corridorOK c = true

/-- `ReadsWithin` 的读偏移部分逐点等价（`Fin 35` 形式）。 -/
theorem readsWithin_iff_heads (c : Cfg Q24 Alph) :
    ((lapReads c).all (fun x => decide (x ≤ 10)) = true) ↔
      ∀ i : Fin 35, headPos24 (realTM24.run i.1 c) ≤ 10 := by
  constructor
  · intro h i
    exact offsetBound_of_all _ h _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
  · intro h
    refine List.all_eq_true.mpr ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (h ⟨i, List.mem_range.mp hi⟩)

/-! ## §3 回扫：11 步足够（计数引用 L15o，不重证） -/

/-- **回扫步数引用（L15o）**：`BandOK c` ⟹ 回扫恰 `11` 步。只引用，不重证细节。 -/
theorem rescan_eleven_cited (c : Cfg Q24 Alph) (h : BandOK c) : rewindSteps c = 11 :=
  SavitchBandPrecondition.band_ok_implies_rewind11 c h

/-- **`lap_reads_bound`（卡面 3）**：读集全 `≤ 10` ⟹ 整圈 `35` 个读偏移全 `< 11`，
    11 格前缀足以容纳整圈；回扫 `11` 步的计数见 `rescan_eleven_cited`（L15o）。 -/
theorem lap_reads_bound (c : Cfg Q24 Alph) (h : ReadsWithin c) :
    (∀ i : Fin 35, headPos24 (realTM24.run i.1 c) ≤ 10) ∧
      (∀ x ∈ lapReads c, x < 11) := by
  have hall : ∀ x ∈ lapReads c, x ≤ 10 := offsetBound_of_all _ h.bound
  refine ⟨fun i => hall _ (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩), ?_⟩
  intro x hx
  have := hall x hx
  omega

/-! ## §4 读集上界 ⟹ 带面前提 -/

/-- **`band_ok_follows`（卡面 4）**：`ReadsWithin c → BandOK c`。
    带长 `11` 是从「偏移 `10` 读到非空白格」**推出**的：读到第 `10` 格 ⟹ 带长 `≥ 11`。 -/
theorem band_ok_follows (c : Cfg Q24 Alph) (h : ReadsWithin c) : BandOK c := by
  have h10 : cellAt (bandOf c) 10 ≠ blankA := by
    have hraw := (List.all_eq_true.mp h.corridor) 9 (List.mem_range.mpr (by omega))
    simpa using hraw
  have hlen : 11 ≤ bandWidth c := by
    have hlt : 10 < (bandOf c).length := by
      by_contra hle
      have hnone : (bandOf c)[10]? = none := List.getElem?_eq_none (by omega)
      exact h10 (by simp [cellAt, hnone])
    show 11 ≤ (bandOf c).length
    omega
  exact ⟨hlen, h.blank0, h.corridor⟩

/-! ## §5 任意带长 -/

/-- **任意带长下 `BandOK` 保持（真证明，任意 `w`）**：读集上界 ⟹ `BandOK cLap` ⟹
    右侧接任意格仍 `BandOK`（`bandOK_extend`），`cfW w` 就是它的一个实例。 -/
theorem arbitrary_width_band_ok (w : ℕ) (h : ReadsWithin cLap) : BandOK (cfW w) := by
  have hc : BandOK cLap := band_ok_follows cLap h
  have hext := bandOK_extend cLap (List.replicate (w - bandWidth cLap) (0 : Alph)) hc
  simpa [cfW] using hext

/-- 加长后带长如实等于 `w`（任意 `w ≥ 18`）：`18 + (w - 18) = w`。 -/
theorem bandWidth_cfW (w : ℕ) (h : 18 ≤ w) : bandWidth (cfW w) = w := by
  simp [cfW, bandWidth_extCfg, bandWidth_cLap]
  omega

/-- **`arbitrary_width_suffices`（卡面 5）**：`ReadsWithin cLap` ⟹ `18 ≤ w ≤ 22` 的每个带长上
    整圈 `35` 点保持——直接引用 L15q 的 `band_ok_lap_holds_param`，
    **没有**把 `BandOK` 换成 `ReadsWithin`。 -/
theorem arbitrary_width_suffices (w : ℕ) (h : ReadsWithin cLap) (h1 : 18 ≤ w) (h2 : w ≤ 22) :
    BandOK (cfW w) ∧
      ∀ i : Fin 35, R24p (phaseOf (realTM24.run i.1 cLap)) (realTM24.run i.1 sPad)
        (realTM24.run i.1 (cfW w)) :=
  band_ok_lap_holds_param w h1 h2

/-- 结构层 + 轨道层并置：任意 `w ≥ 18` 前提成立且带长 = `w`；`18..22` 整圈保持。 -/
theorem arbitrary_width_full (w : ℕ) (h : ReadsWithin cLap) (h18 : 18 ≤ w) :
    BandOK (cfW w) ∧ bandWidth (cfW w) = w :=
  ⟨arbitrary_width_band_ok w h, bandWidth_cfW w h18⟩

/-! ## §6 实测：真机一圈读偏移最大 `10`，玩具 `11`（`10 ≠ 11`） -/

#eval listMax (lapReads cLap)
#eval (List.range 35).map (fun i => headPos24 (realTM24.run i cLap))
#eval (List.range 35).map (fun i => headPos24 (realTM24.run i sPad))
#eval (List.range 35).map (fun i => headPos24 (realTM24.run i sLap))
#eval decide ((lapReads cLap).all (fun x => decide (x ≤ 10)))
#eval (bandWidth cLap, bandWidth sPad, bandWidth sLap)
#eval (listMax (lapReads cLap), listMax (lapReads sLap), 10, 11)

/-- **`ReadsWithin` 在真机上成立（实测，非 axiom）**：`#eval` 已确认三个字段全真。 -/
theorem readsWithin_cLap : ReadsWithin cLap :=
  ⟨by decide, by decide, by decide⟩

/-- 真机一圈读偏移实测最大值 = `10`。 -/
theorem read_max_cLap : listMax (lapReads cLap) = 10 := by decide

/-- 11 格前缀 `sPad` 上一圈读偏移最大值也是 `10`（与真机同轨迹）。 -/
theorem read_max_sPad : listMax (lapReads sPad) = 10 := by decide

/-- **5 格玩具一圈读到偏移 `11`**（比真机多 `1`）——这正是它不满足读集上界的原因。 -/
theorem read_max_sLap : listMax (lapReads sLap) = 11 := by decide

/-- 玩具第 `15` 个点（`t = 14`）读到偏移 `11`，真机同一点只到偏移 `7`。 -/
theorem toy_reads_eleven :
    headPos24 (realTM24.run 14 sLap) = 11 ∧ headPos24 (realTM24.run 14 cLap) = 7 := by
  decide

/-- **玩具不满足读集上界**：它一圈读到偏移 `11 > 10`。 -/
theorem toy_exceeds_bound : ¬ ReadsWithin sLap := by
  intro h
  have hb := (lap_reads_bound sLap h).1 ⟨14, by omega⟩
  have hb' : headPos24 (realTM24.run 14 sLap) ≤ 10 := hb
  have h14 : headPos24 (realTM24.run 14 sLap) = 11 := (toy_reads_eleven).1
  omega

/-- **`10 ≠ 11`（带 ≠）**：真机一圈读偏移最大 `10`，玩具 `11`，差 `1` 格。 -/
theorem num_read_max_ne : listMax (lapReads cLap) ≠ listMax (lapReads sLap) := by decide

/-- **`18 ≠ 11`**：真机带长 `18`，回扫走廊/最小带长 `11`，不是同一条带。 -/
theorem num_eighteen_ne_eleven : bandWidth cLap ≠ bandWidth sPad := by decide

/-- **`10 ≤ 10` 而 `11 ≰ 10`**：读集上界恰好卡在 `10`，玩具多读一格就越界。 -/
theorem num_bound_tight : listMax (lapReads cLap) ≤ 10 ∧ ¬ listMax (lapReads sLap) ≤ 10 := by
  decide

/-! ## §7 公理表 -/

#print axioms reads_in_lap
#print axioms offsetBound_of_all
#print axioms readsWithin_iff_heads
#print axioms rescan_eleven_cited
#print axioms lap_reads_bound
#print axioms band_ok_follows
#print axioms arbitrary_width_band_ok
#print axioms bandWidth_cfW
#print axioms arbitrary_width_suffices
#print axioms arbitrary_width_full
#print axioms readsWithin_cLap
#print axioms read_max_cLap
#print axioms read_max_sPad
#print axioms read_max_sLap
#print axioms toy_reads_eleven
#print axioms toy_exceeds_bound
#print axioms num_read_max_ne
#print axioms num_eighteen_ne_eleven
#print axioms num_bound_tight

end ReadSetBound
end PvsNP
