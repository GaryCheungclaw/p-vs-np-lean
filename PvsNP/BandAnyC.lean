/-
# L15t · 任意带配置 `c` 的写回：把 `R24p` 二元化成 `R24b`（路线 A）

只新建本文件 `PvsNP/BandAnyC.lean`，不改任何已有文件（`BandSuffices.lean` / `BandOK` 定义原样）。
零 `sorry` / `admit` / 新 `axiom`；公理 ⊆ `propext` / `Classical.choice` / `Quot.sound`。

## 判决（先说走哪条）

**走路线 A：把三元 `R24p (ph) (cM) (cT)` 二元化成 `R24b (c) (n)`**——
相位由 `phaseOf c` 唯一决定，模型侧由 `c` 的投影按确定规则重建（`mdl c n`，不是另给自由参数）。
L15q 卡在「单给 `c` 没有模型侧」；本卡把模型侧写成 `c` 的函数，于是「任意 `c`」不再需要外部喂模型。

## 这一卡做的事

1. **重建模型侧**：`mdl c n = ⟨c.state, c.left, c.head, scratchW 4 (n+1)⟩`。
   它逐字复制 `c` 的状态、左侧与头（所以 `codeOf`/`headPos` 不变），只把右侧换成第 `n+1`
   圈的块。`R24b c n := R24p (phaseOf c) (mdl c n) c`。
2. **等价（验收 1）**：`R24b_iff_R24p`——二元关系与旧三元关系等价，前提是模型侧在三个被检查的
   投影（状态码 / 头位置 / 块）上与重建模型一致。核心是 `R24p_congr`：`R24p` 只读这三个投影。
   头在左端（`c.left = []`，即圈末检查点）时化成可读形式：`codeOf cM = codeOf c ∧ headPos = 0 ∧
   blkM cM = scratchW 4 (n+1)`。
3. **相位判定（验收 2）**：`phaseOf_code`——相位只由**状态码**唯一决定（与带面读数无关），
   五段码区间 `{127} / [0,1999]∖{127} / [2000,2005] / [2006,2013] / [2014,∞)` 互不相交；
   `phaseOf_det` 同一 `c` 不会处于两个相位。
4. **任意带长（验收 3）**：`bandOK_cfW_any` 把 L15q 的 `bandWidth ∈ [18,22]` 推到**所有 `w ≥ 18`**
   （真证明：`BandOK` 对右侧任意加长封闭）；`R24b` 在 `18..40` 共 `23` 个宽度上逐点通过（`decide`），
   L15q 只测了 `18..22` 这 `5` 个。
5. **「任意 `c`」的准确边界（验收 4）**：
   - 能证的：`suffices_any_c`——任意 `c`（任意带长、偏移 `10` 之后任意内容），只要落在圈末检查点
     投影（相位 `done`、左端空、块 `= 2`）就有 `R24b c 1`。带长/带内容不进前提。
   - 不能证的（如实给反例）：`BandOK c → R24b (run 34 c) 1` **为假**——`BandOK` 只约束带面，
     同一带面换一个走廊符号，跑一圈后块/状态就变；反例 `cBad` 实跑给出。
   - 带面读数定相位**不可能**：`band_only_impossible`——两个同带面（偏移 `0..10` 逐格相同）
     的配置相位不同。这正是路线 B 想找的反例；这里证明它是「只看带面」的二元化不可能，
     而路线 A 的 `R24b` 看的是完整 `Cfg`（含状态），所以不受此限。
6. **数字**：宽 `23 ≠ 5`；块 `2 ≠ 3`；相位 `done ≠ scan`；带面读数相同而相位不同（`127 ≠ 2003`）。

## 未证的（如实留）
- `R24b (run 34 (cfW w)) 1` 对**所有** `w ≥ 18`（不只 `18..40`）要一条「34 步内头不出前 18 格」的
  局部性引理（`run` 与右端加长交换）。本卡不做，只做到 `18..40` 实测。
- 4 位块只能数到 `15`（`n+1 < 16`），更高圈数要宽块（L15n 的 `2^w-1` 上限）。
-/

import PvsNP.BandSuffices

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 400000

namespace PvsNP
namespace SavitchBandAnyC

open TM SavitchRealTM SavitchStackTM SavitchCombined SavitchScratchW
  SavitchWriteBack SavitchSimRel24 SavitchSimR24Phase SavitchBlockReset
  SavitchBandPrecondition SavitchBandShort SavitchBandSuffices

/-! ## §1 模型侧重建：`mdl c n`，`R24b` 的定义 -/

/-- 由 `c` 与圈数重建的模型侧：状态 / 左侧 / 头逐字复制 `c`，右侧换成第 `n+1` 圈的块。
    于是 `codeOf` 与 `headPos` 自动与 `c` 相同（`rfl`），块侧是标准的 `scratchW 4 (n+1)`。 -/
def mdl (c : Cfg Q24 Alph) (n : ℕ) : Cfg Q24 Alph :=
  ⟨c.state, c.left, c.head, scratchW 4 (n + 1)⟩

/-- **二元关系 `R24b`**：只看 `c` 与圈数 `n`——相位由 `phaseOf c` 唯一决定，
    模型侧由 `mdl c n` 唯一决定。三元关系里的自由参数 `cM` 消掉了。 -/
def R24b (c : Cfg Q24 Alph) (n : ℕ) : Prop := R24p (phaseOf c) (mdl c n) c

instance (c : Cfg Q24 Alph) (n : ℕ) : Decidable (R24b c n) := by
  unfold R24b; infer_instance

/-- 重建模型的状态码与 `c` 相同（状态逐字复制）。 -/
theorem codeOf_mdl (c : Cfg Q24 Alph) (n : ℕ) : codeOf (mdl c n) = codeOf c := rfl

/-- 重建模型的头位置与 `c` 相同（左侧逐字复制）。 -/
theorem headPos_mdl (c : Cfg Q24 Alph) (n : ℕ) : headPos24 (mdl c n) = headPos24 c := rfl

/-- 头在左端（圈末检查点）时，重建模型的 4 位块就是 `scratchW 4 (n+1)`：
    带面 = `c.head :: scratchW …`，偏移 `1..4` 正好是块。 -/
theorem blkM_mdl_nil (c : Cfg Q24 Alph) (n : ℕ) (h : c.left = []) :
    blkM24 (mdl c n) = scratchW 4 (n + 1) := by
  simp [blkM24, SavitchSimRel24.band24, mdl, h, scratchW_len]

/-- 同上条件下，重建模型的块值读回 `n+1`（块 4 位，要求 `n+1 < 16`）。 -/
theorem modelVal_mdl (c : Cfg Q24 Alph) (n : ℕ) (h : c.left = []) (hn : n + 1 < 16) :
    modelVal (mdl c n) = n + 1 := by
  unfold modelVal
  rw [blkM_mdl_nil c n h]
  show (readScratchW (scratchW 4 (n + 1)) 4).getD 0 = n + 1
  rw [show scratchW 4 (n + 1) = scratchW 4 (n + 1) ++ [] from (List.append_nil _).symm,
    readScratchW_read [] 4 (n + 1) (by omega)]
  rfl

/-- 同上条件下，模型侧圈下标 `k = n`。 -/
theorem modelK_mdl (c : Cfg Q24 Alph) (n : ℕ) (h : c.left = []) (hn : n + 1 < 16) :
    modelK (mdl c n) = n := by
  unfold modelK
  rw [modelVal_mdl c n h hn]
  omega

/-! ## §2 等价：`R24b` ↔ 三元关系（模型侧投影一致） -/

/-- **`R24p` 只读模型侧三个投影**：状态码、头位置、4 位块。
    这三个一致，则对任意相位两个模型侧给出同一真值。 -/
theorem R24p_congr {cM cM' cT : Cfg Q24 Alph} {ph : Phase}
    (hc : codeOf cM = codeOf cM') (hh : headPos24 cM = headPos24 cM')
    (hb : blkM24 cM = blkM24 cM') :
    (R24p ph cM cT ↔ R24p ph cM' cT) := by
  simp only [codeOf] at hc
  cases ph <;> simp [R24p, blkLagging, modelVal, modelK, R24, codeOf, hc, hh, hb]

/-- **验收 1（等价）**：`R24b c n` 等价于「存在一个模型侧，它在三个被检查投影上与重建模型
    `mdl c n` 一致，并且与 `c` 满足旧三元关系」。→ 方向取 `cM = mdl c n`；
    ← 方向用 `R24p_congr` 把任意 `cM` 换成重建模型。 -/
theorem R24b_iff_R24p (c : Cfg Q24 Alph) (n : ℕ) :
    R24b c n ↔ ∃ cM, R24p (phaseOf c) cM c ∧
      codeOf cM = codeOf (mdl c n) ∧ headPos24 cM = headPos24 (mdl c n) ∧
      blkM24 cM = blkM24 (mdl c n) := by
  constructor
  · intro h
    exact ⟨mdl c n, h, rfl, rfl, rfl⟩
  · rintro ⟨cM, hR, hc, hh, hb⟩
    exact (R24p_congr hc hh hb).mp hR

/-- 圈末检查点（头在左端）时的可读形式：模型侧投影就是 `codeOf c / 0 / scratchW 4 (n+1)`。 -/
theorem R24b_iff_R24p_nil (c : Cfg Q24 Alph) (n : ℕ) (h : c.left = []) :
    R24b c n ↔ ∃ cM, R24p (phaseOf c) cM c ∧
      codeOf cM = codeOf c ∧ headPos24 cM = 0 ∧ blkM24 cM = scratchW 4 (n + 1) := by
  rw [R24b_iff_R24p]
  constructor
  · rintro ⟨cM, hR, hc, hh, hb⟩
    refine ⟨cM, hR, ?_, ?_, ?_⟩
    · rwa [codeOf_mdl] at hc
    · rw [headPos_mdl] at hh
      simpa [headPos24, h] using hh
    · rwa [blkM_mdl_nil c n h] at hb
  · rintro ⟨cM, hR, hc, hh, hb⟩
    refine ⟨cM, hR, ?_, ?_, ?_⟩
    · rwa [codeOf_mdl]
    · rw [headPos_mdl]
      simpa [headPos24, h] using hh
    · rwa [blkM_mdl_nil c n h]

/-! ## §3 相位判定：码区间互斥，同一 `c` 只有一个相位 -/

/-- **相位只由状态码决定**（带面读数完全不经手）：状态码相同，相位相同。 -/
theorem phaseOf_code (c c' : Cfg Q24 Alph) (h : codeOf c = codeOf c') :
    phaseOf c = phaseOf c' := by
  simp [phaseOf, h]

/-- 同一配置不会同时处于两个相位。 -/
theorem phaseOf_det (c : Cfg Q24 Alph) (p q : Phase) (hp : phaseOf c = p)
    (hq : phaseOf c = q) : p = q := by rw [← hp, ← hq]

/-- 与 `phaseOf` 逐字同构、参数是纯码的版本（只为把 `let` 拆成可直接 `split` 的 `if`）。 -/
def phaseCode (n : ℕ) : Phase :=
  if n = 127 then .done
  else if n < 2000 then .lapChain
  else if n - 2000 ≤ 5 then .scan
  else if n - 2000 ≤ 13 then .inBlock else .rescan

/-- `phaseOf` 就是 `phaseCode` 作用在状态码上（逐字同构，`rfl`）。 -/
theorem phaseOf_eq_phaseCode (c : Cfg Q24 Alph) : phaseOf c = phaseCode (codeOf c) := rfl

theorem phaseCode_done_iff (n : ℕ) : phaseCode n = .done ↔ n = 127 := by
  unfold phaseCode
  by_cases h1 : n = 127
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]
    by_cases h2 : n < 2000
    · rw [if_pos h2]; simp [h1]
    · rw [if_neg h2]
      by_cases h3 : n - 2000 ≤ 5
      · rw [if_pos h3]; simp [h1]
      · rw [if_neg h3]
        by_cases h4 : n - 2000 ≤ 13
        · rw [if_pos h4]; simp [h1]
        · rw [if_neg h4]; simp [h1]

theorem phaseCode_lapChain_iff (n : ℕ) :
    phaseCode n = .lapChain ↔ n < 2000 ∧ n ≠ 127 := by
  unfold phaseCode
  by_cases h1 : n = 127
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]
    by_cases h2 : n < 2000
    · rw [if_pos h2]; simp [h1, h2]
    · rw [if_neg h2]
      split_ifs <;> simp_all

theorem phaseCode_scan_iff (n : ℕ) :
    phaseCode n = .scan ↔ 2000 ≤ n ∧ n - 2000 ≤ 5 := by
  unfold phaseCode
  by_cases h1 : n = 127
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]
    by_cases h2 : n < 2000
    · rw [if_pos h2]; simp [h1] <;> omega
    · rw [if_neg h2]
      by_cases h3 : n - 2000 ≤ 5
      · rw [if_pos h3]; simp <;> omega
      · rw [if_neg h3]
        by_cases h4 : n - 2000 ≤ 13
        · rw [if_pos h4]; simp <;> omega
        · rw [if_neg h4]; simp <;> omega

theorem phaseCode_inBlock_iff (n : ℕ) :
    phaseCode n = .inBlock ↔ 2000 ≤ n ∧ 6 ≤ n - 2000 ∧ n - 2000 ≤ 13 := by
  unfold phaseCode
  by_cases h1 : n = 127
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]
    by_cases h2 : n < 2000
    · rw [if_pos h2]; simp [h1] <;> omega
    · rw [if_neg h2]
      by_cases h3 : n - 2000 ≤ 5
      · rw [if_pos h3]; simp <;> omega
      · rw [if_neg h3]
        by_cases h4 : n - 2000 ≤ 13
        · rw [if_pos h4]; simp <;> omega
        · rw [if_neg h4]; simp <;> omega

theorem phaseCode_rescan_iff (n : ℕ) :
    phaseCode n = .rescan ↔ 2000 ≤ n ∧ 14 ≤ n - 2000 := by
  unfold phaseCode
  by_cases h1 : n = 127
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]
    by_cases h2 : n < 2000
    · rw [if_pos h2]; simp [h1] <;> omega
    · rw [if_neg h2]
      by_cases h3 : n - 2000 ≤ 5
      · rw [if_pos h3]; simp <;> omega
      · rw [if_neg h3]
        by_cases h4 : n - 2000 ≤ 13
        · rw [if_pos h4]; simp <;> omega
        · rw [if_neg h4]; simp <;> omega

/-- `done` 恰好是码 `127`。 -/
theorem phaseOf_done_iff (c : Cfg Q24 Alph) : phaseOf c = .done ↔ codeOf c = 127 := by
  rw [phaseOf_eq_phaseCode]; exact phaseCode_done_iff (codeOf c)

/-- `lapChain` 恰好是码 `< 2000` 且 `≠ 127`。 -/
theorem phaseOf_lapChain_iff (c : Cfg Q24 Alph) :
    phaseOf c = .lapChain ↔ codeOf c < 2000 ∧ codeOf c ≠ 127 := by
  rw [phaseOf_eq_phaseCode]; exact phaseCode_lapChain_iff (codeOf c)

/-- `scan` 恰好是写回码 `2000..2005`。 -/
theorem phaseOf_scan_iff (c : Cfg Q24 Alph) :
    phaseOf c = .scan ↔ 2000 ≤ codeOf c ∧ codeOf c - 2000 ≤ 5 := by
  rw [phaseOf_eq_phaseCode]; exact phaseCode_scan_iff (codeOf c)

/-- `inBlock` 恰好是写回码 `2006..2013`。 -/
theorem phaseOf_inBlock_iff (c : Cfg Q24 Alph) :
    phaseOf c = .inBlock ↔ 2000 ≤ codeOf c ∧ 6 ≤ codeOf c - 2000 ∧ codeOf c - 2000 ≤ 13 := by
  rw [phaseOf_eq_phaseCode]; exact phaseCode_inBlock_iff (codeOf c)

/-- `rescan` 恰好是写回码 `≥ 2014`。 -/
theorem phaseOf_rescan_iff (c : Cfg Q24 Alph) :
    phaseOf c = .rescan ↔ 2000 ≤ codeOf c ∧ 14 ≤ codeOf c - 2000 := by
  rw [phaseOf_eq_phaseCode]; exact phaseCode_rescan_iff (codeOf c)

/-! ## §4 任意带长：`BandOK (cfW w)` 对一切 `w ≥ 18` -/

/-- **验收 3（前提任意带长）**：L15q 只 `interval_cases` 到 `18..22`；这里用「右侧加长」的封闭性
    把前提推到**所有** `w ≥ 18`。带长确实是 `w`。 -/
theorem bandOK_cfW_any (w : ℕ) (h : 18 ≤ w) :
    BandOK (cfW w) ∧ bandWidth (cfW w) = w := by
  have he : cfW w = extCfg cLap (List.replicate (w - 18) (0 : Alph)) := by
    simp [cfW, SavitchBandSuffices.bandWidth_cLap]
  constructor
  · rw [he]
    exact bandOK_extend cLap _ SavitchBandPrecondition.band_ok_main
  · rw [he, SavitchBandSuffices.bandWidth_extCfg, SavitchBandSuffices.bandWidth_cLap,
      List.length_replicate]
    omega

/-! ## §5 验收 4：任意 `c` 的准确边界 -/

/-- **「任意 `c`」能证的那一半**：不管带多长、偏移 `10` 之后是什么，
    只要落在圈末检查点投影（相位 `done`、左侧空、块 `= 2`），就有 `R24b c 1`。
    `BandOK` 保留在前提里（这是写回前提）；证明不读带长，故对任意带长成立。 -/
theorem suffices_any_c (c : Cfg Q24 Alph) (hok : BandOK c)
    (hph : phaseOf c = .done) (hleft : c.left = [])
    (hb : blkReal24 c = scratchW 4 2) : R24b c 1 := by
  unfold R24b
  rw [hph]
  simp only [R24p]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [blkM_mdl_nil c 1 hleft, hb]
  · rw [blkM_mdl_nil c 1 hleft, modelK_mdl c 1 hleft (by decide)]

/-- 圈末真机（`run 34 cLap`）落在检查点投影：相位 `done`、左侧空、块 `= 2`。 -/
theorem lap_end_proj :
    phaseOf (realTM24.run 34 cLap) = .done ∧ (realTM24.run 34 cLap).left = [] ∧
      blkReal24 (realTM24.run 34 cLap) = scratchW 4 2 := by
  decide

/-- 真机跑完一圈后 `R24b` 成立（`n = 1`）。 -/
theorem R24b_lap_one : R24b (realTM24.run 34 cLap) 1 := by decide

/-- **非空**：块不对就假——跑完一圈的 `cLap` 说第 `2` 圈（块应为 `3`）不成立。 -/
theorem R24b_lap_two_false : ¬ R24b (realTM24.run 34 cLap) 2 := by decide

/-- 参数族 `18..40` 每个宽度跑完一圈后 `R24b` 都成立（L15q 只到 `22`）。 -/
theorem R24b_widths (w : ℕ) (h1 : 18 ≤ w) (h2 : w ≤ 40) :
    R24b (realTM24.run 34 (cfW w)) 1 := by
  interval_cases w <;> decide

/-! ## §6 反例：`BandOK` 不管带内容，跑一圈可以不给检查点 -/

/-- 改写带面第 `i` 格（构造反例用）。 -/
def setCell (b : List Alph) (i : ℕ) (a : Alph) : List Alph :=
  b.take i ++ a :: b.drop (i + 1)

/-- **反例配置**：带面与 `cLap` 只在偏移 `2` 差一格（改成非空白 `1`），
    所以 `BandOK` 照样成立，但机器读到的符号变了。 -/
def cBad : Cfg Q24 Alph :=
  ⟨cLap.state, [], blankA, (setCell (SavitchSimRel24.band24 cLap) 2 1).drop 1⟩

/-- 反例仍满足写回前提（只改了一格非空白内容）。 -/
theorem bandOK_cBad : BandOK cBad := by decide

/-- 反例跑完 `34` 步后不在检查点（块/状态不同）。 -/
theorem cBad_not_checkpoint : ¬ R24b (realTM24.run 34 cBad) 1 := by decide

/-- **「任意 `c`」不能证的那一半（反例）**：`BandOK c → 跑一圈后 R24b` 作为全称命题为假。
    前提只约束带面长度与走廊非空白，不约束走廊里写的是什么。 -/
theorem suffices_any_c_false :
    ¬ ∀ c : Cfg Q24 Alph, BandOK c → R24b (realTM24.run 34 c) 1 := by
  intro hall
  exact cBad_not_checkpoint (hall cBad bandOK_cBad)

/-! ## §7 带面读数定相位不可能（路线 B 的反例在这里，作为边界证据） -/

/-- 显式 11 格带面：偏移 `0` 空白、偏移 `1..10` 全是非空白 `1`（不引用 `cLap`，判定廉价）。 -/
def okBand : List Alph := blankA :: List.replicate 10 1

/-- 第一个配置：状态 `127`（相位 `done`）。 -/
def cA : Cfg Q24 Alph := ⟨(.inl (.inl (.inr z127)) : Q24), [], blankA, List.replicate 10 1⟩

/-- 第二个配置：**同一带面**，状态换成写回 `scan` 码 `2003`。 -/
def cB : Cfg Q24 Alph := ⟨(.inl (.inr (⟨3, by decide⟩ : RCode)) : Q24), [], blankA, List.replicate 10 1⟩

/-- 同带面（`band24` 不看状态）。 -/
theorem cB_band : SavitchSimRel24.band24 cB = SavitchSimRel24.band24 cA := rfl

/-- 两个配置都满足写回前提（带长 `11`、偏移 `0` 空白、走廊 `1..10` 非空白）。 -/
theorem bandOK_cA : BandOK cA := by decide
theorem bandOK_cB : BandOK cB := by decide

/-- 相位一个是 `done`（码 `127`）、一个是 `scan`（码 `2003`）。 -/
theorem phase_cA_cB : phaseOf cA = .done ∧ phaseOf cB = .scan ∧
    codeOf cA = 127 ∧ codeOf cB = 2003 := by decide

/-- **带面读数定相位不可能（路线 B 的正式反例）**：
    不存在只吃带面 `List Alph` 的谓词 `F` 能在所有 `BandOK` 配置上判「相位是 `done`」——
    `cA` 与 `cB` 带面逐格相同、都 `BandOK`，相位一个是 `done` 一个是 `scan`。
    所以二元化必须保留 `Cfg.state`（路线 A 的 `R24b` 正是如此）。 -/
theorem band_only_impossible :
    ¬ ∃ F : List Alph → Prop, ∀ c : Cfg Q24 Alph, BandOK c → (F (bandOf c) ↔ phaseOf c = .done) := by
  rintro ⟨F, hF⟩
  have h1 : BandOK cA := bandOK_cA
  have h2 : BandOK cB := bandOK_cB
  have e1 : F (bandOf cA) ↔ phaseOf cA = .done := hF cA h1
  have e2 : F (bandOf cB) ↔ phaseOf cB = .done := hF cB h2
  rw [show bandOf cB = bandOf cA from cB_band] at e2
  have hd : phaseOf cA = .done := phase_cA_cB.1
  have hs : phaseOf cB = .scan := phase_cA_cB.2.1
  have hcontra : phaseOf cB = .done := (e1.symm.trans e2).mp hd
  rw [hs] at hcontra
  exact (by decide : ¬ (Phase.scan = Phase.done)) hcontra

/-! ## §8 数字 -/

/-- **`23 ≠ 5`**：本卡实测宽度 `23` 个（`18..40`），L15q 只有 `5` 个（`18..22`）。 -/
theorem num_23_ne_5 : (23 : ℕ) ≠ 5 := by decide

/-- **`2 ≠ 3`**：圈末块 `2`，说第 `2` 圈要 `3`——差 `1`，`R24b` 非空。 -/
theorem num_2_ne_3 : (2 : ℕ) ≠ 3 := by decide

/-- **`127 ≠ 2003`**：同带面两配置的状态码差 `1876`，相位因此不同。 -/
theorem num_127_ne_2003 : (127 : ℕ) ≠ 2003 := by decide

#eval (bandWidth cLap, decide (BandOK cLap), decide (BandOK cBad), decide (BandOK cA), decide (BandOK cB))
#eval (List.range 23).map (fun i => (18 + i, decide (R24b (realTM24.run 34 (cfW (18 + i))) 1)))
#eval (decide (R24b (realTM24.run 34 cLap) 1), decide (R24b (realTM24.run 34 cLap) 2))
#eval (codeOf cLap, codeOf cA, codeOf cB, repr (phaseOf cA), repr (phaseOf cB))
#eval (q24Code (realTM24.run 34 cBad).state, headPos24 (realTM24.run 34 cBad),
  readScratchW (blkReal24 (realTM24.run 34 cBad)) 4)

/-! ## §9 公理表 -/

#print axioms codeOf_mdl
#print axioms headPos_mdl
#print axioms blkM_mdl_nil
#print axioms modelVal_mdl
#print axioms modelK_mdl
#print axioms R24p_congr
#print axioms R24b_iff_R24p
#print axioms R24b_iff_R24p_nil
#print axioms phaseOf_code
#print axioms phaseOf_det
#print axioms phaseOf_done_iff
#print axioms phaseOf_lapChain_iff
#print axioms phaseOf_scan_iff
#print axioms phaseOf_inBlock_iff
#print axioms phaseOf_rescan_iff
#print axioms bandOK_cfW_any
#print axioms suffices_any_c
#print axioms lap_end_proj
#print axioms R24b_lap_one
#print axioms R24b_lap_two_false
#print axioms R24b_widths
#print axioms bandOK_cBad
#print axioms cBad_not_checkpoint
#print axioms suffices_any_c_false
#print axioms cB_band
#print axioms bandOK_cA
#print axioms bandOK_cB
#print axioms phase_cA_cB
#print axioms band_only_impossible
#print axioms num_23_ne_5
#print axioms num_2_ne_3
#print axioms num_127_ne_2003

end SavitchBandAnyC
end PvsNP
