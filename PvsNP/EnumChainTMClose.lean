import PvsNP.EnumChainTM
import PvsNP.HaltBound

/-!
# L75：`closeTM` 两笔账 —— 理想入口的终点 + 停机机器版

`NOTES_L69_FINAL.md` §4 说 `sliceFamilyCorrect_final_of_slots` 还欠两条，都在
`EnumChainTM` 层：

* **`hideal`**（喂 `Assembly2.wholeChain_space_le_handoff`，即
  `SliceFamilyChainSpace.frontChain_space_le_handoff` 的 `hideal` 槽）——它的逐字形状是

  ```
  ∀ j ≤ s, ((chainTM B l.length).run j
      ((chainTM B l.length).init
        (encInput (mOf x) (l.flatMap CodeBits.unary) (List.replicate (mOf x) false)))).space ≤ Bsp0
  ```

  `EnumChainTM.chainTM_space_le` 把它当参数收（`hspace`），**那台 `closeTM` 的终点账
  没有现成定理**。本文件补的是：`closeTM` 在**理想入口**上的终点格局（精确带形）与
  全程空间账，再把它们塞回 `chainTM_space_le`，得到**零空间假设**的
  `chainTM_space_le_ideal`（及 `dT5` 数字版）。

* **`hhalt`** —— 链在 `(m+1)+(l.sum+l.length)+1+N` 步内停机的账。本文件给出
  `closeTM` 的**停机机器版**（`closeTM_ideal_halted` / `closeTM_halted_le`，步数
  `(2m+2)+1+K` 是显式式子），再经 `stripClose` 的步数账搬到整链
  （`chainTM_halted_iff_ideal` / `chainTM_ideal_halted_le`）。

## `1 ≤ m` 落在哪

整份文件里 `hm : 1 ≤ m` 只用在三处、都是**非空候选**这一件事：

1. `replicate_false_cons hm`：`replicate m false = false :: replicate (m-1) false`
   （把「`m` 位全零候选」拆成首字符 + 尾串，喂 `stripClose_run` 的 `c :: cs` 形状）；
2. 上游 `closeTM_run_from_handoff` / `closeTM_step_handoff` 里的 `pad_run_rep hm`
   （补空白机的 `2m+2` 步账）；
3. `chainTM_space_le` 里的 `hlen : (c :: cs).length = m`。

`m = 0` 时链的入口就是空串，`stripTM` 的剥段账另有分支（见 `NOTES_L72_FRONT0.md`
的零预算前端）；本文件不覆盖那一支。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace EnumChain

open PvsNP.EnumLoop
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## 1. `closeTM` 理想入口的终点：精确带形

理想入口是 `(closeTM B).init (List.replicate m false)`（格数 `= m`，见
`EnumChainTM.close_init_space`）。枚举段在 `K` 步落在 `c`、且之前不落拒绝时，
`closeTM` 在 `(2m+2)+1+K` 步的格局逐字是 `seqWrap c` —— 补空白 `2m+2` 步、
交接 `1` 步、枚举 `K` 步。 -/

/-- **`closeTM` 理想入口的终点格局（精确带形）**：枚举段第 `K` 步落在 `c`
（且 `i < K` 都不落拒绝），则整条 `补空白 ▸ 枚举` 在 `(2m+2)+1+K` 步的格局
逐字是 `seqWrap c`。 -/
theorem closeTM_ideal_final (B : TM Qb (Option Bool)) {m K : ℕ} (hm : 1 ≤ m)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hrun : (loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject) :
    (closeTM B).run ((2 * m + 2) + 1 + K) ((closeTM B).init (List.replicate m false))
      = seqWrap (Q₁ := Fin 4) c :=
  closeTM_run_from_handoff B hm c hrun hnr

/-- **终点格数**：`seqWrap` 只抬状态、不动带子，所以终点格数就是枚举段终点的格数
`c.space`。配合 `close_init_space`（入口 `= m`），这条就是「理想入口那趟」的两个书挡。 -/
theorem closeTM_ideal_final_space (B : TM Qb (Option Bool)) {m K : ℕ} (hm : 1 ≤ m)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hrun : (loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject) :
    ((closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (List.replicate m false))).space = c.space := by
  rw [closeTM_ideal_final B hm hrun hnr]
  exact seqWrap_space c

/-- **`closeTM` 在 `(2m+2)+1+K` 步停机**（枚举段第 `K` 步停在 `c` 且 `c` 是停机态）。

`halted` 是真的**证出来的**（不是假设）：`seqWrap` 那一步把停机态抬成 `Sum.inr`，
于是 `closeTM` 停下 ⟺ 枚举段停下（`seq_halted_seqWrap`）。 -/
theorem closeTM_ideal_halted (B : TM Qb (Option Bool)) {m K : ℕ} (hm : 1 ≤ m)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hrun : (loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted c) :
    (closeTM B).halted ((closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (List.replicate m false))) := by
  rw [closeTM_ideal_final B hm hrun hnr]
  exact (seq_halted_seqWrap padBlankTM (loopTM B) c).2 hch

/-- **理想入口的全程空间账（零假设版）**：给定枚举段 `0..K` 的格数界 `Bsp` 与
「`K` 步停下」，`closeTM` 从 `(closeTM B).init (replicate m false)` 出发
`0..N` 全程装得进 `Bsp`。

注意 `N` 是**任意**的（不需要 `N ≥ (2m+2)+1+K`）：用
`HaltBound.space_le_of_halted_run`，`K` 之前靠单调性、`K` 之后靠停机冻结，两边都不需要
「`N` 得够大」这个限制。 -/
theorem closeTM_ideal_space_le (B : TM Qb (Option Bool)) {m K N Bsp : ℕ} (hm : 1 ≤ m)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hrun : (loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted c) (hsp : c.space ≤ Bsp) :
    ∀ i ≤ N, ((closeTM B).run i ((closeTM B).init (List.replicate m false))).space ≤ Bsp := by
  have hhalt : (closeTM B).halted
      ((closeTM B).run ((2 * m + 2) + 1 + K)
        ((closeTM B).init (List.replicate m false))) :=
    closeTM_ideal_halted B hm hrun hnr hch
  have hfin : ((closeTM B).run ((2 * m + 2) + 1 + K)
      ((closeTM B).init (List.replicate m false))).space ≤ Bsp := by
    rw [closeTM_ideal_final_space B hm hrun hnr]
    exact hsp
  exact PvsNP.HaltBound.space_le_of_halted_run (closeTM B) hhalt hfin

/-! ## 2. `closeTM` 的停机机器版（抬到任意 `N`）

§1 已经证出 `(2m+2)+1+K` 步停在 `seqWrap c`（`closeTM_ideal_halted`）；这里把它沿
停机冻结抬到任意 `N ≥ (2m+2)+1+K`。步数 `N` 有显式式子（补空白 `2m+2` + 交接 `1`
+ 枚举 `K`），这就是喂 `hhalt` 的形状。 -/

/-- **停机时刻可以往上抬到任意 `N ≥ (2m+2)+1+K`**（停机后冻结）。这就是喂
`hhalt` 的形状：步数 `N` 有显式式子（补空白 `2m+2` + 交接 `1` + 枚举 `K`）。 -/
theorem closeTM_halted_le (B : TM Qb (Option Bool)) {m K N : ℕ} (hm : 1 ≤ m)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hrun : (loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted c) (hKN : (2 * m + 2) + 1 + K ≤ N) :
    (closeTM B).halted ((closeTM B).run N ((closeTM B).init (List.replicate m false))) :=
  PvsNP.HaltBound.halted_run (closeTM B) (closeTM_ideal_halted B hm hrun hnr hch) hKN

/-- **停机机器版（`closeTM` 直接以 `init (replicate m false)` 入口表述）**：
「枚举段在 `K` 步内停下」是唯一的语义前提；两个结论都是 `closeTM` 机层的：
`(2m+2)+1+K` 步停机、且 `0..N` 全程 `≤ Bsp`。 -/
theorem closeTM_ideal_halt_and_space (B : TM Qb (Option Bool)) {m K N Bsp : ℕ} (hm : 1 ≤ m)
    {c : Cfg (Qb ⊕ Fin 6) (Option Bool)}
    (hrun : (loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1) = c)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted c) (hsp : c.space ≤ Bsp)
    (hKN : (2 * m + 2) + 1 + K ≤ N) :
    (closeTM B).halted ((closeTM B).run N ((closeTM B).init (List.replicate m false)))
      ∧ ∀ i ≤ N, ((closeTM B).run i
          ((closeTM B).init (List.replicate m false))).space ≤ Bsp :=
  ⟨closeTM_halted_le B hm hrun hnr hch hKN,
    closeTM_ideal_space_le B hm hrun hnr hch hsp⟩

/-! ## 3. 搬到整链：步数账 `s = (m+1) + (l.sum+l.length) + 1 + N`

`stripClose_run`（`EnumStrip` §9）已经给出「`K` 步剥段 + `1` 步交接 + `N` 步枚举」
的逐字格局。这里把它包成三条主线要用的形状：

* `chainTM_steps` —— 逐字格局（步数账本体）；
* `chainTM_halted_iff_ideal` —— 整链停机 **⟺** `closeTM` 从理想入口停机（只换状态）；
* `chainTM_ideal_halted_le` —— 整链在 `s` 步停机（喂 `hhalt`）。 -/

/-- **整链步数账（逐字格局）**：`s := (m+1) + (l.sum+l.length) + 1 + N`
（= 剥段 `m+1+l.sum+l.length` 步 + 交接 `1` 步 + 枚举 `N` 步），终点是
「`closeTM B` 从**理想入口**跑 `N` 步」包在 `Sum.inr` 里。 -/
theorem chainTM_steps (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m) (l : List ℕ)
    (hl : l ≠ []) (a : Bool) (as : List Bool) (c : Bool) (cs : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (N : ℕ) :
    (chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (c :: cs))) =
      ⟨Sum.inr ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).state,
        ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).left,
        ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).head,
        ((closeTM B).run N ⟨(closeTM B).start,
            List.replicate ((m + 1) + (l.sum + l.length)) none, some c, pack cs⟩).right⟩ :=
  stripClose_run B m hm l hl a as c cs htab N

/-- **整链停机 ⟺ `closeTM` 从理想入口停机**（理想入口 = `replicate m false`）。
只换状态、不动带子：`stripClose_run_state` 说第 `s` 步的状态就是
`Sum.inr (closeTM 第 N 步的状态)`，而停机只看状态。 -/
theorem chainTM_halted_iff_ideal (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) (N : ℕ) :
    (chainTM B l.length).halted
        ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))))
      ↔ (closeTM B).halted ((closeTM B).run N ((closeTM B).init (List.replicate m false))) := by
  have hrep := replicate_false_cons hm
  simp only [TM.halted]
  rw [hrep, stripClose_run_state B m hm l hl a as false (List.replicate (m - 1) false) htab N]
  simp only [chainTM, stripCloseTM, TM.seq, Sum.inr.injEq]

/-- **整链在 `s` 步停机**（喂 `hhalt`）：唯一语义前提是枚举段 `K` 步停在 `c`、之前不落拒绝；
`s = (m+1)+(l.sum+l.length)+1+N` 且 `N ≥ (2m+2)+1+K`。 -/
theorem chainTM_ideal_halted_le (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K N : ℕ}
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)))
    (hKN : (2 * m + 2) + 1 + K ≤ N) :
    (chainTM B l.length).halted
      ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))) := by
  rw [chainTM_halted_iff_ideal B m hm l hl a as htab N]
  exact closeTM_halted_le B hm rfl hnr hch hKN

/-- **整链空间账（理想入口，零空间假设）**：这就是 `frontChain_space_le_handoff` 的
`hideal` 槽（取 `m := mOf x`、`l := l`、`Bsp0 := 2·(|x|+1)`）。

`hloop` / `hch` / `hnr` 三条是枚举段那半台机在**理想入口**上的账（由
`SpaceBoundTM.loopTM_*_halt_space` 或 `EnumChainTM.loop_homeBlanks_found_space` 供给）；
`hm : 1 ≤ m` 是候选非空（见文件头）。 -/
theorem chainTM_space_le_ideal (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K N : ℕ}
    (hloop : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + N,
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1 := by
  have hrep := replicate_false_cons hm
  -- `closeTM` 理想入口 `0..N` 全程 `≤ m+3`（终点账 `hloop K` + 停机冻结）
  have hspc : ∀ i ≤ N, ((closeTM B).run i
      ((closeTM B).init (List.replicate m false))).space ≤ m + 3 :=
    closeTM_ideal_space_le B hm rfl hnr hch (hloop K le_rfl)
  -- 塞进 `chainTM_space_le`（`hspace` 槽）：理想入口 + 剥段远端空白
  have hmain := chainTM_space_le (B := B) m hm l hl a as false
    (List.replicate (m - 1) false) htab (by simp; omega) (N := N)
    (hspace := fun i hi => by
      have h := hspc i hi
      simpa [hrep] using h)
  intro i hi
  have h := hmain i hi
  simpa [hrep] using h

/-- **`hideal` 直接供给版**：链从理想入口出发 `0..s` 全程装得进 `Bsp0`，只要 `Bsp0`
装得下 `2·(|x|+1)`。`s` 是**任意**的（停机后冻结，时间再长也装得下）——
所以 `hideal` 的步数 `s` 不需要和停机时刻挂钩。

这就是 `SliceFamilyChainSpace.frontChain_space_le_handoff` 的 `hideal` 槽：取
`m := mOf x`、`Bsp0 := Bsp0`（`hB` 就是「`Bsp0` 是多项式」那一句）。 -/
theorem chainTM_space_le_handoff (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K N s Bsp0 : ℕ}
    (hloop : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)))
    (hKN : (2 * m + 2) + 1 + K ≤ N)
    (hB : 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length + 1) ^ 1
      ≤ Bsp0) :
    ∀ i ≤ s,
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space ≤ Bsp0 := by
  -- 链在 `(m+1)+(l.sum+l.length)+1+N` 步停机（`hhalt` 的另一半）
  have hhalt := chainTM_ideal_halted_le B m hm l hl a as htab hnr hch hKN
  -- 停机时刻那一刻装得进 `Bsp0`
  have hfin : ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + N)
      ((chainTM B l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space ≤ Bsp0 :=
    le_trans (chainTM_space_le_ideal B m hm l hl a as htab (N := N)
      hloop hnr hch _ le_rfl) hB
  -- 停机后冻结：整段 `0..s` 全程装得下
  exact PvsNP.HaltBound.space_le_of_halted_run (chainTM B l.length) hhalt hfin

/-- **`hhalt` 直接供给版**：链在 `s ≥ (m+1)+(l.sum+l.length)+1+N` 步内已经停下
（停机是证出来的，不是假设）。这就是 `frontChain_space_le_handoff` 的 `hhalt` 槽。 -/
theorem chainTM_ideal_halted_budget (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K N s : ℕ}
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)))
    (hKN : (2 * m + 2) + 1 + K ≤ N)
    (hs : (m + 1) + (l.sum + l.length) + 1 + N ≤ s) :
    (chainTM B l.length).halted
      ((chainTM B l.length).run s
        ((chainTM B l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))) :=
  PvsNP.HaltBound.halted_run (chainTM B l.length)
    (chainTM_ideal_halted_le B m hm l hl a as htab hnr hch hKN) hs

/-! ## 4. `dT5` 数字版（`space ≤ n^dT5 + dT5` 形）

把 §3 的 `2·(|x|+1)` 换成 `T5.dT5` 幂：`2(n+1) ≤ 13(n+1) ≤ n^dT5 + dT5`
（`T5.thirteen_le_pow`）。步数预算也换成显式 `(2m+2)+1+(|x|^dT5+dT5)` ——
`|x| = encInput 长度`。 -/

/-- `2·(n+1) ≤ n^dT5 + dT5`（先 `2 ≤ 13`、再 `T5.thirteen_le_pow`）。 -/
theorem two_mul_succ_le_dT5 (n : ℕ) : 2 * (n + 1) ≤ n ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
  have h1 : 2 * (n + 1) ≤ 13 * (n + 1) := Nat.mul_le_mul_right _ (by norm_num)
  have h2 : 13 * (n + 1) ≤ n ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
    have := PvsNP.T5.thirteen_le_pow n
    simpa using this
  exact le_trans h1 h2

/-- **整链空间账（理想入口，`n^dT5 + dT5` 形）**：`n = |x| = encInput 长度`。 -/
theorem chainTM_space_le_dT5 (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K N : ℕ}
    (hloop : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1))) :
    ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + N,
      ((chainTM B l.length).run i
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
        ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
            ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
  have hmain := chainTM_space_le_ideal B m hm l hl a as htab (N := N) hloop hnr hch
  intro i hi
  have h := hmain i hi
  have h2 : 2 * ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
      + 1) ^ 1
      ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
          ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
    rw [pow_one]
    exact two_mul_succ_le_dT5 _
  exact le_trans h h2

/-- **整链 `dT5` 预算版（步数与空间都是显式式子）**：枚举段停机预算
`K ≤ |x|^dT5 + dT5`，则整链在
`s = (m+1)+(l.sum+l.length)+1+((2m+2)+1+(|x|^dT5+dT5))` 步内停机、全程 `≤ |x|^dT5+dT5`。

两个结论都**没有** `∃ K`：步数是输入长度的多项式，喂 `hhalt` / `acceptsInSpace`。 -/
theorem chainTM_ideal_bound_dT5 (B : TM Qb (Option Bool)) (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) {K : ℕ}
    (hloop : ∀ i ≤ K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).space ≤ m + 3)
    (hnr : ∀ i < K, ((loopTM B).run i
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)).state ≠ (loopTM B).reject)
    (hch : (loopTM B).halted ((loopTM B).run K
      (homeBlanks (Sum.inl B.start) (List.replicate m false) 1)))
    (hK : K ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
        ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) :
    (chainTM B l.length).halted
        ((chainTM B l.length).run ((m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 +
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
              ^ PvsNP.T5.dT5 + PvsNP.T5.dT5)))
          ((chainTM B l.length).init
            (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))))
      ∧ ∀ i ≤ (m + 1) + (l.sum + l.length) + 1 + ((2 * m + 2) + 1 +
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
              ^ PvsNP.T5.dT5 + PvsNP.T5.dT5)),
          ((chainTM B l.length).run i
              ((chainTM B l.length).init
                (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).space
            ≤ (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
                ^ PvsNP.T5.dT5 + PvsNP.T5.dT5 := by
  have hKN : (2 * m + 2) + 1 + K ≤ (2 * m + 2) + 1 +
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
          ^ PvsNP.T5.dT5 + PvsNP.T5.dT5) := by omega
  exact ⟨chainTM_ideal_halted_le B m hm l hl a as htab hnr hch hKN,
    chainTM_space_le_dT5 B m hm l hl a as htab hloop hnr hch⟩

/-! ## 5. 公理审计 -/

#print axioms PvsNP.EnumChain.closeTM_ideal_final
#print axioms PvsNP.EnumChain.closeTM_ideal_final_space
#print axioms PvsNP.EnumChain.closeTM_ideal_space_le
#print axioms PvsNP.EnumChain.closeTM_ideal_halted
#print axioms PvsNP.EnumChain.closeTM_halted_le
#print axioms PvsNP.EnumChain.closeTM_ideal_halt_and_space
#print axioms PvsNP.EnumChain.chainTM_steps
#print axioms PvsNP.EnumChain.chainTM_halted_iff_ideal
#print axioms PvsNP.EnumChain.chainTM_ideal_halted_le
#print axioms PvsNP.EnumChain.chainTM_space_le_ideal
#print axioms PvsNP.EnumChain.chainTM_space_le_handoff
#print axioms PvsNP.EnumChain.chainTM_ideal_halted_budget
#print axioms PvsNP.EnumChain.two_mul_succ_le_dT5
#print axioms PvsNP.EnumChain.chainTM_space_le_dT5
#print axioms PvsNP.EnumChain.chainTM_ideal_bound_dT5

end EnumChain
end PvsNP
