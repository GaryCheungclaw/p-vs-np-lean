import PvsNP.CodeOracleRoute

/-!
# L255 · A 路线后半段：`PSPACE ⊆ P^{A}` 的**义务形状**（设计钉子）

本文件**不**证 `PSPACE ⊆ OracleP codeOracle2`（那是打印机机器的活，`CodePrinter.lean` 在跑）。
它只把那条大定理**拆到不能再拆**，并且把「拆出来的形式」本身证成定理：

1. `PSPACE` 恰好是所有 `SpaceDecider` 语言的并（`mem_PSPACE_iff_exists_decider`）
   ⇒ `PSPACE ⊆ P^A` 等价于**逐台** decider 的 `∈ P^A`（`pspace_subset_oracleP_iff`）。
2. 逐台的义务 = 「一台多项式时间 OTM，问对那**唯一一句**查询」
   （`PrinterObligation`）。这是**语义层**，本文件证死：
   义务 ⇒ `∈ OracleP`（`deciderLang_mem_OracleP_of_printer`）。
3. 于是 `PSPACE ⊆ P^A` ⇔ 存在一族打印机（`pspace_subset_OracleP_of_printers`，
   以及反向 `..._iff` 在 `OracleP` 侧不需要，见 NOTES §3）。

**没有引入 `≤ₚ` 的一般理论**：`OracleP` 本身就是「多项式时间可问出」，
`PSPACE ⊆ P^A` 就是 `PSPACE ⊆ OracleP A`（见 NOTES §2 为什么这比经典 `≤ₚ`+完全性便宜）。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有文件。
-/

namespace PvsNP

open Polynomial

/-! ## 1. decider 的语言 与 `PSPACE` 的并 -/

/-- 一台 `SpaceDecider` 判定的语言（与 `PSPACE` 定义里那行逐字相同）。 -/
def deciderLang (s : SpaceDecider) : Language :=
  {x | acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}

theorem deciderLang_mem_PSPACE (s : SpaceDecider) : deciderLang s ∈ PSPACE :=
  ⟨s, fun _ => Iff.rfl⟩

/-- `PSPACE` 正是全体 `deciderLang` 的并（定义展开，双向都真）。 -/
theorem mem_PSPACE_iff_exists_decider {L : Language} :
    L ∈ PSPACE ↔ ∃ s : SpaceDecider, L = deciderLang s := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, Set.ext (fun x => hs x)⟩
  · rintro ⟨s, rfl⟩
    exact deciderLang_mem_PSPACE s

/-- **逐台化**：`PSPACE ⊆ P^A` ⟺ 每台 decider 的语言都在 `P^A` 里。

这就是「后半段到底要证几条」的答案：**一个 `s` 一条**，没有别的假设。 -/
theorem pspace_subset_oracleP_iff (A : List Bool → Bool) :
    PSPACE ⊆ OracleP A ↔ ∀ s : SpaceDecider, deciderLang s ∈ OracleP A := by
  constructor
  · intro h s
    exact h (deciderLang_mem_PSPACE s)
  · intro h L hL
    obtain ⟨s, rfl⟩ := mem_PSPACE_iff_exists_decider.1 hL
    exact h s

/-! ## 2. 单台的义务：一台打印机 + 一句查询 -/

/-- **打印机义务**（纯语义，不含停机/步数）：这台 OTM 在 `p (|x|)` 步后对
`x` 的接受-真值，等于「问 `codeOracle2` 那句 `codeQuery s x (|x|^s.d + s.d)`」的答案。

注意查询里的预算是 `|x|^{s.d} + s.d` —— **正好**是 `PSPACE` 定义里的空间口径；
于是 `codeOracle2_codeQuery` 一展开，那句查询的答案就是 `x ∈ deciderLang s`。 -/
def PrinterObligation (s : SpaceDecider) {k m : ℕ} (M : OTM (Fin k) (Fin m))
    (p : ℕ[X]) : Prop :=
  ∀ x : List Bool,
    (M.orun codeOracle2 (p.eval x.length) (M.oinit x)).cfg.state = M.accept ↔
      codeOracle2 (codeQuery s x (x.length ^ s.d + s.d)) = true

/-- **义务 ⇒ 成员**：单台 decider 落进 `P^{codeOracle2}`。

只吃两条：义务（语义）+ 停机（`OracleP` 的定义要求，`ODecidesInTime` 里那一半）。 -/
theorem deciderLang_mem_OracleP_of_printer (s : SpaceDecider) {k m : ℕ}
    (M : OTM (Fin k) (Fin m)) (p : ℕ[X])
    (hhalt : ∀ x : List Bool,
      M.toTM.halted (M.orun codeOracle2 (p.eval x.length) (M.oinit x)).cfg)
    (hob : PrinterObligation s M p) :
    deciderLang s ∈ OracleP codeOracle2 := by
  refine ⟨k, m, M, p, fun x => ⟨?_, ?_⟩⟩
  · -- 停机：`OracleP` 要的是 `toTM.halted`
    exact hhalt x
  · show ((M.orun codeOracle2 (p.eval x.length) (M.oinit x)).cfg.state = M.accept)
      ↔ x ∈ deciderLang s
    rw [hob x, codeOracle2_codeQuery]
    rfl

/-! ## 3. 总装：一族打印机 ⇒ `PSPACE ⊆ P^{codeOracle2}` -/

/-- **后半段的最终形状**：只要**每台** decider 都有一台打印机（带停机 + 义务），
`PSPACE ⊆ P^{codeOracle2}` 就下来了 —— 这一步**不是**缺口，是纯组装。 -/
theorem pspace_subset_OracleP_of_printers
    (h : ∀ s : SpaceDecider, ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      (∀ x : List Bool, M.toTM.halted (M.orun codeOracle2 (p.eval x.length) (M.oinit x)).cfg) ∧
        PrinterObligation s M p) :
    PSPACE ⊆ OracleP codeOracle2 := by
  refine (pspace_subset_oracleP_iff codeOracle2).2 (fun s => ?_)
  obtain ⟨k, m, M, p, hhalt, hob⟩ := h s
  exact deciderLang_mem_OracleP_of_printer s M p hhalt hob

/-- 与 `CodeOracleRoute` 的接口对上：`PSPACE ⊆ P^{codeOracle2}` 一旦有了，
BGS 方向就只剩切片义务（这里只重述，不新造）。 -/
theorem collapse_of_printers_and_slice
    (h : ∀ s : SpaceDecider, ∃ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (p : ℕ[X]),
      (∀ x : List Bool, M.toTM.halted (M.orun codeOracle2 (p.eval x.length) (M.oinit x)).cfg) ∧
        PrinterObligation s M p)
    (hSlice : SliceGapFor codeOracle2) :
    ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  codeOracle_route_of_slice (pspace_subset_OracleP_of_printers h) hSlice

/-! ## 4. 查询长度：打印机「一句查询」的尺寸账 -/

/-- 查询串的精确长度（`codeOracle2` 那句查询的尺寸）。 -/
theorem codeQuery_len_eq (s : SpaceDecider) (x : List Bool) :
    (codeQuery s x (x.length ^ s.d + s.d)).length =
      (x.length + 1) + x.length + ((x.length ^ s.d + s.d) + 1) + (codeTail s).length :=
  codeQuery_length s x _

/-- 尺寸账的干净形式：`2|x| + |x|^d + d + |tail| + 2`。
（这台打印机的**步数**账不在这里 —— 那要 `CodePrinter` 的 run 闭式，见 NOTES §4 卡片 P3。） -/
theorem codeQuery_len_eq' (s : SpaceDecider) (x : List Bool) :
    (codeQuery s x (x.length ^ s.d + s.d)).length =
      2 * x.length + x.length ^ s.d + s.d + (codeTail s).length + 2 := by
  rw [codeQuery_len_eq]; omega

end PvsNP

#print axioms PvsNP.deciderLang_mem_PSPACE
#print axioms PvsNP.mem_PSPACE_iff_exists_decider
#print axioms PvsNP.pspace_subset_oracleP_iff
#print axioms PvsNP.deciderLang_mem_OracleP_of_printer
#print axioms PvsNP.pspace_subset_OracleP_of_printers
#print axioms PvsNP.collapse_of_printers_and_slice
#print axioms PvsNP.codeQuery_len_eq
#print axioms PvsNP.codeQuery_len_eq'
