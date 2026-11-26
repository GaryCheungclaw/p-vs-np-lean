import PvsNP.CollapseFinal
import PvsNP.SpaceBound3
import PvsNP.SpaceEnum
import PvsNP.TagDecode

/-!
# 缺口 #3：ask 应答设备（自指的核心）

`PvsNP/Collapse.lean:109`（`SliceGap`）要求一台**不带 oracle**的 `SpaceDecider`，
在空间 `|x|^d + d` 内判定 `sliceLang j q`。语义上，这台机器必须替
`enumDecider j` 这台 OTM 回答它在运行中发出的**每一个**查询；而
`upspaceOracle (tagEncode i z)` 的真值就是「第 `i` 台 space 机器在 `z` 上、
空间 `|z|^{d_i} + d_i` 内接受」。

所以 ask 设备要干的事，本质是一个**自指**问题：给我一个编号 `i` 和串 `z`，
我自己（一台有限机器）得算出「`i` 号机器在 `z` 上跑得下来吗」。

本文件只做三件事：

1. **把要求钉死**（§1）：三个 `Prop`，逐条对应「忠实于 oracle」「单一多项式空间」
   「`Collapse.lean:109` 逐字」。不弱化：忠实性是对**每个** `w` 的点值等式。
2. **把结构障碍钉死**（§2）：可证明的两条 ——
   * 查询所需空间**无界**（`query_space_unbounded`）：对任何 `D` 都有一个 tag，
     忠实回答它要 `|z|^{d_i} + d_i > |z|^D + D`；
   * **截断就是换了 oracle**（`upspaceOracleTrunc_ne`）：把指数截到 `D` 的方案
     （`SpaceBound3.boundedOracle` 的思路）给出的**不是** `upspaceOracle`。
3. **最小原型**（§3 + §4）：
   * §3：`SliceGap` 的一个**真实实例** —— 内层机器是「一律拒绝」的那台，
     `sliceLang = ∅`，于是空语言判定机就是答案（诚实标注：这是退化情形，不含自指）；
   * §4：把「解析查询串」这一条单独做出来：`isTagB` 的纯函数规格（`isTagB_iff`）
     与一台真正扫描的 `Fin 3` 机器 `tagScanTM`（`tagScan_scan` 给出显式轨迹）。

诚实口径见 `NOTES_ORACLE.md`：§2 的两条说明**忠实设备在多项式空间里做不成**，
而 §3/§4 说明「能做的部分」本身不硬，硬的是「跑内层机器」那一格。

判据：零 sorry、零 admit，公理只 `propext / Classical.choice / Quot.sound`。
-/

namespace PvsNP

open Polynomial Function

/-! ## 1. 要求（逐条，不弱化） -/

/-- **「在某空间内算出一个布尔函数」**：机器必须在预算内**停机**并且答案对。
这是比 `acceptsInSpace ... = true ↔ ...` 更严的口径（后者允许「空间爆了 ⇒ false」）。 -/
def ComputesBoolInSpace {k m : ℕ} (M : TM (Fin k) (Fin m)) (f : List Bool → Bool)
    (S : ℕ → ℕ) : Prop :=
  ∀ x, ∃ c : Cfg (Fin k) (Fin m),
    M.runInSpace (S x.length) (configCount k m (S x.length)) (M.init x) = some c ∧
      ((c.state = M.accept ∧ f x = true) ∨ (c.state = M.reject ∧ f x = false))

/-- **要求 A（忠实，点值等式）**：设备对**每个**缓冲区 `w` 都得给出 `upspaceOracle w`。
`upspaceOracle` 是一个函数 `List Bool → Bool`，所以它的值就是规格本身 —— 这里是
「不许弱化」的落点：没有「只在可达缓冲上对」这种折扣。 -/
def AnswersUpspace (O : List Bool → Bool) : Prop := ∀ w, O w = upspaceOracle w

/-- **要求 A′（空间形态）**：上面那件事由**一台**不带 oracle 的机器、
用**一个固定的**多项式预算 `n^D + D` 完成。 -/
def AnswersUpspaceInSpace (D : ℕ) : Prop :=
  ∃ (k m : ℕ) (M : TM (Fin k) (Fin m)),
    ComputesBoolInSpace M upspaceOracle (fun n => n ^ D + D)

/-- **要求 B（`Collapse.lean:109` 逐字，`s` 显式）**。 -/
def SliceSpec (j : ℕ) (q : ℕ[X]) (s : SpaceDecider) : Prop :=
  ∀ x, acceptsInSpace s.M x (x.length ^ s.d + s.d) = true ↔ x ∈ sliceLang j q

/-- 核对：`SliceSpec` 打包成 `∃ s` 就是 `CollapseFinal.SliceGap`（`109` 行逐字）。 -/
theorem sliceGap_iff_exists_sliceSpec (j : ℕ) (q : ℕ[X]) :
    CollapseFinal.SliceGap j q ↔ ∃ s : SpaceDecider, SliceSpec j q s :=
  Iff.rfl

/-- **要求 C（单条查询的空间账）**：`upspaceOracle` 在 tag `tagEncode i z` 上的值
就是「`i` 号机器在 `z` 上、空间 `|z|^{d_i}+d_i` 内接受」。忠实设备必须复现这个值，
而它自己的预算是 `|z|^D + D`。 -/
theorem query_truth (i : ℕ) (z : List Bool) :
    upspaceOracle (tagEncode i z) = true ↔
      acceptsInSpace (enumSpaceDecider i).M z
        (z.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d) = true :=
  upspaceOracle_tag_iff i z

/-! ## 2. 结构障碍（可证的两条） -/

/-- 全接受的 space 机器（`start = accept`，一开始就停，指数 `0`）。 -/
def acceptAllSD : SpaceDecider where
  k := 1
  m := 1
  M := TM.ofData (0, 0, 0, 0, fun _ => 0, fun _ _ => (0, 0, Dir.stay))
  d := 0

/-- `enumSpaceDecider` 的指数无界（`spaceDeciderOf_d_unbounded` 的同款论证）。 -/
theorem enumSpaceDecider_d_unbounded (D : ℕ) : ∃ i : ℕ, D < (enumSpaceDecider i).d := by
  classical
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective
    (⟨1, 1, acceptAllSD.M, D + 1⟩ : SpaceDecider)
  refine ⟨i, ?_⟩
  rw [hi]
  exact Nat.lt_succ_self D

/-- **① 需要多少空间**：对任何固定的 `D`，都存在一个 tag，其**忠实答案**所需的
空间 `|z|^{d_i} + d_i` 严格超过预算 `|z|^D + D`。

取 `|z| = 2` 时就是 `2^D + D < 2^{D+1} + (D+1)`：差一个因子 2，且随 `D` 无限拉开。 -/
theorem query_space_unbounded (D : ℕ) :
    ∃ i : ℕ, ∃ z : List Bool, 2 ≤ z.length ∧
      z.length ^ D + D < z.length ^ (enumSpaceDecider i).d + (enumSpaceDecider i).d := by
  obtain ⟨i, hi⟩ := enumSpaceDecider_d_unbounded D
  refine ⟨i, [true, true], by simp, ?_⟩
  have hlen : ([true, true] : List Bool).length = 2 := rfl
  rw [hlen]
  have hpow : (2 : ℕ) ^ D < 2 ^ (enumSpaceDecider i).d :=
    Nat.pow_lt_pow_right (by norm_num) hi
  omega

/-- 把指数**截到 `D`** 之后得到的 oracle（`SpaceBound3.boundedOracle` 的同款形状，
这里用 `enumSpaceDecider` 保持和 `upspaceOracle` 同一套编号）。 -/
noncomputable def upspaceOracleTrunc (D : ℕ) (w : List Bool) : Bool :=
  match tagDecode w with
  | none => false
  | some (i, z) =>
      if (enumSpaceDecider i).d ≤ D then
        acceptsInSpace (enumSpaceDecider i).M z (z.length ^ D + D)
      else false

/-- 截断 oracle 在 tag 上的展开式。 -/
theorem upspaceOracleTrunc_tag (D i : ℕ) (z : List Bool) :
    upspaceOracleTrunc D (tagEncode i z) =
      (if (enumSpaceDecider i).d ≤ D then
        acceptsInSpace (enumSpaceDecider i).M z (z.length ^ D + D) else false) := by
  simp [upspaceOracleTrunc, tagDecode_tagEncode]

/-- **② 截断 = 换了一个 oracle**（对任何 `D`）。

所以「把指数截到常数 `D`」不是把 `upspaceOracle` 做成多项式空间设备，
而是**换掉了 `collapseA`**；`SpaceBound3` 里那半边的正结果不能搬到这一条上。 -/
theorem upspaceOracleTrunc_ne (D : ℕ) : upspaceOracleTrunc D ≠ upspaceOracle := by
  classical
  intro h
  -- 取一台「全接受」的 space 机器，指数 `D + 1`
  obtain ⟨i, hi⟩ := enumSpaceDecider_surjective
    (⟨1, 1, acceptAllSD.M, D + 1⟩ : SpaceDecider)
  have hd : (enumSpaceDecider i).d = D + 1 := by rw [hi]
  have hnt : ¬ (enumSpaceDecider i).d ≤ D := by rw [hd]; omega
  -- 全接受：`spaceDecider` 的默认机在 `start = accept`，一开始就停
  have hacc : acceptsInSpace (enumSpaceDecider i).M ([] : List Bool)
      (([] : List Bool).length ^ (D + 1) + (D + 1)) = true := by
    rw [hi]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (show configCount 1 1 (D + 1) ≠ 0 by unfold configCount; omega)
    simp [acceptAllSD, acceptsInSpace, TM.acceptsInSpaceBound, hn, TM.runInSpace,
      TM.halted, TM.init, TM.ofData, Cfg.space]
  have hO : upspaceOracle (tagEncode i []) = true :=
    (upspaceOracle_tag_iff i []).2 (by simpa [hd] using hacc)
  have hT : upspaceOracleTrunc D (tagEncode i []) = false := by
    rw [upspaceOracleTrunc_tag]
    simp [hnt]
  have := congrFun h (tagEncode i [])
  rw [hO, hT] at this
  exact Bool.noConfusion this

/-! ## 3. 最小原型（`SliceGap` 的一个真实实例：内层机器一律拒绝）

这一节**不是在解题**：它给的是 `SliceGap` 在 `j = j₀`（一律拒绝的那台 OTM）上的
一个真实 `SpaceDecider`，用来说明定义链是通的、`∅` 那条最省。自指含量为零。 -/

/-- 一律拒绝的**不带 oracle** 机器（`start = reject`，一开始就停）。 -/
def rejectTM : TM (Fin 2) (Fin 1) where
  start := ⟨0, by decide⟩
  accept := ⟨1, by decide⟩
  reject := ⟨0, by decide⟩
  blank := ⟨0, by decide⟩
  inp := fun _ => ⟨0, by decide⟩
  δ := fun _ _ => (⟨0, by decide⟩, ⟨0, by decide⟩, Dir.stay)

theorem rejectTM_reject_ne_accept : ¬ (rejectTM.reject = rejectTM.accept) := by
  simp [rejectTM]

theorem rejectTM_acceptsInSpace_false (x : List Bool) (S : ℕ) :
    acceptsInSpace rejectTM x S = false := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show configCount 2 1 S ≠ 0 by unfold configCount; omega)
  have hst : (rejectTM.init x).state = rejectTM.reject := by cases x <;> rfl
  have hne : (rejectTM.init x).state ≠ rejectTM.accept := by
    rw [hst]; exact rejectTM_reject_ne_accept
  simp only [acceptsInSpace, TM.acceptsInSpaceBound, hn]
  by_cases h : (rejectTM.init x).space ≤ S
  · simp [TM.runInSpace, h, TM.halted, hst, rejectTM_reject_ne_accept]
  · simp [TM.runInSpace, h]

/-- 一律拒绝的 OTM（`Γ = Fin 3`，`start = reject`）。 -/
def rejectOTM : OTM (Fin 2) (Fin 3) where
  start := ⟨0, by decide⟩
  accept := ⟨1, by decide⟩
  reject := ⟨0, by decide⟩
  blank := ⟨0, by decide⟩
  inp := encBit
  ask := ⟨1, by decide⟩
  yes := ⟨1, by decide⟩
  no := ⟨0, by decide⟩
  wr := fun _ _ => none
  δ := fun _ _ => (⟨0, by decide⟩, ⟨0, by decide⟩, Dir.stay)

/-- 内层机器一律拒绝 ⇒ 相对语言为空。 -/
theorem relativeLang_reject_eq_empty (j : ℕ)
    (hj : enumDecider j = ⟨2, 3, rejectOTM, 0⟩) : relativeLang j = ∅ := by
  ext y
  constructor
  · intro hy
    have hmem := (mem_relativeLang_iff j y).1 hy
    rw [hj] at hmem
    simp only [Polynomial.eval_zero] at hmem
    have hst : (rejectOTM.oinit y).cfg.state = rejectOTM.reject := by
      unfold OTM.oinit
      cases y <;> exact Fin.ext rfl
    have hhalt : rejectOTM.halted (rejectOTM.oinit y).cfg := Or.inr hst
    rw [OTM.orun_of_halted rejectOTM upspaceOracle hhalt] at hmem
    rw [hst] at hmem
    exact absurd hmem (by simp [rejectOTM])
  · intro hy
    exact absurd hy (by simp)

/-- **原型**：`j₀`（一律拒绝的那台）上，`SliceGap` 成立，见证机是 `rejectTM`。 -/
theorem sliceGap_of_rejectTM (j : ℕ) (q : ℕ[X])
    (hj : enumDecider j = ⟨2, 3, rejectOTM, 0⟩) : CollapseFinal.SliceGap j q := by
  have hempty : sliceLang j q = ∅ := by
    have hrel := relativeLang_reject_eq_empty j hj
    ext x
    rw [mem_sliceLang_iff_exists_relative]
    constructor
    · rintro ⟨y, -, hy⟩
      rw [hrel] at hy
      exact hy
    · intro hx
      exact absurd hx (by simp)
  refine ⟨⟨2, 1, rejectTM, 1⟩, fun x => ?_⟩
  rw [hempty]
  simp [rejectTM_acceptsInSpace_false]

/-! ## 4. 最小原型（二）：把「解析查询串」这一条单独做出来

`upspaceOracle` 的三步里，第一步是**解析**：`tagDecode`。这一条不含自指，
所以它是唯一可以现在就真的做掉的一条。下面：

* `tagScanOut` / `scanModeN`：纯函数版的扫描状态机（4 个活状态 + accept/reject）；
* `tagScanTM`：`Fin 6` 状态、`Fin 3` 字母表的真机；
* `tagScan_step`：一步的显式效果；`tagScan_scan`：整串的轨迹；
* `tagScan_decides`：`acceptsInSpace tagScanTM x (|x|^3 + 3) = true ↔ IsTag x`。

代价记录（见 `NOTES_ORACLE.md`）：这台机器只是「解析」，不含跑内层机器；
它的证明已经是几百行量级。这条路「有多硬」的度量就在这里。 -/

/-- 扫描状态机的转移（`s` 是当前模式，`v` 是读到的符号值）：
`0` 还在读一元 `true`；`1` 刚吃到 `false`；`2` 已进 `x`；`3` 已坏；
`4` accept；`5` reject。`v = 0` 是空白，`v = 1` 是 `false`，`v = 2` 是 `true`。 -/
def tagScanOut (s v : ℕ) : ℕ :=
  if v = 0 then
    (if s = 0 then 5 else if s = 1 then 5 else if s = 2 then 4 else if s = 3 then 5 else s)
  else
    (if s = 0 then (if v = 2 then 0 else 1)
     else if s = 1 then (if v = 2 then 2 else 3)
     else if s = 2 then 2
     else if s = 3 then 3
     else s)

theorem tagScanOut_lt {s v : ℕ} (hs : s ≤ 3) : tagScanOut s v < 6 := by
  unfold tagScanOut
  split_ifs <;> omega

/-- 读一个比特后的模式。 -/
def nextMode (s : ℕ) (b : Bool) : ℕ := tagScanOut s (if b then 2 else 1)

theorem nextMode_le {s : ℕ} (hs : s ≤ 3) (b : Bool) : nextMode s b ≤ 3 := by
  unfold nextMode tagScanOut
  interval_cases s <;> cases b <;> decide

/-- 从模式 `s` 起、依次读 `w` 之后的模式。 -/
def scanModeN : ℕ → List Bool → ℕ
  | s, [] => s
  | s, b :: t => scanModeN (nextMode s b) t

theorem scanModeN_le {s : ℕ} (hs : s ≤ 3) (w : List Bool) : scanModeN s w ≤ 3 := by
  induction w generalizing s with
  | nil => simpa [scanModeN] using hs
  | cons b t ih => simpa [scanModeN] using ih (nextMode_le hs b)

/-- 「`w` 是一条合法 tag」：`∃ i x, w = 1^i 0 1 x`。 -/
def IsTag (w : List Bool) : Prop := ∃ (i : ℕ) (x : List Bool), w = tagEncode i x

noncomputable instance (w : List Bool) : Decidable (IsTag w) := Classical.propDecidable _

/-- 纯函数判据：扫完之后模式是 `2`。 -/
def isTagB (w : List Bool) : Bool := decide (scanModeN 0 w = 2)

/-! ### 4.1 纯函数版的正确性（不依赖机器） -/

theorem tagEncode_succ (i : ℕ) (x : List Bool) :
    tagEncode (i + 1) x = true :: tagEncode i x := by
  simp [tagEncode, List.replicate_succ]

theorem isTag_cons_false (t : List Bool) :
    (∃ i x, false :: t = tagEncode i x) ↔ ∃ x, t = true :: x := by
  constructor
  · rintro ⟨i, x, h⟩
    cases i with
    | zero => exact ⟨x, by simpa [tagEncode] using h⟩
    | succ j =>
      rw [tagEncode_succ] at h
      exact absurd (List.cons.inj h).1 (by simp)
  · rintro ⟨x, rfl⟩
    exact ⟨0, x, by simp [tagEncode]⟩

theorem isTag_cons_true (t : List Bool) :
    (∃ i x, true :: t = tagEncode i x) ↔ ∃ i x, t = tagEncode i x := by
  constructor
  · rintro ⟨i, x, h⟩
    cases i with
    | zero => simp [tagEncode] at h
    | succ j =>
      rw [tagEncode_succ] at h
      exact ⟨j, x, (List.cons.inj h).2⟩
  · rintro ⟨i, x, rfl⟩
    exact ⟨i + 1, x, tagEncode_succ i x⟩

theorem scanModeN_spec (w : List Bool) :
    (scanModeN 0 w = 2 ↔ IsTag w) ∧
    (scanModeN 1 w = 2 ↔ ∃ x, w = true :: x) ∧
    (scanModeN 2 w = 2) ∧
    (scanModeN 3 w ≠ 2) := by
  induction w with
  | nil =>
    have hnil : ¬ IsTag [] := by
      rintro ⟨i, x, h⟩
      have hl := congrArg List.length h
      simp only [tagEncode, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil] at hl
      omega
    exact ⟨by simp [scanModeN, hnil], by simp [scanModeN], rfl, by decide⟩
  | cons b t ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    cases b with
    | false =>
      -- 读 `false` 后：0 → 1，1 → 3，2 → 2，3 → 3
      refine ⟨?_, ?_, ?_, ?_⟩
      · show scanModeN 1 t = 2 ↔ ∃ i x, false :: t = tagEncode i x
        rw [h1]
        exact (isTag_cons_false t).symm
      · show scanModeN 3 t = 2 ↔ ∃ x, false :: t = true :: x
        exact ⟨fun h => absurd h h3, fun ⟨x, h⟩ => absurd (List.cons.inj h).1 (by simp)⟩
      · show scanModeN 2 t = 2
        exact h2
      · show scanModeN 3 t ≠ 2
        exact h3
    | true =>
      -- 读 `true` 后：0 → 0，1 → 2，2 → 2，3 → 3
      refine ⟨?_, ?_, ?_, ?_⟩
      · show scanModeN 0 t = 2 ↔ ∃ i x, true :: t = tagEncode i x
        rw [h0]
        exact (isTag_cons_true t).symm
      · show scanModeN 2 t = 2 ↔ ∃ x, true :: t = true :: x
        exact ⟨fun _ => ⟨t, rfl⟩, fun _ => h2⟩
      · show scanModeN 2 t = 2
        exact h2
      · show scanModeN 3 t ≠ 2
        exact h3

/-- **纯函数版的规格**：扫完是模式 `2` 当且仅当输入是一条 tag。 -/
theorem isTagB_iff (w : List Bool) : isTagB w = true ↔ IsTag w := by
  rw [isTagB, decide_eq_true_iff]
  exact (scanModeN_spec w).1

/-! ### 4.2 真机：`Fin 6` 状态、`Fin 3` 字母表 -/

/-- 扫描机。状态：`0` 读一元 `true`；`1` 刚见 `false`；`2` 在 `x` 里；`3` 已坏；
`4` accept；`5` reject。字母表：`0` 空白、`1` `false`、`2` `true`（`encBit`）。 -/
def tagScanTM : TM (Fin 6) (Fin 3) where
  start := 0
  accept := 4
  reject := 5
  blank := 0
  inp := encBit
  δ := fun q g =>
    (⟨tagScanOut q.val g.val, by
        have h6 : q.val < 6 := q.isLt
        unfold tagScanOut
        split_ifs <;> omega⟩, g, if g.val = 0 then Dir.stay else Dir.right)

theorem encBit_val (b : Bool) : (encBit b).val = if b then 2 else 1 := by
  cases b <;> rfl

theorem encBit_val_ne_zero (b : Bool) : (encBit b).val ≠ 0 := by
  rw [encBit_val]; cases b <;> decide

/-- 配置相等的小工具：四个分量各证各自的值相等。 -/
theorem cfg_eq {a a' : Fin 6} {l l' : List (Fin 3)} {h h' : Fin 3} {r r' : List (Fin 3)}
    (ha : a.val = a'.val) (hl : l = l') (hh : h.val = h'.val) (hr : r = r') :
    (⟨a, l, h, r⟩ : Cfg (Fin 6) (Fin 3)) = ⟨a', l', h', r'⟩ := by
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : h = h' := Fin.ext hh
  rw [hl, hr]

/-- 一步的显式效果：状态 `q`（活状态，`q.val ≤ 3`）读到 `encBit b`，写回、右移。 -/
theorem tagScan_step (q : Fin 6) (hq : q.val ≤ 3) (sl : List (Fin 3)) (b : Bool)
    (r : List (Fin 3)) :
    tagScanTM.step ⟨q, sl, encBit b, r⟩
      = ⟨⟨nextMode q.val b, by have := nextMode_le hq b; omega⟩,
          encBit b :: sl, r.headD 0, r.tail⟩ := by
  have h4 : q.val ≠ 4 := by omega
  have h5 : q.val ≠ 5 := by omega
  have hnh : ¬ tagScanTM.halted (⟨q, sl, encBit b, r⟩ : Cfg (Fin 6) (Fin 3)) := by
    rintro (h | h)
    · exact h4 (Fin.ext_iff.1 h)
    · exact h5 (Fin.ext_iff.1 h)
  rw [TM.step, if_neg hnh]
  have h1 : ¬ ((1 : ℕ) = 0) := by decide
  have h2 : ¬ ((2 : ℕ) = 0) := by decide
  cases b with
  | false =>
    fin_cases q <;>
      (first
        | omega
        | (cases r <;>
            simp [tagScanTM, nextMode, encBit, tagScanOut, encBit_val, TM.move,
              List.headD, List.tail, h1, if_true]))
  | true =>
    fin_cases q <;>
      (first
        | omega
        | (cases r <;>
            simp [tagScanTM, nextMode, encBit, tagScanOut, encBit_val, TM.move,
              List.headD, List.tail, h2, if_true]))

/-- 整串轨迹：从「状态 `q`、左边栈 `sl`、当前格 `encBit b`、右边 `bs`」出发，
吃光 `b :: bs`，停在右空白上；状态就是 `scanModeN q.val (b :: bs)`。 -/
theorem tagScan_scan (q : Fin 6) (hq : q.val ≤ 3) (sl : List (Fin 3)) (b : Bool)
    (bs : List Bool) :
    tagScanTM.run (bs.length + 1) ⟨q, sl, encBit b, bs.map encBit⟩
      = ⟨⟨scanModeN q.val (b :: bs), by have := scanModeN_le hq (b :: bs); omega⟩,
          (List.map encBit (b :: bs)).reverse ++ sl, 0, []⟩ := by
  induction bs generalizing q sl b with
  | nil =>
    show tagScanTM.run 1 ⟨q, sl, encBit b, []⟩ = _
    rw [show tagScanTM.run 1 ⟨q, sl, encBit b, []⟩
        = tagScanTM.step ⟨q, sl, encBit b, []⟩ from rfl,
      tagScan_step q hq sl b []]
    simp [scanModeN, List.headD, List.tail]
  | cons b' bs' ih =>
    have hlen : (b' :: bs').length + 1 = (bs'.length + 1) + 1 := by simp
    simp only [List.map_cons]
    rw [hlen, show tagScanTM.run ((bs'.length + 1) + 1) ⟨q, sl, encBit b, encBit b' :: bs'.map encBit⟩
        = tagScanTM.run (bs'.length + 1)
            (tagScanTM.step ⟨q, sl, encBit b, encBit b' :: bs'.map encBit⟩) from rfl,
      tagScan_step q hq sl b (encBit b' :: bs'.map encBit)]
    simp only [List.headD_cons, List.tail_cons]
    rw [ih ⟨nextMode q.val b, by have := nextMode_le hq b; omega⟩ (nextMode_le hq b)
      (encBit b :: sl) b']
    simp [scanModeN, List.reverse_cons, List.append_assoc]

/-- 空白步：活状态读到空白，写回、不动。 -/
theorem tagScan_step_blank (q : Fin 6) (hq : q.val ≤ 3) (sl : List (Fin 3)) :
    tagScanTM.step ⟨q, sl, (0 : Fin 3), []⟩
      = ⟨⟨tagScanOut q.val 0, tagScanOut_lt (by omega)⟩, sl, 0, []⟩ := by
  have h4 : q.val ≠ 4 := by omega
  have h5 : q.val ≠ 5 := by omega
  have hnh : ¬ tagScanTM.halted (⟨q, sl, (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)) := by
    rintro (h | h)
    · exact h4 (Fin.ext_iff.1 h)
    · exact h5 (Fin.ext_iff.1 h)
  rw [TM.step, if_neg hnh]
  have h0 : ((0 : Fin 3)).val = 0 := rfl
  fin_cases q <;>
    (first
      | omega
      | (simp [tagScanTM, tagScanOut, TM.move, h0, if_true]))

/-- 空白上的判定：活状态 ≤ 3 时，只有模式 `2` 会进 accept（`4`），其余进 reject（`5`）。 -/
theorem tagScanOut_zero {s : ℕ} (hs : s ≤ 3) :
    tagScanOut s 0 = if s = 2 then 4 else 5 := by
  interval_cases s <;> rfl

/-! ### 4.3 空间账（一般引理：右移一步至多长一格） -/

theorem TM.space_move_le {Q Γ : Type} (M : TM Q Γ) (q : Q) (l : List Γ) (a : Γ)
    (r : List Γ) (d : Dir) :
    (M.move q l a r d).space ≤ l.length + 1 + r.length + 1 := by
  cases d with
  | stay => simp [TM.move, Cfg.space] <;> omega
  | left =>
    cases l with
    | nil => simp [TM.move, Cfg.space] <;> omega
    | cons b l' => simp [TM.move, Cfg.space] <;> omega
  | right =>
    cases r with
    | nil => simp [TM.move, Cfg.space] <;> omega
    | cons b r' => simp [TM.move, Cfg.space] <;> omega

theorem TM.space_step_le {k m : ℕ} (M : TM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m)) :
    (M.step c).space ≤ c.space + 1 := by
  unfold TM.step
  by_cases h : M.halted c
  · simp [h]
  · rw [if_neg h]
    generalize hδ : M.δ c.state c.head = δ0
    obtain ⟨s, a, d⟩ := δ0
    have hle := TM.space_move_le M s c.left a c.right d
    simp [Cfg.space] at hle ⊢
    omega

theorem TM.space_run_le {k m : ℕ} (M : TM (Fin k) (Fin m)) (t : ℕ)
    (c : Cfg (Fin k) (Fin m)) : (M.run t c).space ≤ c.space + t := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    have hs := TM.space_step_le M c
    calc (M.run (t + 1) c).space = (M.run t (M.step c)).space := rfl
      _ ≤ (M.step c).space + t := ih (M.step c)
      _ ≤ c.space + 1 + t := by omega
      _ = c.space + (t + 1) := by omega

theorem TM.space_init_le {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) :
    (M.init x).space ≤ x.length + 1 := by
  cases x with
  | nil => simp [TM.init, Cfg.space]
  | cons b bs => simp [TM.init, Cfg.space]; omega

theorem two_mul_add_le (n : ℕ) : 2 * n + 2 ≤ n ^ 3 + 3 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> decide
  · have h2 : 2 ≤ n * n := by nlinarith
    have h3 : n ^ 3 = n * (n * n) := by ring
    nlinarith

/-- **原型成立**：`tagScanTM` 在空间 `|x|^3 + 3` 内判定 `IsTag`。

这是「解析」（`tagDecode`）这一条的完整交付：机器 + 轨迹 + 空间账 + 判定。
它**不含**自指（不跑内层机器），但说明这条链上的「机器 ⇄ 规格」接口是通的。 -/
theorem tagScan_decides (x : List Bool) :
    acceptsInSpace tagScanTM x (x.length ^ 3 + 3) = true ↔ IsTag x := by
  have hbS : 2 * x.length + 2 ≤ x.length ^ 3 + 3 := two_mul_add_le x.length
  cases x with
  | nil =>
    have hrun : tagScanTM.run 1 (tagScanTM.init []) =
        (⟨(⟨5, by decide⟩ : Fin 6), [], (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)) := by
      show tagScanTM.step (⟨(0 : Fin 6), [], (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)) = _
      rw [tagScan_step_blank (0 : Fin 6) (by decide) []]
      rfl
    have hhalt : tagScanTM.halted
        (⟨(⟨5, by decide⟩ : Fin 6), [], (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)) := Or.inr rfl
    have hspace : ∀ i ≤ 1, (tagScanTM.run i (tagScanTM.init [])).space
        ≤ 2 * ([] : List Bool).length + 2 := by
      intro i hi
      have h := TM.space_run_le tagScanTM i (tagScanTM.init [])
      have h0 := TM.space_init_le tagScanTM ([] : List Bool)
      simp only [List.length_nil] at h0 ⊢
      omega
    have ht : 1 ≤ configCount 6 3 (([] : List Bool).length ^ 3 + 3) := by
      unfold configCount; omega
    rw [TM.acceptsInSpace_of_run tagScanTM ([] : List Bool)
      (b := 2 * ([] : List Bool).length + 2) (S := ([] : List Bool).length ^ 3 + 3) (t := 1)
      (c := (⟨(⟨5, by decide⟩ : Fin 6), [], (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)))
      hbS hspace hrun hhalt ht]
    simp [IsTag, tagEncode, tagScanTM]
  | cons b bs =>
    have hq : (0 : Fin 6).val ≤ 3 := by decide
    have hm3 : scanModeN 0 (b :: bs) ≤ 3 := scanModeN_le (s := 0) (by decide) (b :: bs)
    have hfin : scanModeN 0 (b :: bs) < 6 := by omega
    have hscan := tagScan_scan (0 : Fin 6) hq [] b bs
    have hstep := tagScan_step_blank (⟨scanModeN 0 (b :: bs), hfin⟩ : Fin 6) hm3
      ((List.map encBit (b :: bs)).reverse ++ [])
    -- 扫完（`bs.length + 1` 步）之后的配置
    have h1 : tagScanTM.run (bs.length + 1) (tagScanTM.init (b :: bs)) =
        (⟨⟨scanModeN 0 (b :: bs), hfin⟩, (List.map encBit (b :: bs)).reverse ++ [],
          (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)) := by
      simpa [TM.init, tagScanTM, List.map_cons, List.reverse_cons, List.append_nil] using hscan
    -- 再一步空白
    have h2 : tagScanTM.step
        (⟨⟨scanModeN 0 (b :: bs), hfin⟩, (List.map encBit (b :: bs)).reverse ++ [],
          (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)) =
        (⟨⟨tagScanOut (scanModeN 0 (b :: bs)) 0, tagScanOut_lt hm3⟩,
          (List.map encBit (b :: bs)).reverse ++ [], (0 : Fin 3), []⟩ :
          Cfg (Fin 6) (Fin 3)) := by
      simpa using hstep
    have hrun : tagScanTM.run ((b :: bs).length + 1) (tagScanTM.init (b :: bs)) =
        (⟨⟨tagScanOut (scanModeN 0 (b :: bs)) 0, tagScanOut_lt hm3⟩,
          (List.map encBit (b :: bs)).reverse, (0 : Fin 3), []⟩ :
          Cfg (Fin 6) (Fin 3)) := by
      rw [show (b :: bs).length + 1 = (bs.length + 1) + 1 from by simp]
      rw [TM.run_add (n := 1)]
      rw [h1]
      exact h2.trans (by simp only [List.append_nil])
    have hhalt : tagScanTM.halted
        (⟨⟨tagScanOut (scanModeN 0 (b :: bs)) 0, tagScanOut_lt hm3⟩,
          (List.map encBit (b :: bs)).reverse, (0 : Fin 3), []⟩ :
          Cfg (Fin 6) (Fin 3)) := by
      have hz := tagScanOut_zero hm3
      by_cases h2' : scanModeN 0 (b :: bs) = 2
      · refine Or.inl (Fin.ext ?_)
        show tagScanOut (scanModeN 0 (b :: bs)) 0 = (4 : Fin 6).val
        rw [hz, if_pos h2']; rfl
      · refine Or.inr (Fin.ext ?_)
        show tagScanOut (scanModeN 0 (b :: bs)) 0 = (5 : Fin 6).val
        rw [hz, if_neg h2']; rfl
    have hspace : ∀ i ≤ (b :: bs).length + 1,
        (tagScanTM.run i (tagScanTM.init (b :: bs))).space ≤ 2 * (b :: bs).length + 2 := by
      intro i hi
      have h := TM.space_run_le tagScanTM i (tagScanTM.init (b :: bs))
      have h0 := TM.space_init_le tagScanTM (b :: bs)
      omega
    have ht : (b :: bs).length + 1 ≤ configCount 6 3 ((b :: bs).length ^ 3 + 3) := by
      refine le_configCount_of_le_mul ?_
      have h1 : 1 ≤ (b :: bs).length := by simp
      nlinarith
    rw [TM.acceptsInSpace_of_run tagScanTM (b :: bs)
      (b := 2 * (b :: bs).length + 2) (S := (b :: bs).length ^ 3 + 3)
      (t := (b :: bs).length + 1)
      (c := (⟨⟨tagScanOut (scanModeN 0 (b :: bs)) 0, tagScanOut_lt hm3⟩,
        (List.map encBit (b :: bs)).reverse, (0 : Fin 3), []⟩ : Cfg (Fin 6) (Fin 3)))
      hbS hspace hrun hhalt ht]
    rw [decide_eq_true_eq]
    have hz := tagScanOut_zero hm3
    have hspec := scanModeN_spec (b :: bs)
    have hstate : ((⟨⟨tagScanOut (scanModeN 0 (b :: bs)) 0, tagScanOut_lt hm3⟩,
        (List.map encBit (b :: bs)).reverse, (0 : Fin 3), []⟩ :
          Cfg (Fin 6) (Fin 3)).state = tagScanTM.accept) ↔ scanModeN 0 (b :: bs) = 2 := by
      constructor
      · intro h
        have hv : tagScanOut (scanModeN 0 (b :: bs)) 0 = (4 : Fin 6).val := Fin.ext_iff.1 h
        have h4 : (4 : Fin 6).val = 4 := rfl
        rw [h4] at hv
        rw [hz] at hv
        by_contra hne
        rw [if_neg hne] at hv
        omega
      · intro h
        refine Fin.ext ?_
        show tagScanOut (scanModeN 0 (b :: bs)) 0 = (4 : Fin 6).val
        rw [hz, if_pos h, show (4 : Fin 6).val = 4 from rfl]
    exact hstate.trans hspec.1

/-! ### 4.4 抽样（形状先量再写定理；`4` = accept，`5` = reject） -/
#eval tagScanTM.run 3 ⟨(0 : Fin 6), [], encBit false, [encBit true].map id⟩ |>.state.val
#eval (tagScanTM.run 5 (tagScanTM.init [false, true])).state.val
#eval (tagScanTM.run 6 (tagScanTM.init [true, false, true])).state.val
#eval (tagScanTM.run 4 (tagScanTM.init [false, false])).state.val

end PvsNP
