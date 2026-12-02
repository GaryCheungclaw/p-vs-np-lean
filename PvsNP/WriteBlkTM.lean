import PvsNP.TapeL5g
import PvsNP.StateBlock
import PvsNP.SeqTM

set_option autoImplicit false

/-!
# L6e · 写块机 `writeBlkTM`（把定长块写进已有格，Q 严格有限）

交接卡：`CARD_L6e_写块机.md`。

机器把 `StateBlock.stateBlock k n`（低位在前、长度 `k`）**逐格覆盖**写到带上，
状态集 `Q = Fin (k+2)`，状态里没有 `List`，`n` 只是编译期参数。

## 状态布局（与卡的出入，说明在此）

卡面写「`0` 起点、`i+1` 已写 `i` 位、`k+1` accept」。但 `Fin (k+2)` 只有
`0 … k+1` 这 `k+2` 个状态，而「已写 `i` 位」有 `i = 0 … k` 共 `k+1` 种，
再加一个独立的 reject，**恰好需要** `k+2` 个。所以唯一自洽的铺法是：

* `0`：起点 = 已写 `0` 位；
* `s`（`1 ≤ s ≤ k-1`）：已写 `s` 位；
* `k`：**accept** = 已写 `k` 位（最后一位落地即进）；
* `k+1`：**reject**（中途撞空白，未写满）。

（accept 必须与「已写 `k` 位」合并，否则 `k+2` 个状态放不下 reject。）

## 语义

每步：读当前格

* 非空白 `some _` ⇒ 把它改写成 `stateBlock k n` 的第 `s` 位（低位在前），右移一格，`s ↦ s+1`；
* 空白 `none` ⇒ 进 reject、读头不动 ⇒ **部分写**语义：已写的格留在左带，不回滚、不擦除。

**带子总长不变**：只覆盖已有格；成功路径上 `cells` 前后相等（`writeBlk_tape_len`）。
写区不足（右带不足 `k` 格）必在某个空白处 reject（`writeBlk_blank` / `writeBlk_reject`），
不会用空白把带子撑长。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`。
-/

namespace PvsNP

open PvsNP.TapeL5g
open PvsNP.StateBlock (stateBlock stateBlock_length)
open TM

/-! ## 1. 状态、块、机器 -/

/-- 把自然数索引收进 `Fin (k+2)`：`i > k+1` 的部分被 `min` 截断。 -/
def wbSt (k i : ℕ) : Fin (k + 2) :=
  ⟨min i (k + 1), Nat.lt_succ_of_le (Nat.min_le_right i (k + 1))⟩

/-- 界内时 `wbSt k i` 的值就是 `i`。 -/
theorem wbSt_val {k i : ℕ} (h : i ≤ k + 1) : (wbSt k i).val = i := by
  simp only [wbSt, Fin.val_mk]
  exact Nat.min_eq_left h

/-- `wbSt` 在界内是单射。 -/
theorem wbSt_inj {k i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1)
    (h : wbSt k i = wbSt k j) : i = j := by
  have hv := congrArg Fin.val h
  rwa [wbSt_val hi, wbSt_val hj] at hv

/-- 带子上要写的块：`stateBlock` 逐位套 `some` 变成带符号。 -/
def wbBlk (k n : ℕ) : List (Option LSym) := (stateBlock k n).map some

theorem wbBlk_length (k n : ℕ) : (wbBlk k n).length = k := by
  simp [wbBlk, stateBlock_length]

/-- 块在界内的「读一格再前进」分解。 -/
theorem wbBlk_drop (k n s : ℕ) (hs : s < k) :
    (wbBlk k n).drop s = (wbBlk k n).getD s none :: (wbBlk k n).drop (s + 1) := by
  have hlen : s < (stateBlock k n).length := by rw [stateBlock_length]; omega
  have hg : (wbBlk k n).getD s none = some ((stateBlock k n)[s]'hlen) := by
    simp [wbBlk, List.getD, List.getElem?_eq_getElem hlen]
  calc (wbBlk k n).drop s
      = ((stateBlock k n).drop s).map some := by simp [wbBlk]
    _ = some ((stateBlock k n)[s]'hlen)
          :: ((stateBlock k n).drop (s + 1)).map some := by
        rw [List.drop_eq_getElem_cons hlen]; rfl
    _ = (wbBlk k n).getD s none :: (wbBlk k n).drop (s + 1) := by
        rw [hg, List.map_drop]
        simp [wbBlk]

/-- **写块机**。状态 `0 … k` 分别表示「已写 0 … k 位」，`k+1` 是 reject。 -/
def writeBlkTM (k n : ℕ) : TM (Fin (k + 2)) (Option LSym) where
  start := wbSt k 0
  accept := wbSt k k
  reject := wbSt k (k + 1)
  blank := none
  inp := fun b => some (LSym.data (if b then 1 else 0))
  δ := fun q a =>
    if q.val < k then
      if a = none then (wbSt k (k + 1), none, Dir.stay)
      else (wbSt k (q.val + 1), (wbBlk k n).getD q.val none, Dir.right)
    else (q, a, Dir.stay)

/-! ## 2. 三态取值 -/

@[simp] theorem start_val (k n : ℕ) : (writeBlkTM k n).start.val = 0 := by
  simp [writeBlkTM, wbSt]

@[simp] theorem accept_val (k n : ℕ) : (writeBlkTM k n).accept.val = k := by
  simp [writeBlkTM, wbSt]

@[simp] theorem reject_val (k n : ℕ) : (writeBlkTM k n).reject.val = k + 1 := by
  simp [writeBlkTM, wbSt]

/-! ## 3. 小工具 -/

theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

theorem run_succ {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (n : ℕ) (c : Cfg Q Γ) :
    M.run (n + 1) c = M.run n (M.step c) := rfl

/-- `drop` 掉头部一格（`k ≥ 1`）。 -/
theorem drop_cons_of_pos {α : Type} (a : α) (R : List α) {k : ℕ} (hk : 0 < k) :
    (a :: R).drop k = R.drop (k - 1) := by
  rw [show k = (k - 1) + 1 from by omega, List.drop_succ_cons, Nat.add_sub_cancel]

/-! ## 4. `δ` 的三个分支 -/

/-- 工作态、读非空白：写第 `s` 位、右移、进 `s+1`。 -/
theorem δ_work (k n s : ℕ) (hs : s < k) (a : Option LSym) (ha : a ≠ none) :
    (writeBlkTM k n).δ (wbSt k s) a =
      (wbSt k (s + 1), (wbBlk k n).getD s none, Dir.right) := by
  have hv : (wbSt k s).val = s := wbSt_val (by omega)
  simp only [writeBlkTM]
  rw [hv]
  simp only [hs, ite_true, ha, ite_false]

/-- 工作态、读空白：进 reject、不动。 -/
theorem δ_blank (k n s : ℕ) (hs : s < k) :
    (writeBlkTM k n).δ (wbSt k s) none = (wbSt k (k + 1), none, Dir.stay) := by
  have hv : (wbSt k s).val = s := wbSt_val (by omega)
  simp only [writeBlkTM]
  rw [hv]
  simp [hs]

/-- 停机态（`val ≥ k`）：`stay` 自环。 -/
theorem δ_halt (k n : ℕ) (q : Fin (k + 2)) (a : Option LSym) (hq : k ≤ q.val) :
    (writeBlkTM k n).δ q a = (q, a, Dir.stay) := by
  have h : ¬ q.val < k := by omega
  simp only [writeBlkTM]
  rw [ite_eq_right h]

/-! ## 5. 工作态不是停机态 -/

theorem not_halted (k n s : ℕ) (hs : s < k) (L : List (Option LSym)) (a : Option LSym)
    (R : List (Option LSym)) :
    ¬ (writeBlkTM k n).halted ⟨wbSt k s, L, a, R⟩ := by
  intro hh
  have hv : (wbSt k s).val = s := wbSt_val (by omega)
  rcases hh with h | h
  · have h2 : (wbSt k s).val = (writeBlkTM k n).accept.val := congrArg Fin.val h
    rw [hv, accept_val] at h2
    omega
  · have h2 : (wbSt k s).val = (writeBlkTM k n).reject.val := congrArg Fin.val h
    rw [hv, reject_val] at h2
    omega

/-! ## 6. 单步化简 -/

/-- 工作步：写 `stateBlock` 第 `s` 位、右移、`s ↦ s+1`。 -/
theorem step_work (k n s : ℕ) (hs : s < k) (L : List (Option LSym)) (a : Option LSym)
    (R : List (Option LSym)) (ha : a ≠ none) :
    (writeBlkTM k n).step ⟨wbSt k s, L, a, R⟩
      = ⟨wbSt k (s + 1), (wbBlk k n).getD s none :: L, R.headD none, R.tail⟩ := by
  unfold TM.step
  rw [ite_eq_right (not_halted k n s hs L a R)]
  rw [δ_work k n s hs a ha]
  cases R with
  | nil => rfl
  | cons b R' => rfl

/-- 撞空白步：进 reject、带子原样。 -/
theorem step_blank (k n s : ℕ) (hs : s < k) (L R : List (Option LSym)) :
    (writeBlkTM k n).step ⟨wbSt k s, L, none, R⟩ = ⟨wbSt k (k + 1), L, none, R⟩ := by
  unfold TM.step
  rw [ite_eq_right (not_halted k n s hs L none R)]
  rw [δ_blank k n s hs]
  rfl

/-! ## 7. 主运行引理：从状态 `s` 走 `j` 步 -/

/-- 从状态 `wbSt k s`（`s + j ≤ k`）出发，前 `j` 格（含读头格）非空白、右带够长，
走 `j` 步：写下 `wbBlk` 的第 `s … s+j-1` 位，状态进 `wbSt k (s+j)`，
读头/右带取自 `(a :: R).drop j`。 -/
theorem run_cells (k n : ℕ) :
    ∀ (j s : ℕ) (_hjk : s + j ≤ k) (L : List (Option LSym)) (a : Option LSym)
      (R : List (Option LSym)),
      (∀ c ∈ (a :: R).take j, c ≠ none) → j ≤ R.length →
      (writeBlkTM k n).run j ⟨wbSt k s, L, a, R⟩
        = ⟨wbSt k (s + j),
           (((wbBlk k n).drop s).take j).reverse ++ L,
           ((a :: R).drop j).headD none,
           (a :: R).drop (j + 1)⟩ := by
  intro j
  induction j with
  | zero =>
      intro s _ L a R _ _
      simp [run]
  | succ j ih =>
      intro s hjk L a R hnb hR
      have hs : s < k := by omega
      have ha : a ≠ none := hnb a (by simp [List.take_succ_cons])
      have hRtail : j ≤ R.tail.length := by
        simp only [List.length_tail]; omega
      have hcons : R.headD none :: R.tail = R := by
        cases R with
        | nil => simp at hR
        | cons b R' => rfl
      have hnb' : ∀ c ∈ (R.headD none :: R.tail).take j, c ≠ none := by
        rw [hcons]
        intro c hc
        exact hnb c (by rw [List.take_succ_cons]; exact List.mem_cons_of_mem a hc)
      rw [run_succ]
      rw [step_work k n s hs L a R ha]
      rw [ih (s + 1) (by omega) ((wbBlk k n).getD s none :: L)
        (R.headD none) (R.tail) hnb' hRtail]
      rw [hcons, wbBlk_drop k n s hs]
      rw [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [show s + 1 + j = s + (j + 1) from by omega]
      rfl

/-! ## 8. 定理 1：正常写块 -/

/-- **正常写块**：右带 `R` 至少 `k` 格、这 `k` 格（含读头格）全非空白 ⇒
恰 `k` 步后这 `k` 格 = `stateBlock k n`（低位在前），进 accept（状态 `k`），
读头停在第 `k+1` 格（`(a :: R).drop k` 的头部，0 起第 `k` 个）。 -/
theorem writeBlk_run (k n : ℕ) (L : List (Option LSym)) (a : Option LSym)
    (R : List (Option LSym)) (hnb : ∀ c ∈ (a :: R).take k, c ≠ none)
    (hR : k ≤ R.length) :
    (writeBlkTM k n).run k ⟨wbSt k 0, L, a, R⟩
      = ⟨wbSt k k, (wbBlk k n).reverse ++ L,
         ((a :: R).drop k).headD none, (a :: R).drop (k + 1)⟩ := by
  have h := run_cells k n k 0 (by omega) L a R hnb hR
  rw [List.drop_zero] at h
  have htake : (wbBlk k n).take k = wbBlk k n :=
    List.take_of_length_le (by rw [wbBlk_length])
  rw [htake, Nat.zero_add] at h
  exact h

/-- 读头落点（0 起第 `k` 格）：`k ≥ 1` 时就是 `R` 的第 `k-1` 格。 -/
theorem writeBlk_run_head (k : ℕ) (hk : 0 < k) {a : Option LSym} (R : List (Option LSym)) :
    ((a :: R).drop k).headD none = (R.drop (k - 1)).headD none := by
  rw [drop_cons_of_pos a R hk]

/-! ## 9. 定理 2：带子总长不变 -/

/-- 配置的格数（左带 + 读头格 + 右带）。 -/
def wbCells {Q Γ : Type} (c : Cfg Q Γ) : ℕ := c.left.length + 1 + c.right.length

/-- **带长不变**：成功写块只覆盖已有格，`cells` 前后相等。 -/
theorem writeBlk_tape_len (k n : ℕ) (L : List (Option LSym)) (a : Option LSym)
    (R : List (Option LSym)) (hnb : ∀ c ∈ (a :: R).take k, c ≠ none)
    (hR : k ≤ R.length) :
    wbCells ((writeBlkTM k n).run k ⟨wbSt k 0, L, a, R⟩)
      = wbCells (⟨wbSt k 0, L, a, R⟩ : Cfg (Fin (k + 2)) (Option LSym)) := by
  rw [writeBlk_run k n L a R hnb hR]
  unfold wbCells
  simp only [List.length_reverse, List.length_append, List.length_drop, List.length_cons,
    wbBlk_length]
  omega

/-! ## 10. 定理 3：撞空白 / 写区不足 ⇒ reject（部分写） -/

/-- **显式撞空白**：右带是 `pre ++ none :: post`，前 `|pre| + 1` 格全非空白且 `|pre| + 1 < k`
⇒ 走 `|pre| + 2` 步进 reject，已写前缀 `(wbBlk k n).take (|pre|+1)` 留在左带，
读头停在撞空白的 `none` 上，`post` 原样 —— 不回滚、不擦除。 -/
theorem writeBlk_blank (k n : ℕ) (L : List (Option LSym)) (a : Option LSym)
    (pre post : List (Option LSym)) (hlt : pre.length + 1 < k)
    (ha : a ≠ none) (hpre : ∀ c ∈ pre, c ≠ none) :
    (writeBlkTM k n).run (pre.length + 2)
        ⟨wbSt k 0, L, a, pre ++ none :: post⟩
      = ⟨wbSt k (k + 1), ((wbBlk k n).take (pre.length + 1)).reverse ++ L, none, post⟩ := by
  have hnb : ∀ c ∈ (a :: (pre ++ none :: post)).take (pre.length + 1), c ≠ none := by
    have ht : (a :: (pre ++ none :: post)).take (pre.length + 1) = a :: pre := by
      rw [List.take_succ_cons, List.take_left]
    rw [ht]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact hpre c hc
  have hlen : pre.length + 1 ≤ (pre ++ none :: post).length := by
    simp only [List.length_append, List.length_cons]; omega
  have hrun1 := run_cells k n (pre.length + 1) 0 (by omega) L a
    (pre ++ none :: post) hnb hlen
  have hd1 : (a :: (pre ++ none :: post)).drop (pre.length + 1) = none :: post := by
    rw [show a :: (pre ++ none :: post) = (a :: pre) ++ (none :: post) from rfl, List.drop_append]
    rw [show (a :: pre).length = pre.length + 1 from rfl, Nat.sub_self, List.drop_zero]
    rw [List.drop_eq_nil_iff.mpr (by simp)]
    rfl
  have hd2 : (a :: (pre ++ none :: post)).drop (pre.length + 2) = post := by
    rw [show pre.length + 2 = (pre.length + 1) + 1 from by omega,
      ← List.drop_drop (i := 1) (j := pre.length + 1), hd1]
    simp
  rw [show pre.length + 2 = (pre.length + 1) + 1 from rfl,
    TM.run_add (m := pre.length + 1) (n := 1)]
  rw [hrun1, hd1, hd2, run_one]
  simp only [List.headD_cons]
  rw [show 0 + (pre.length + 1) = pre.length + 1 from by omega]
  exact step_blank k n (pre.length + 1) (by omega) _ post

/-- 从状态 `wbSt k s` 写到右带撞尽（`s + |R| + 1 < k`）：`|R| + 2` 步后进 reject。
已写 `|R| + 1` 位前缀留在左带，读头在空白上，右带清空（部分写，不回滚）。 -/
theorem run_to_reject (k n : ℕ) :
    ∀ (R : List (Option LSym)) (s : ℕ), s + R.length + 1 < k →
      ∀ (L : List (Option LSym)) (a : Option LSym), (∀ c ∈ a :: R, c ≠ none) →
      (writeBlkTM k n).run (R.length + 2) ⟨wbSt k s, L, a, R⟩
        = ⟨wbSt k (k + 1),
           (((wbBlk k n).drop s).take (R.length + 1)).reverse ++ L, none, []⟩ := by
  intro R
  induction R with
  | nil =>
      intro s hs L a ha
      have hs' : s < k := by omega
      have ha' : a ≠ none := ha a (by simp)
      rw [show ([] : List (Option LSym)).length + 2 = 1 + 1 from rfl,
        TM.run_add (m := 1) (n := 1), run_one, run_one,
        step_work k n s hs' L a [] ha']
      rw [List.headD_nil, List.tail_nil]
      rw [step_blank k n (s + 1) (by omega)]
      rw [show ([] : List (Option LSym)).length = 0 from rfl, Nat.zero_add,
        wbBlk_drop k n s hs', List.take_succ_cons, List.take_zero, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append]
  | cons b R' ih =>
      intro s hs L a ha
      have hs' : s < k := by omega
      have ha' : a ≠ none := ha a (by simp)
      have hb : b ≠ none := ha b (by simp)
      have hprem : ∀ c ∈ b :: R', c ≠ none := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hb
        · exact ha c (by simp [hc])
      have hih := ih (s + 1) (by simp at hs ⊢; omega)
        ((wbBlk k n).getD s none :: L) b hprem
      rw [show (b :: R').length + 2 = (R'.length + 2) + 1 from by
        simp only [List.length_cons], run_succ]
      rw [step_work k n s hs' L a (b :: R') ha']
      show (writeBlkTM k n).run (R'.length + 2)
          ⟨wbSt k (s + 1), (wbBlk k n).getD s none :: L, b, R'⟩
        = ⟨wbSt k (k + 1),
           (((wbBlk k n).drop s).take ((b :: R').length + 1)).reverse ++ L, none, []⟩
      rw [hih]
      rw [show (b :: R').length + 1 = R'.length + 2 from by
        simp only [List.length_cons],
        wbBlk_drop k n s hs', List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]

/-- **写区不足 ⇒ reject**：读头格非空白、右带 `R` 全非空白但 `|R| + 1 < k`
⇒ 走 `|R| + 2` 步进 reject，已写 `|R| + 1` 位前缀留在左带（部分写）。 -/
theorem writeBlk_reject (k n : ℕ) (L : List (Option LSym)) (a : Option LSym)
    (R : List (Option LSym)) (hshort : R.length + 1 < k)
    (ha : a ≠ none) (hR : ∀ c ∈ R, c ≠ none) :
    (writeBlkTM k n).run (R.length + 2) ⟨wbSt k 0, L, a, R⟩
      = ⟨wbSt k (k + 1), ((wbBlk k n).take (R.length + 1)).reverse ++ L, none, []⟩ := by
  have hall : ∀ c ∈ a :: R, c ≠ none := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact hR c hc
  have h := run_to_reject k n R 0 (by omega) L a hall
  simpa [List.drop_zero] using h

/-! ## 11. 定理 4：良形 -/

theorem writeBlk_wf (k n : ℕ) : SeqTM.WF (writeBlkTM k n) := by
  intro q a hq
  rcases hq with rfl | rfl
  · exact δ_halt k n _ a (by simp [writeBlkTM, wbSt])
  · exact δ_halt k n _ a (by simp [writeBlkTM, wbSt])

/-! ## 12. 小测（`decide`） -/

/-- 正常写块：`k = 3, n = 5` ⇒ `stateBlock 3 5 = [st 1, st 0, st 1]`，3 步写满进 accept。 -/
example :
    (writeBlkTM 3 5).run 3
        ⟨wbSt 3 0, [], some (LSym.data 7),
         [some (LSym.data 8), some (LSym.data 9), some (LSym.data 10), some (LSym.data 11)]⟩
      = ⟨wbSt 3 3, [some (LSym.st 1), some (LSym.st 0), some (LSym.st 1)],
         some (LSym.data 10), [some (LSym.data 11)]⟩ := by
  decide

/-- 块长 = 3，但右带只剩 1 格：第 2 步撞空白 ⇒ reject，已写前缀 `[st 0, st 1]` 保留。 -/
example :
    (writeBlkTM 3 5).run 3
        ⟨wbSt 3 0, [], some (LSym.data 7), [some (LSym.data 8)]⟩
      = ⟨wbSt 3 4, [some (LSym.st 0), some (LSym.st 1)], none, []⟩ := by
  decide

end PvsNP
