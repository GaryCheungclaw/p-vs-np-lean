import PvsNP.UniversalNavBridge
import PvsNP.UniversalShiftAsym
import PvsNP.UniversalSymRecode

/-!
# L140 · 右支「内容重建段」：`z0 :: bs.reverse ↦ ent6b w e`

## §0 判词（先给结论）

* **方案 B（换移位机 `asymShift`）——否证，机检**：
  `asymShift` 的落点头格恒是「输入块首格」或垫格 `z0`；取块长 1 的输入（`bs = []`），
  落点头格 `= z0`，而重编码入口头格必须是 `phi true`（`ent6b_head`）。`z0 ≠ phi true`
  （L137 `z0_ne_phi_true`）⇒ **换移位机省不掉重建段**（`asymShift_landing_ne_ent6b_head`）。
  更根本：`asymShift` 的语义是「左移一格：丢掉块首格、右端垫 `z0`」，其产出块**永远以 `z0` 结尾**，
  而 `ent6b` 的末格是 `f6 (some _)` 的像 ⇒ 内容对不上（`asymShift_back` 段的落点形状印证）。
* **方案 A（造重建机 `rebuildTM`）——成了，机检**：
  `rebuildTM : TM (ℕ × List Sym6) Sym6`（状态 = `(相位, 剩余待写目标)`）：
  相位 0 右扫覆写 `|block|` 格（目标写完后继续写 `z0` 清空余量），相位 1 左走回 `mkA`、右移一格落定。
  `rebuild_run`：从「块首格当头的移位落点」出发，`2|block|+3` 步后**精确**等于 `symRecode_ent6b` 的入口
  （`l := mkA :: rest`、`a := mkB`、`right := (ent6b w e).tailD [] ++ mkB :: p0`）。
  `rebuild_recode_run`：再串 `symRecode` 跑 `12w+4` 步，直接落到重编码的接受态。
* **步数账**：`(d+1)` 导航项**必须改**：重建 = `2L+3`（`L ≤ d+1`）⇒ `2d+5`。
  但把 `(d+1)` 换成 `(2d+3)` 后总账仍是 `O(d)`：`K6b_rebuild_le : K6b - (d+1) + (2d+3) ≤ 10d+26`。
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace PvsNP
namespace UnivRebuild6

open PvsNP.TM
open PvsNP.UnivFinS10
open PvsNP.UnivShiftAsym
open PvsNP.UnivSymRecode
open PvsNP.UnivStep6BC

/-! ## §1 `ent6b` 的入口形（首格 = `phi true`） -/

/-- `ent6b w e` 非空且以 `phi true` 开头。 -/
theorem ent6b_cons (w : ℕ) (e : UnivFinS1.Ent) :
    ∃ t : List Sym6, ent6b w e = phi true :: t := by
  rw [ent6b_split, enc6_padU_cons (w := w) (n := e.dst)]
  exact ⟨_, rfl⟩

/-- 重编码入口的头格（`headD` 用 `z0` 或 `blankS` 都一样，非空时就是 `phi true`）。 -/
theorem ent6b_headD (w : ℕ) (e : UnivFinS1.Ent) (d : Sym6) :
    (ent6b w e).headD d = phi true := by
  obtain ⟨t, ht⟩ := ent6b_cons w e
  rw [ht]
  rfl

/-! ## §2 方案 B 的否证：`asymShift` 落点头格不可能等于 `ent6b` 首格

`asymShift_run`（L97）的落点：输入 `⟨0, mkA :: p0, b, bs ++ (mkB :: rest)⟩`，
`2|bs|+4` 步后头 = `(bs ++ [z0]).headD z0`。取 `bs = []`（块长 1 的合法输入）⇒ 头 = `z0`。
而入口头格 = `phi true`。`z0 ≠ phi true`（L137）⇒ 对这类输入，换机子永远到不了入口。 -/

/-- `asymShift` 在 `bs = []` 上的落点头格 = `z0`。 -/
theorem asymShift_landing_head_z0 (b : Sym6) (rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA) :
    (asymShift.run 4 (⟨⟨0, by omega⟩, mkA :: p0, b, mkB :: rest⟩ : Cfg (Fin 10) Sym6)).head
      = z0 := by
  have h := asymShift_run b [] rest p0 hbB hbA (by simp) (by simp)
  simpa using congrArg Cfg.head h

/-- **★ 方案 B 否证**：块长 1 的输入上，`asymShift` 落点头格 `z0` ≠ `ent6b` 首格 `phi true`。
所以「换移位机」不能把落点变成重编码入口——重建段躲不掉。 -/
theorem asymShift_landing_ne_ent6b_head (w : ℕ) (e : UnivFinS1.Ent) (b : Sym6) (rest p0 : List Sym6)
    (hbB : b ≠ mkB) (hbA : b ≠ mkA) :
    (asymShift.run 4 (⟨⟨0, by omega⟩, mkA :: p0, b, mkB :: rest⟩ : Cfg (Fin 10) Sym6)).head
      ≠ (ent6b w e).headD z0 := by
  rw [asymShift_landing_head_z0 b rest p0 hbB hbA, ent6b_headD w e z0]
  exact PvsNP.UnivNavBridge.z0_ne_phi_true

/-! ## §3 方案 A：重建机

状态 `(相位, 剩余待写目标)`，`Q = ℕ × List Sym6`：

* 相位 0：读 `mkB` ⇒ 转相位 1（原地）；否则把 `剩余.first` 写到当前格、右移
  （剩余空时写 `z0`，即把旧块的余量清空）；
* 相位 1：读 `mkA` ⇒ 转接受、右移一格落定；否则左移；
* 其它：规范化为接受态 `(2, [])`。
-/

/-- 目标字补齐到 `n` 格（余量用 `z0`）。 -/
def padTo (l : List Sym6) (n : ℕ) : List Sym6 := l ++ List.replicate (n - l.length) z0

theorem padTo_self (l : List Sym6) : padTo l l.length = l := by
  unfold padTo
  simp

theorem padTo_cons (x : Sym6) (tl : List Sym6) (n : ℕ) :
    padTo (x :: tl) (n + 1) = x :: padTo tl n := by
  unfold padTo
  rw [List.length_cons, List.cons_append]
  have h : n + 1 - (tl.length + 1) = n - tl.length := by omega
  rw [h]

theorem padTo_nil (n : ℕ) : padTo ([] : List Sym6) (n + 1) = z0 :: padTo [] n := by
  unfold padTo
  simp [List.replicate_succ]

/-- **重建机**。`blank = z0`（与 `Sym6` 带上其它段一致）。 -/
def rebuildTM : TM (ℕ × List Sym6) Sym6 where
  start := (0, [])
  accept := (2, [])
  reject := (2, [])
  blank := z0
  inp := fun b => phi b
  δ := fun q s =>
    if q.1 = 0 then
      (if s = mkB then ((1, q.2), s, Dir.stay)
       else if q.2 = [] then ((0, []), z0, Dir.right)
       else ((0, q.2.tail), q.2.headD z0, Dir.right))
    else if q.1 = 1 then
      (if s = mkA then ((2, []), s, Dir.right) else ((1, q.2), s, Dir.left))
    else ((2, []), s, Dir.stay)

/-! ### §3.1 单步引理 -/

/-- `run 1 = step`（本地自用）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- 相位 0、剩余 `x :: tl`、当前格 `≠ mkB` ⇒ 写 `x`、右移。 -/
theorem step_write (x : Sym6) (tl l r : List Sym6) (a : Sym6) (ha : a ≠ mkB) :
    rebuildTM.step ⟨(0, x :: tl), l, a, r⟩
      = ⟨(0, tl), x :: l, r.headD z0, r.tailD []⟩ := by
  have hnh : ¬ rebuildTM.halted ⟨(0, x :: tl), l, a, r⟩ := by
    simp [TM.halted, rebuildTM]
  simp only [TM.step, if_neg hnh]
  simp only [rebuildTM, if_pos (rfl : (0 : ℕ) = 0), if_neg ha, List.headD_cons,
    List.tail_cons, if_neg (List.cons_ne_nil x tl)]
  cases r with
  | nil => simp [TM.move]
  | cons b r' => simp [TM.move]

/-- 相位 0、剩余 `[]`、当前格 `≠ mkB` ⇒ 写 `z0`、右移。 -/
theorem step_blank (l r : List Sym6) (a : Sym6) (ha : a ≠ mkB) :
    rebuildTM.step ⟨(0, []), l, a, r⟩
      = ⟨(0, []), z0 :: l, r.headD z0, r.tailD []⟩ := by
  have hnh : ¬ rebuildTM.halted ⟨(0, []), l, a, r⟩ := by
    simp [TM.halted, rebuildTM]
  simp only [TM.step, if_neg hnh]
  simp only [rebuildTM, if_pos (rfl : (0 : ℕ) = 0), if_neg ha, if_pos rfl]
  cases r with
  | nil => simp [TM.move]
  | cons b r' => simp [TM.move]

/-- 相位 0、读 `mkB` ⇒ 转相位 1，原地不动。 -/
theorem step_at_mkB (rem l r : List Sym6) :
    rebuildTM.step ⟨(0, rem), l, mkB, r⟩ = ⟨(1, rem), l, mkB, r⟩ := by
  have hnh : ¬ rebuildTM.halted ⟨(0, rem), l, mkB, r⟩ := by
    simp [TM.halted, rebuildTM]
  simp only [TM.step, if_neg hnh]
  simp [rebuildTM, TM.move]

/-- 相位 1、当前格 `≠ mkA` ⇒ 左移。 -/
theorem step_back (rem l r : List Sym6) (a : Sym6) (ha : a ≠ mkA) :
    rebuildTM.step ⟨(1, rem), l, a, r⟩
      = ⟨(1, rem), l.tailD [], l.headD z0, a :: r⟩ := by
  have hnh : ¬ rebuildTM.halted ⟨(1, rem), l, a, r⟩ := by
    simp [TM.halted, rebuildTM]
  simp only [TM.step, if_neg hnh]
  simp only [rebuildTM, if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos (rfl : (1 : ℕ) = 1),
    if_neg ha]
  cases l with
  | nil => simp [TM.move]
  | cons b l' => simp [TM.move, List.headD_cons, List.tailD_cons]

/-- 相位 1、读 `mkA` ⇒ 右移一格落定，进入接受态。 -/
theorem step_at_mkA (rem l r : List Sym6) :
    rebuildTM.step ⟨(1, rem), l, mkA, r⟩
      = ⟨(2, []), mkA :: l, r.headD z0, r.tailD []⟩ := by
  have hnh : ¬ rebuildTM.halted ⟨(1, rem), l, mkA, r⟩ := by
    simp [TM.halted, rebuildTM]
  simp only [TM.step, if_neg hnh]
  simp only [rebuildTM, if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos (rfl : (1 : ℕ) = 1)]
  cases r with
  | nil => simp [TM.move]
  | cons b r' => simp [TM.move]

/-! ### §3.2 前段：右扫覆写 `|block|` 格 -/

/-- **前段**（`|cells|+2` 步）：从「头在块首格」写满整块、余量写 `z0`，转头停在 `mkB`。 -/
theorem rebuild_fwd (cells : List Sym6) :
    ∀ (rem : List Sym6) (hd : Sym6) (l p0 : List Sym6),
      rem.length ≤ cells.length + 1 →
      (∀ x ∈ cells, x ≠ mkA) → hd ≠ mkA → hd ≠ mkB → (∀ x ∈ cells, x ≠ mkB) →
      (rebuildTM).run (cells.length + 2) ⟨(0, rem), l, hd, cells ++ (mkB :: p0)⟩
        = ⟨(1, []), (padTo rem (cells.length + 1)).reverse ++ l, mkB, p0⟩ := by
  induction cells with
  | nil =>
    intro rem hd l p0 hge hA hdA hdB hB
    have hge' : rem.length ≤ 1 := by simpa using hge
    have hrem : rem = [] ∨ ∃ x, rem = [x] := by
      match rem with
      | [] => exact Or.inl rfl
      | [x] => exact Or.inr ⟨x, rfl⟩
      | _ :: _ :: _ => simp at hge'
    rcases hrem with rfl | ⟨x, rfl⟩
    · have hr : (rebuildTM).run 2 ⟨(0, []), l, hd, mkB :: p0⟩
          = ⟨(1, []), (padTo ([] : List Sym6) 1).reverse ++ l, mkB, p0⟩ := by
        show (rebuildTM).step ((rebuildTM).step ⟨(0, []), l, hd, mkB :: p0⟩) = _
        rw [step_blank l (mkB :: p0) hd hdB]
        simp only [List.headD_cons, List.tailD_cons]
        rw [step_at_mkB]
        simp [padTo]
      simpa using hr
    · have hr : (rebuildTM).run 2 ⟨(0, [x]), l, hd, mkB :: p0⟩
          = ⟨(1, []), (padTo [x] 1).reverse ++ l, mkB, p0⟩ := by
        show (rebuildTM).step ((rebuildTM).step ⟨(0, [x]), l, hd, mkB :: p0⟩) = _
        rw [step_write x [] l (mkB :: p0) hd hdB]
        simp only [List.headD_cons, List.tailD_cons]
        rw [step_at_mkB]
        simp [padTo]
      simpa using hr
  | cons c cs ih =>
    intro rem hd l p0 hge hA hdA hdB hB
    have hA' : ∀ x ∈ cs, x ≠ mkA := fun x hx => hA x (by simp [hx])
    have hB' : ∀ x ∈ cs, x ≠ mkB := fun x hx => hB x (by simp [hx])
    have hcA : c ≠ mkA := hA c (by simp)
    have hcB : c ≠ mkB := hB c (by simp)
    have hlen : (c :: cs).length + 2 = 1 + (cs.length + 2) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add]
    match rem with
    | [] =>
      have hstep : (rebuildTM).step ⟨(0, []), l, hd, c :: (cs ++ (mkB :: p0))⟩
          = ⟨(0, []), z0 :: l, c, cs ++ (mkB :: p0)⟩ := by
        rw [step_blank l (c :: (cs ++ (mkB :: p0))) hd hdB]
        simp only [List.headD_cons, List.tailD_cons]
      show (rebuildTM).run (cs.length + 2)
        (rebuildTM.step ⟨(0, []), l, hd, c :: (cs ++ (mkB :: p0))⟩) = _
      rw [hstep]
      rw [ih [] c (z0 :: l) p0 (by simp)
        hA' hcA hcB hB']
      simp only [List.length_cons]
      rw [padTo_nil (cs.length + 1)]
      simp [List.reverse_cons, List.append_assoc]
    | x :: tl =>
      have hstep : (rebuildTM).step ⟨(0, x :: tl), l, hd, c :: (cs ++ (mkB :: p0))⟩
          = ⟨(0, tl), x :: l, c, cs ++ (mkB :: p0)⟩ := by
        rw [step_write x tl l (c :: (cs ++ (mkB :: p0))) hd hdB]
        simp only [List.headD_cons, List.tailD_cons]
      show (rebuildTM).run (cs.length + 2)
        (rebuildTM.step ⟨(0, x :: tl), l, hd, c :: (cs ++ (mkB :: p0))⟩) = _
      rw [hstep]
      rw [ih tl c (x :: l) p0 (by simp only [List.length_cons] at hge ⊢; omega)
        hA' hcA hcB hB']
      simp only [List.length_cons]
      rw [padTo_cons x tl (cs.length + 1)]
      simp [List.reverse_cons, List.append_assoc]

/-! ### §3.3 后段：左走回 `mkA`、右移一格落定 -/

/-- **左走 `|k|+1` 格到 `k` 之后的 `x`**（`x ≠ mkA`，`k` 里没有 `mkA`）。 -/
theorem rebuild_walkL (k : List Sym6) :
    ∀ (x h : Sym6) (pre r : List Sym6), x ≠ mkA → (∀ y ∈ k, y ≠ mkA) → h ≠ mkA →
      (rebuildTM).run (k.length + 1) ⟨(1, []), k ++ (x :: pre), h, r⟩
        = ⟨(1, []), pre, x, k.reverse ++ h :: r⟩ := by
  induction k with
  | nil =>
    intro x h pre r hx hk hh
    show (rebuildTM).run 1 ⟨(1, []), x :: pre, h, r⟩ = ⟨(1, []), pre, x, h :: r⟩
    rw [run_one, step_back [] (x :: pre) r h hh]
    simp
  | cons y ks ih =>
    intro x h pre r hx hk hh
    have hy : y ≠ mkA := hk y (by simp)
    have hk' : ∀ z ∈ ks, z ≠ mkA := fun z hz => hk z (by simp [hz])
    have hlen : (y :: ks).length + 1 = 1 + (ks.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add]
    show (rebuildTM).run (ks.length + 1)
        ((rebuildTM).step ⟨(1, []), y :: (ks ++ (x :: pre)), h, r⟩) = _
    rw [step_back [] (y :: (ks ++ (x :: pre))) r h hh]
    simp only [List.tailD_cons, List.headD_cons]
    rw [ih x y pre (h :: r) hx hk' hy]
    simp [List.reverse_cons, List.append_assoc]

theorem rev_cons_append (t : List Sym6) (w : Sym6) (pre : List Sym6) :
    (w :: t).reverse ++ pre = t.reverse ++ (w :: pre) := by
  rw [List.reverse_cons, List.append_assoc]
  rfl

/-- **后段**（`|block|+2` 步）：从 `mkB` 出发、左上下文是整块倒序，回到块首格并进入接受态。 -/
theorem rebuild_back_run (w : Sym6) (ws : List Sym6) (rest p0 : List Sym6)
    (hw : w ≠ mkA) (hws : ∀ y ∈ ws, y ≠ mkA) :
    (rebuildTM).run (ws.length + 3)
      ⟨(1, []), ws.reverse ++ (w :: (mkA :: rest)), mkB, p0⟩
    = ⟨(2, []), mkA :: rest, w, ws ++ (mkB :: p0)⟩ := by
  have h1 := rebuild_walkL ws.reverse w mkB (mkA :: rest) p0 hw
    (fun y hy => hws y (by simpa using hy)) (by decide : mkB ≠ mkA)
  have hlen : ws.length + 3 = (ws.reverse.length + 1) + 1 + 1 := by
    simp [List.length_reverse]
  rw [hlen]
  rw [TM.run_add]
  rw [TM.run_add]
  rw [h1]
  show (rebuildTM).step ((rebuildTM).step
      ⟨(1, []), mkA :: rest, w, ws.reverse.reverse ++ mkB :: p0⟩) = _
  rw [List.reverse_reverse]
  rw [step_back [] (mkA :: rest) (ws ++ (mkB :: p0)) w hw]
  simp only [List.headD_cons, List.tailD_cons]
  rw [step_at_mkA [] rest (w :: (ws ++ (mkB :: p0)))]
  simp only [List.headD_cons, List.tailD_cons]

/-! ### §3.4 合体：重建段主定理 -/

/-- **★ 重建段主定理**：从「块首格当头的落点」开始，`2|block|+3` 步后
**精确等于** `symRecode_ent6b` 的入口（`l := mkA :: rest`、`a := mkB`、`rest := p0`）。
`hL`（块长 = `5w`）是唯一的几何前提：重建只覆写/清空块内格子，不移动 `mkB`。 -/
theorem rebuild_run (w : ℕ) (e : UnivFinS1.Ent) (cells : List Sym6) (hd : Sym6)
    (rest p0 : List Sym6)
    (hL : cells.length + 1 = (ent6b w e).length)
    (hdA : hd ≠ mkA) (hdB : hd ≠ mkB)
    (hA : ∀ x ∈ cells, x ≠ mkA) (hB : ∀ x ∈ cells, x ≠ mkB) :
    (rebuildTM).run (2 * (cells.length + 1) + 3)
      ⟨(0, ent6b w e), mkA :: rest, hd, cells ++ (mkB :: p0)⟩
    = ⟨(2, []), mkA :: rest, (ent6b w e).headD z0,
        (ent6b w e).tailD [] ++ mkB :: p0⟩ := by
  have hge : (ent6b w e).length ≤ cells.length + 1 := by omega
  have hpad : padTo (ent6b w e) (cells.length + 1) = ent6b w e := by
    rw [show cells.length + 1 = (ent6b w e).length from hL]
    exact padTo_self _
  obtain ⟨t, ht⟩ := ent6b_cons w e
  have hLt : t.length + 1 = (ent6b w e).length := by rw [ht]; simp
  have hsplit : 2 * (cells.length + 1) + 3 = (cells.length + 2) + (t.length + 3) := by
    omega
  have hnm := ent6b_no_mkA w e
  rw [ht] at hnm
  have htA : ∀ y ∈ t, y ≠ mkA := fun y hy => hnm y (by simp [hy])
  rw [hsplit, TM.run_add, rebuild_fwd cells (ent6b w e) hd (mkA :: rest) p0 hge hA hdA hdB hB,
    hpad, ht]
  rw [rev_cons_append]
  rw [rebuild_back_run (phi true) t rest p0 (by decide : phi true ≠ mkA) htA]
  simp [List.headD_cons, List.tailD_cons]

/-- **重建段（块比 `5w` 长的情形）**：余量清成 `z0`，落点 = `ent6b` 本体 + `z0` 垫。
此时重编码入口的邻格 `a` 读到的是 `z0`（`symIdx z0 = 0`，合法）。 -/
theorem rebuild_run_pad (w : ℕ) (e : UnivFinS1.Ent) (cells : List Sym6) (hd : Sym6)
    (rest p0 : List Sym6)
    (hge : (ent6b w e).length ≤ cells.length + 1)
    (hdA : hd ≠ mkA) (hdB : hd ≠ mkB)
    (hA : ∀ x ∈ cells, x ≠ mkA) (hB : ∀ x ∈ cells, x ≠ mkB) :
    (rebuildTM).run (2 * (cells.length + 1) + 3)
      ⟨(0, ent6b w e), mkA :: rest, hd, cells ++ (mkB :: p0)⟩
    = ⟨(2, []), mkA :: rest, (ent6b w e).headD z0,
        (ent6b w e).tailD []
          ++ List.replicate (cells.length + 1 - (ent6b w e).length) z0 ++ mkB :: p0⟩ := by
  obtain ⟨t, ht⟩ := ent6b_cons w e
  have hnm := ent6b_no_mkA w e
  rw [ht] at hnm ⊢
  -- `ws = t ++ z0 垫`，`w0 = phi true`
  have hpad' : padTo (phi true :: t) (cells.length + 1)
      = phi true :: (t ++ List.replicate (cells.length + 1 - (t.length + 1)) z0) := by
    unfold padTo
    rw [List.length_cons, List.cons_append]
  have hwsA : ∀ y ∈ t ++ List.replicate (cells.length + 1 - (t.length + 1)) z0, y ≠ mkA := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate] at hy
    rcases hy with h | ⟨_, rfl⟩
    · exact hnm y (by simp [h])
    · exact by decide
  have hge' : (phi true :: t).length ≤ cells.length + 1 := by rw [← ht]; exact hge
  have hsplit : 2 * (cells.length + 1) + 3
      = (cells.length + 2) + ((t ++ List.replicate (cells.length + 1 - (t.length + 1)) z0).length + 3) := by
    rw [List.length_append, List.length_replicate]
    have htl : t.length ≤ cells.length := by
      rw [List.length_cons] at hge'; omega
    omega
  rw [hsplit]
  rw [TM.run_add]
  rw [rebuild_fwd cells (phi true :: t) hd (mkA :: rest) p0 hge' hA hdA hdB hB]
  rw [hpad']
  rw [rev_cons_append,
    rebuild_back_run (phi true) (t ++ List.replicate (cells.length + 1 - (t.length + 1)) z0)
      rest p0 (by decide : phi true ≠ mkA) hwsA]
  simp only [List.headD_cons, List.tailD_cons, List.append_assoc, List.length_cons]

/-! ### §3.5 接到重编码：`rebuild → symRecode` 一条链 -/

/-- `z0 = blankS`（`Sym6` 的 0 号 = `f6 none`）。 -/
theorem z0_eq_blankS : (z0 : Sym6) = blankS := by decide

/-- **★ 接到重编码**：`rebuildTM` 跑 `2L+3` 步后正是 `symRecode_ent6b` 的入口，
于是 `symRecode` 再跑 `12w+4` 步直接落到重编码的接受态。
（`hav : symIdx mkB + 1 < w` 由 `w ≥ 4` 给出：`symIdx mkB = 2`。） -/
theorem rebuild_recode_run (w : ℕ) (e : UnivFinS1.Ent) (cells : List Sym6) (hd : Sym6)
    (rest p0 : List Sym6) (hfit : UnivFinS2.EntFits w e) (hw : 4 ≤ w)
    (hL : cells.length + 1 = (ent6b w e).length)
    (hdA : hd ≠ mkA) (hdB : hd ≠ mkB)
    (hA : ∀ x ∈ cells, x ≠ mkA) (hB : ∀ x ∈ cells, x ≠ mkB) :
    (symRecode w).run (12 * w + 4)
        (recast (Q' := ℕ × ℕ) ((5 * w, 0))
          ((rebuildTM).run (2 * (cells.length + 1) + 3)
            ⟨(0, ent6b w e), mkA :: rest, hd, cells ++ (mkB :: p0)⟩))
      = ⟨(0, 9), mkA :: rest, (ent6b w ⟨e.dst, symIdx mkB, e.dir⟩).headD blankS,
          (ent6b w ⟨e.dst, symIdx mkB, e.dir⟩).tailD [] ++ mkB :: p0⟩ := by
  have hop := rebuild_run w e cells hd rest p0 hL hdA hdB hA hB
  rw [hop]
  simp only [recast]
  have hz : (ent6b w e).headD z0 = (ent6b w e).headD blankS := by rw [z0_eq_blankS]
  rw [hz]
  refine symRecode_ent6b w e mkB (mkA :: rest) p0 hfit hw ?_
  have : symIdx mkB = 2 := by decide
  omega

/-! ## §4 步数账：`(d+1)` 导航项必须换掉，但仍是 `O(d)` -/

/-- 重建段步数：`2|block| + 3`（前段 `|block|+2` + 后段 `|block|+1`）。 -/
theorem rebuild_steps (L : ℕ) : (L + 2) + (L + 1) = 2 * L + 3 := by omega

/-- **`(d+1)` 项不够**：`d+1 < 2d+3`（`L = d+1` 时重建就要 `2d+5`）。 -/
theorem rebuild_exceeds_navbudget (d : ℕ) : d + 1 < 2 * d + 3 := by omega

/-- **换掉后仍是 `O(d)`**：`K6b - (d+1) + (2d+3) ≤ 10d+26`（`k, w ≤ d`）。
即把虚的 `(d+1)` 导航项换成真的 `2d+3` 重建项，右支总账的线性阶不变。 -/
theorem K6b_rebuild_le (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    PvsNP.UnivStep6.K6b k w d - (d + 1) + (2 * d + 3) ≤ 10 * d + 26 := by
  unfold PvsNP.UnivStep6.K6b
  have : d + 1 ≤ (3 * d + 5) + (d + 1) + 8 + (3 * k + (2 * w + 8)) := by omega
  omega

end UnivRebuild6
end PvsNP

#print axioms PvsNP.UnivRebuild6.asymShift_landing_ne_ent6b_head
#print axioms PvsNP.UnivRebuild6.rebuild_run
#print axioms PvsNP.UnivRebuild6.rebuild_run_pad
#print axioms PvsNP.UnivRebuild6.rebuild_recode_run
#print axioms PvsNP.UnivRebuild6.K6b_rebuild_le
