import PvsNP.UniversalStep6Full

/-!
# L77 · 隔离区 / 布局移位：把写目标从锚上挪开 —— 以及 L74 §3 的机器级版本

## 背景（L74 的证否，一句话）

`layOf6` 的第一个 `mkA` 恰在**绝对下标 `d`**（`layOf6_prefix_length`），
而 `copySpan6n d` 的**写目标距离也是 `d`**（`copyD` 的两个写目标状态 `2+d` / `2+2d`）
⇒ 「就地搬运、期望锚存活」在几何上不成立。

## 本文件交的两件事

**§1（正面：修法就是布局移位一格）** `layIso6`：把前缀从 `d` 格缩成 `d-1` 格
（等价地：把第一个锚往左挪一格）。于是

  * `decLay6` **逐字不变**（`decLay6_layIso6`：解码只看锚，前缀长度是自由参数）；
  * 锚几何变了：第一个锚在下标 `d-1`（`layIso6_prefix_length`），
    **不在写窗口 `[d, d+5w)` 内**（`layIso6_anchor_outside_window`）；
  * 仍是恰两个 `mkA`（`cntA6_layIso6`）。

也就是说：L74 §3 的几何冲突 **不是 `copySpan6n` 的固有性质，而是 `layOf6` 的间距参数选错了**
（`prefix = d` 与 `write offset = d` 撞车；把任一个挪 1 就解耦）。

**§2（L74 §3 的机器级版本 —— 它是真的）** 在**原地版**（前缀恰 `d`，写窗口正压锚）上，
把 L74 §3 那句「写目标落在锚格上」从「读闭式能看出」升成**定理**：

  `copySpan6n_drop_d_head`：若初始带子形如 `a₀ :: R` 且 `R.map dec6 = bs.map some ++ ␣^d ++ after`，
  则跑完 `(|bs|+1)·(2d+1)` 步后，落点带子的**第 `d` 格**是 `f6 (some b)`
  ⇒ 它**不可能是 `mkA`**（`dec6 mkA = none ≠ some b`）。
  于是「初始第 `d` 格是 `mkA`」时，那个锚**必被抹平**：`layOf6` 的首锚正是这种情况。

  证明是**符号级**的（L74 §2 的路线）：不逐格追踪，只
  (a) 用投影同态把 `Sym6` 的 `run` 化成纯 `Option Bool` 的 `run`（`copySpan6n_run_proj`），
  (b) 纯机上用现成闭式 `copySpan_run`，
  (c) 在**落点**读一格（`drop d` 的表头）。没有任何「头在第几步走到第几格」的簿记。

**§3** 诚实清单：`step6TM_run` 仍未拼（缺的是**引擎在锚世界里的 lift** 与**移位/摆头段**，
不是符号数、也不是本文件的几何）；`K6` 不变（`11d + 23`，引用 L74 `K6_final`）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivIsolate

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS3
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS8
open PvsNP.UnivFinS10
open PvsNP.UnivStep6
open PvsNP.UnivRebase
open PvsNP.UnivDelta
open PvsNP.UnivStep6Full

/-! ## §1 布局移位一格：`layIso6`

`layOf6 = [入口 5w][间隙 d-5w] mkA [目标 5w] mkA [R] mkB [L] mkB`（前缀长 `d`）。
`layIso6 = [入口 5w][间隙 d-5w-1] mkA [目标 5w] mkA [R] mkB [L] mkB`（前缀长 `d-1`）。

唯一差别：**第一个锚左移一格**。这样 `copySpan6n d` 的写窗口 `[d, d+5w)` 正好是
「第一个锚之后的目标块」，锚 `d-1` 在窗口左边、`d+5w` 在窗口右边，两个都不被写。 -/

/-- 布局（移位版）：`[入口 5w][间隙 d-5w-1] mkA [目标 5w] mkA [R] mkB [L] mkB`。 -/
def layIso6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) : List Sym6 :=
  ent6b w e
    ++ (List.replicate (d - 5 * w - 1) (f6 none)
      ++ (mkA :: (ent6b w e
        ++ (mkA :: ((R.map f6)
          ++ (mkB :: ((L.map f6) ++ [mkB])))))))

/-- 同样的形状写成「前缀 ++ 锚骨架」（`decLay6_shape` 的输入形）。 -/
theorem layIso6_eq_shape (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    layIso6 w d e L R
      = (ent6b w e ++ List.replicate (d - 5 * w - 1) (f6 none))
        ++ mkA :: (ent6b w e
          ++ mkA :: ((R.map f6) ++ mkB :: ((L.map f6) ++ [mkB]))) := by
  unfold layIso6
  simp only [List.append_assoc]

/-- 任何「`ent6b` ++ 一段 `f6 none`」的前缀都不含 `mkA`。 -/
theorem ent6b_gap_no_mkA (w g : ℕ) (e : Ent) :
    ∀ x ∈ (ent6b w e ++ List.replicate g (f6 none)), x ≠ mkA := by
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact ent6b_no_mkA w e x hx
  · exact replicate_f6none_no_mkA g x hx

/-- `layIso6` 的前缀不含 `mkA`。 -/
theorem layIso6_prefix_no_mkA (w d : ℕ) (e : Ent) :
    ∀ x ∈ (ent6b w e ++ List.replicate (d - 5 * w - 1) (f6 none)), x ≠ mkA :=
  ent6b_gap_no_mkA w _ e

/-- **★ 解码不变**：`decLay6` 只看锚，前缀长度是自由参数 ⇒ 移位版与 `layOf6` 解出同一台机器配置。 -/
theorem decLay6_layIso6 (k w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    decLay6 k w d (layIso6 w d e L R) = decLay6 k w d (layOf6 w d e L R) := by
  rw [layIso6_eq_shape, layOf6_eq_shape]
  rw [decLay6_append_prefix k w d (ent6b w e ++ List.replicate (d - 5 * w - 1) (f6 none)) _
    (ent6b_gap_no_mkA w _ e)]
  rw [decLay6_append_prefix k w d (ent6b w e ++ List.replicate (d - 5 * w) (f6 none)) _
    (ent6b_gap_no_mkA w _ e)]

/-- **★ 第一个锚的绝对下标 = `d-1`**（对照 L74 的 `layOf6_prefix_length`：那里是 `d`）。 -/
theorem layIso6_prefix_length (w d : ℕ) (e : Ent) (L R : List (Option Bool))
    (hif : EntFits w e) (hw : 1 ≤ w) (hd : 5 * w + 1 ≤ d) :
    (ent6b w e ++ List.replicate (d - 5 * w - 1) (f6 none)).length = d - 1 := by
  rw [List.length_append, ent6b_length w e hif hw, List.length_replicate]
  omega

/-- 布局移位版仍有**恰两个** `mkA`（与 `layOf6` 同）。 -/
theorem cntA6_layIso6 (w d : ℕ) (e : Ent) (L R : List (Option Bool)) :
    cntA6 (layIso6 w d e L R) = 2 := by
  rw [layIso6_eq_shape]
  have hP : ∀ x ∈ (ent6b w e ++ List.replicate (d - 5 * w - 1) (f6 none)), x ≠ mkA :=
    layIso6_prefix_no_mkA w d e
  rw [cntA6_append_mkA_zero _ _ hP,
    cntA6_append_mkA_zero (ent6b w e) _ (ent6b_no_mkA w e),
    cntA6_append_mkB_zero (R.map f6) _ (map_f6_no_mkA R),
    cntA6_append_mkB_zero (L.map f6) _ (map_f6_no_mkA L), cntA6_nil]

/-- **★ 移位布局的解码一步**：把 `layOf6` 换成 `layIso6`，`decLay6` 的解码结论**逐字不变**
（`step6_decode_of_tape` 的「落点 = `layIso6`」版）。 -/
theorem decLay6_layIso6_step {k : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (l r : List (Fin 3)) (w d : ℕ) (hif : EntFits w (entryOf U q a))
    (hstate : (stepByEntry U q a l r).state.val < k)
    (hdirw : (entryOf U q a).dir + 1 < w) (hhw : (stepByEntry U q a l r).head.val + 1 < w)
    (hsw : (stepByEntry U q a l r).state.val + 1 < w) :
    decLay6 k w d (layIso6 w d
        ⟨(stepByEntry U q a l r).state.val, (stepByEntry U q a l r).head.val,
          (entryOf U q a).dir⟩
        ((stepByEntry U q a l r).left.map e3) ((stepByEntry U q a l r).right.map e3))
      = some (cfgSym (fun s => e3 s) (stepByEntry U q a l r)) := by
  rw [decLay6_layIso6]
  exact decLay6_layStep6 U q a l r w d hif hstate hdirw hhw hsw

/-! ### §1.1 写窗口：`[p+d, p+d+5w)` —— 精确的几何冲突与精确的解耦

`copySpan6n d` 每回合写一格；第 `k` 回合写的位置 = 头起始 `p` 加 `k`（回程落位）加 `d`。
源块宽 `5w` ⇒ 写窗口 = `[p+d, p+d+5w)`。以下三条只做**算术**，但把 §1 的意义钉死：
`layOf6`（前缀 `d`）的锚落在窗口里，`layIso6`（前缀 `d-1`）的锚落在窗口外。 -/

/-- `layOf6`：第一个锚的绝对下标 `d` **在**写窗口 `[d, d+5w)` 内（`5w ≥ 1`）。 -/
theorem layOf6_anchor_in_window (w d : ℕ) (hw : 1 ≤ w) :
    d ≤ d ∧ d < d + 5 * w :=
  ⟨le_rfl, by omega⟩

/-- `layIso6`：第一个锚的绝对下标 `d-1` **不在**写窗口 `[d, d+5w)` 内（`d ≥ 1`）。 -/
theorem layIso6_anchor_left_outside_window (w d : ℕ) (hd : 1 ≤ d) :
    ¬ (d ≤ d - 1 ∧ d - 1 < d + 5 * w) := by
  intro h
  omega

/-- `layIso6`：第二个锚的绝对下标 `d+5w` **不在**窗口内（窗口右开）。 -/
theorem layIso6_anchor_right_outside_window (w d : ℕ) :
    ¬ (d ≤ d + 5 * w ∧ d + 5 * w < d + 5 * w) := by
  intro h
  omega

/-- 合并版：`layIso6` 的两个锚都在写窗口外。 -/
theorem layIso6_anchors_outside_window (w d : ℕ) (hd : 1 ≤ d) :
    ¬ (d ≤ d - 1 ∧ d - 1 < d + 5 * w) ∧ ¬ (d ≤ d + 5 * w ∧ d + 5 * w < d + 5 * w) :=
  ⟨layIso6_anchor_left_outside_window w d hd, layIso6_anchor_right_outside_window w d⟩


/-! ## §2 机器级版本：原地版（前缀 `d`）的第 `d` 格被写成 `f6 (some b)`

L74 §3 说「写目标恰好落在锚格上」，但**没写成定理**（它明说「那需要 `copySpan5_run` 的头位置追踪，
正是本文件刻意回避的下标簿记」）。这里给出一个**不需要任何逐格追踪**的路子：
先用投影同态 `copySpan6n_run_proj` 把 `Sym6` 的 `run` 换成纯机 `copySpanTM` 的 `run`，
再用现成闭式 `copySpan_run` 算出落点带子，然后在**落点**读第 `|L|+d` 格。

结论 `copySpan6n_drop_target_dec`：落点带子第 `|L| + d` 格**解码成 `some b`**；
而 `mkA`/`mkB` 都解码成 `none`，所以那一格**不可能是锚**
（`copySpan6n_drop_target_ne_mkA` / `..._ne_mkB`）。
在 `layOf6` 里 `L = []`、第 `d` 格正是第一个 `mkA` ⇒ 那个锚必被抹平。 -/

/-- 投影不改带子长度。 -/
theorem proj6_left_length {Q : Type} (c : Cfg Q Sym6) : (proj6 c).left.length = c.left.length := by
  simp [proj6, cfgSym]

theorem proj6_right_length {Q : Type} (c : Cfg Q Sym6) : (proj6 c).right.length = c.right.length := by
  simp [proj6, cfgSym]

theorem proj6_state {Q : Type} (c : Cfg Q Sym6) : (proj6 c).state = c.state := rfl

/-- 摊平带子与投影交换：`tapeOf (proj6 c) = (tapeOf c).map dec6`。 -/
theorem tapeOf_proj {Q : Type} (c : Cfg Q Sym6) :
    PvsNP.UnivFinS4.tapeOf (proj6 c) = (PvsNP.UnivFinS4.tapeOf c).map dec6 :=
  tapeOf_cfgSym dec6 c

/-- `map` 与 `drop` 交换（Mathlib 里没有 `List.drop_map`，这里补一条）。 -/
theorem drop_map_iso {α β : Type} (f : α → β) : ∀ (l : List α) (n : ℕ),
    (l.map f).drop n = (l.drop n).map f
  | [], _ => by simp
  | _ :: _, 0 => rfl
  | a :: t, n + 1 => by
    rw [List.map_cons, List.drop_succ_cons, List.drop_succ_cons, drop_map_iso f t n]

/-- `dec6` 在 `some b` 上的纤维是单点（有限检查）。 -/
theorem dec6_eq_some {x : Sym6} {b : Bool} (h : dec6 x = some b) : x = f6 (some b) := by
  revert h
  fin_cases x <;> (intro h; cases b <;> first | rfl | (exfalso; revert h; decide))

/-- `drop` 落回第二段源区：`S ++ x :: (replicate k x ++ (S ++ A))` 的第 `|S|+k+1` 格起。 -/
theorem drop_replicate_self {α : Type} (S : List α) (x : α) (k : ℕ) (A : List α) :
    List.drop (S.length + k + 1) (S ++ x :: (List.replicate k x ++ (S ++ A))) = S ++ A := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show S.length + k + 1 - S.length = k + 1 from by omega, List.drop_succ_cons,
    List.drop_append_of_le_length (by simp)]
  simp

/-- `drop (|P| + m) (P ++ rest) = drop m rest`。 -/
theorem drop_length_append {α : Type} : ∀ (P rest : List α) (m : ℕ),
    List.drop (P.length + m) (P ++ rest) = List.drop m rest
  | [], rest, m => by simp
  | a :: t, rest, m => by
    have h : (a :: t).length + m = (t.length + m) + 1 := by simp only [List.length_cons]; omega
    rw [h, List.cons_append, List.drop_succ_cons]
    exact drop_length_append t rest m

/-- 带子形如 `P ++ y :: (S ++ x :: (replicate k x ++ y :: (S ++ A)))` 时，第 `|P|+|S|+k+2` 格 = `y`。
（这是「落点第二段源区首格」的通用读法；纯 `drop` 代数。） -/
theorem drop_pad_head {α : Type} (P : List α) (y : α) (S : List α) (x : α) (k : ℕ)
    (A : List α) :
    (List.drop (P.length + (S.length + (k + 2)))
      (P ++ y :: (S ++ (x :: (List.replicate k x ++ (y :: (S ++ A))))))).head? = some y := by
  rw [drop_length_append]
  rw [show S.length + (k + 2) = (S.length + (k + 1)) + 1 from by omega, List.drop_succ_cons]
  rw [drop_length_append]
  rw [show k + 1 = k + 1 from rfl, List.drop_succ_cons]
  rw [List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp)]
  simp

/-- **★ 落点第 `|L|+d` 格解码成 `some b`**（投影版，`map dec6` 形状）。
初始：头在 `a0`（解码 `some b`）、左上下文 `L`、右带 `R`，且 `R` 解码后是
`bs` 的像 + `d` 格空白 + `after`。跑 `(|bs|+1)(2d+1)` 步后，落点带子第 `|L|+d` 格解码成 `some b`。 -/
theorem copySpan6n_drop_target_dec {d : ℕ} (hd : 2 ≤ d) {b : Bool} {bs : List Bool}
    (hlen : bs.length + 2 ≤ d) {after : List (Option Bool)} (ha : 1 ≤ after.length)
    (L : List Sym6) {a0 : Sym6} (hdec : dec6 a0 = some b) (R : List Sym6)
    (hR : R.map dec6
      = bs.map some ++ (List.replicate (d - (bs.length + 1)) none
          ++ (List.replicate (bs.length + 1) none ++ after))) :
    (((PvsNP.UnivFinS4.tapeOf ((copySpan6n d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, L, a0, R⟩)).drop (L.length + d)).head?).map dec6 = some (some b) := by
  -- 初始配置的投影
  have hproj : proj6 (⟨⟨0, by omega⟩, L, a0, R⟩ : Cfg (Fin (3 * d + 5)) Sym6)
      = ⟨⟨0, by omega⟩, L.map dec6, some b,
          bs.map some ++ (List.replicate (d - (bs.length + 1)) none
            ++ (List.replicate (bs.length + 1) none ++ after))⟩ := by
    simp only [proj6, cfgSym, hdec, hR]
  have hrun := copySpan6n_run_proj d ((bs.length + 1) * (2 * d + 1))
    (⟨⟨0, by omega⟩, L, a0, R⟩ : Cfg (Fin (3 * d + 5)) Sym6)
  rw [hproj, copySpan_run d hd b bs (L.map dec6) after hlen ha] at hrun
  -- 落点摊平（纯机闭式的读法）
  have htape : PvsNP.UnivFinS4.tapeOf (proj6 ((copySpan6n d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, L, a0, R⟩))
      = (L.map dec6).reverse ++ (some b :: bs.map some)
        ++ none :: (List.replicate (d - bs.length - 2) none
          ++ ((some b :: bs.map some) ++ after)) := by
    rw [hrun]
    simp only [PvsNP.UnivFinS4.tapeOf, List.reverse_append, List.reverse_reverse,
      List.cons_append, List.append_assoc]
  rw [tapeOf_proj] at htape
  rw [← List.head?_map, ← drop_map_iso, htape]
  -- 落点带子第 `|L|+d` 格 = 第二段源区首格（纯 `drop` 代数，无逐格追踪）
  have hidx : L.length + d
      = (L.map dec6).reverse.length
        + ((bs.map some).length + ((d - bs.length - 2) + 2)) := by
    simp only [List.length_reverse, List.length_map, List.length_cons]
    omega
  rw [hidx]
  simpa only [List.cons_append, List.append_assoc] using
    drop_pad_head (L.map dec6).reverse (some b) (bs.map some) none (d - bs.length - 2) after

/-- **★ 锚被抹平（机器级）**：落点第 `|L|+d` 格**不是 `mkA`**（也不是 `mkB`）。
`layOf6` 里 `L = []` 且第 `d` 格恰是第一个 `mkA` ⇒ 那个锚必被抹平。 -/
theorem copySpan6n_drop_target_ne_mkA {d : ℕ} (hd : 2 ≤ d) {b : Bool} {bs : List Bool}
    (hlen : bs.length + 2 ≤ d) {after : List (Option Bool)} (ha : 1 ≤ after.length)
    (L : List Sym6) {a0 : Sym6} (hdec : dec6 a0 = some b) (R : List Sym6)
    (hR : R.map dec6
      = bs.map some ++ (List.replicate (d - (bs.length + 1)) none
          ++ (List.replicate (bs.length + 1) none ++ after))) :
    ((PvsNP.UnivFinS4.tapeOf ((copySpan6n d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, L, a0, R⟩)).drop (L.length + d)).head? ≠ some mkA := by
  intro h
  have hdec6 := copySpan6n_drop_target_dec hd hlen ha L hdec R hR
  rw [h] at hdec6
  simp [dec6_mkA] at hdec6

/-- 同款：那一格也不是 `mkB`。 -/
theorem copySpan6n_drop_target_ne_mkB {d : ℕ} (hd : 2 ≤ d) {b : Bool} {bs : List Bool}
    (hlen : bs.length + 2 ≤ d) {after : List (Option Bool)} (ha : 1 ≤ after.length)
    (L : List Sym6) {a0 : Sym6} (hdec : dec6 a0 = some b) (R : List Sym6)
    (hR : R.map dec6
      = bs.map some ++ (List.replicate (d - (bs.length + 1)) none
          ++ (List.replicate (bs.length + 1) none ++ after))) :
    ((PvsNP.UnivFinS4.tapeOf ((copySpan6n d).run ((bs.length + 1) * (2 * d + 1))
        ⟨⟨0, by omega⟩, L, a0, R⟩)).drop (L.length + d)).head? ≠ some mkB := by
  intro h
  have hdec6 := copySpan6n_drop_target_dec hd hlen ha L hdec R hR
  rw [h] at hdec6
  simp [dec6_mkB] at hdec6

/-! ## §3 `K6`：不变（引用 L74）

隔离区的**段机**（把表项搬进纯区 / 搬回 / 摆头）本次**没有建**，所以不新增状态数断言。
现有段集合的账仍是 L74 的 `K6_final : K6b ≤ 11d + 23`，本文件不动它。 -/

/-- `K6` 不变（L74 `K6_final` 的直接引用，`k, w ≤ d`）。 -/
theorem K6_unchanged (k w d : ℕ) (hk : k ≤ d) (hw : w ≤ d) :
    K6b k w d ≤ 11 * d + 23 :=
  K6_final k w d hk hw

end UnivIsolate
end PvsNP
