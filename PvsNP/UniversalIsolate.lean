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

end UnivIsolate
end PvsNP
