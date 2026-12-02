import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L7j · V3 表区定位机 `seekTableTM`（扫过 `endSt`，停在它右邻一格）

交接卡：`CARD_L7j_表区定位.md`。

## 先报实测布局（卡 §2.2）

* `encodeV3 k c`（`TapeV3`）的**最后一个符号就是 `endSt`**，它之后**没有东西**
  （`encodeV3_mk`：`… · endCfg · cell k s ++ [endSt]`）——再往右是空白。
* 计划中的整机布局 `encodeStep`（`DESIGN_STEP_TM.md`，**尚未写 `.lean`**）为
  `start │ 表区(LSym) │ edge │ 配置区 … │ endSt │ 工作区 6 格 │ endWk`。
  即：`endSt` 之后紧跟**工作区第一个格**（`cell h` 的首位），而**表区在整条带的最左端**，
  不在 `endSt` 右侧。

所以卡里「越过 `endSt` 就落在表区首格」在现有编码下**不成立**。本文件按实际布局
实现其可兑现的部分：**右扫、越过 `endSt`、停在它右邻那一格**（不论那一格是工作区首格，
还是别的尾巴 `M` 的首格）——机器对 `endSt` 之后的内容**完全不敏感**，只吃 `endSt`。
若将来把表区改挂到 `endSt` 右边，本机原样可用，落点就是表首。

## 机器（字母表 `Γ = Option V3Sym`，4 状态）

`scan`：看当前格——
* `some .endSt` ⇒ 原样写回、**右移一格**、进 `past`（这就是「跨过它」）；
* 空白 `none` ⇒ 进 `bad`（reject，`stay`，一字不动）；
* 其它 ⇒ 原样写回、右移一格、留在 `scan`。

`past`：进 `done`（accept，`stay`，读头就停在 `endSt` 右邻）。`done` / `bad` 自环。

## 步数账（`d + 2`）

设读头与 `endSt` 之间有 `ys`（`ys.length = d - 1`，即 `d` = 踩上 `endSt` 的步数）：

* `ys.length + 1` 步：右移并个别踩上 `endSt`（状态仍 `scan`，`reach`）；
* 再 `1` 步：`scan` 上认出 `endSt` ⇒ 右移进 `past`（读头已到 `endSt` 右邻）；
* 再 `1` 步：`past` ⇒ `done`（accept），读头不动。

合计 `ys.length + 3 = d + 2`（`d := ys.length + 1`）；且 `d + 1` 步时尚未 accept（`not_accept`）。

## 判据

零 `sorry` / `admit` / 新 `axiom` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace SeekTableV3TM

open PvsNP.TapeV3

set_option autoImplicit false

/-- 机器字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 状态：`scan` 右扫；`past` 已跨过 `endSt`（准备停）；`done` accept；`bad` reject。 -/
inductive St : Type
  | scan | past | done | bad
  deriving DecidableEq, Repr

/-- 转移函数。`scan` 上：`endSt` ⇒ 跨过它进 `past`；空白 ⇒ reject；其它右移。 -/
def δ : St → Γ → St × Γ × Dir
  | .scan, none => (.bad, none, .stay)
  | .scan, some .endSt => (.past, some .endSt, .right)
  | .scan, some s => (.scan, some s, .right)
  | .past, a => (.done, a, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- **表区定位机**：右扫越过 `endSt`，停在它右邻一格接受；撞空白拒绝。 -/
def seekTableTM : TM St Γ where
  start := .scan
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δ

/-- 带面（左带反序 ++ 读头格 ++ 右带），与 `RewindV3TM.tapeΓ` 同口径。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeΓ_eq {Q : Type} (q : Q) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeΓ (⟨q, L, a, R⟩ : Cfg Q Γ) = L.reverse ++ a :: R := rfl

/-! ## 1. `δ` 的化简 -/

@[simp] theorem blank_eq : seekTableTM.blank = none := rfl

theorem δ_scan_none : seekTableTM.δ .scan none = (.bad, none, Dir.stay) := rfl

theorem δ_scan_endSt :
    seekTableTM.δ .scan (some V3Sym.endSt) = (.past, some V3Sym.endSt, Dir.right) := rfl

theorem δ_scan_right {s : V3Sym} (hs : s ≠ V3Sym.endSt) :
    seekTableTM.δ .scan (some s) = (.scan, some s, Dir.right) := by
  change δ .scan (some s) = (.scan, some s, Dir.right)
  cases s with
  | start => rfl
  | b n => rfl
  | sep => rfl
  | hd => rfl
  | endCfg => rfl
  | endSt => exact absurd rfl hs

theorem δ_past (a : Γ) : seekTableTM.δ .past a = (.done, a, Dir.stay) := rfl

theorem δ_done (a : Γ) : seekTableTM.δ .done a = (.done, a, Dir.stay) := rfl

theorem δ_bad (a : Γ) : seekTableTM.δ .bad a = (.bad, a, Dir.stay) := rfl

/-! ## 2. 单步展开 -/

@[simp] theorem run_one (c : Cfg St Γ) : seekTableTM.run 1 c = seekTableTM.step c := rfl

theorem scan_not_halted (L : List Γ) (a : Γ) (R : List Γ) :
    ¬ seekTableTM.halted ⟨.scan, L, a, R⟩ := by
  simp [TM.halted, seekTableTM]

theorem past_not_halted (L : List Γ) (a : Γ) (R : List Γ) :
    ¬ seekTableTM.halted ⟨.past, L, a, R⟩ := by
  simp [TM.halted, seekTableTM]

/-- `scan` 且读头是空白 ⇒ 一步 reject，带子不动。 -/
theorem step_scan_none (L R : List Γ) :
    seekTableTM.step ⟨.scan, L, none, R⟩ = ⟨.bad, L, none, R⟩ := by
  have hn := scan_not_halted L none R
  have hδ : seekTableTM.δ .scan none = (.bad, none, Dir.stay) := δ_scan_none
  simp [TM.step, TM.move, hn, hδ]

/-- `scan` 且读头是普通符号（非 `endSt`、非空白）⇒ 原样回写、右移一格。 -/
theorem step_scan_right_cons {s : V3Sym} (hs : s ≠ V3Sym.endSt) (L : List Γ)
    (c : Γ) (R : List Γ) :
    seekTableTM.step ⟨.scan, L, some s, c :: R⟩
      = ⟨.scan, some s :: L, c, R⟩ := by
  have hn := scan_not_halted L (some s) (c :: R)
  have hδ : seekTableTM.δ .scan (some s) = (.scan, some s, Dir.right) := δ_scan_right hs
  simp [TM.step, TM.move, hn, hδ]

/-- `scan` 且读头是 `endSt` ⇒ 原样回写、**跨过去**（右移一格）进 `past`。 -/
theorem step_scan_endSt_cons (L : List Γ) (c : Γ) (R : List Γ) :
    seekTableTM.step ⟨.scan, L, some V3Sym.endSt, c :: R⟩
      = ⟨.past, some V3Sym.endSt :: L, c, R⟩ := by
  have hn := scan_not_halted L (some V3Sym.endSt) (c :: R)
  have hδ : seekTableTM.δ .scan (some V3Sym.endSt)
      = (.past, some V3Sym.endSt, Dir.right) := δ_scan_endSt
  simp [TM.step, TM.move, hn, hδ]

/-- `endSt` 在带子最右端（右侧空白）时的跨步：读头落到空白，状态 `past`。 -/
theorem step_scan_endSt_nil (L : List Γ) :
    seekTableTM.step ⟨.scan, L, some V3Sym.endSt, []⟩
      = ⟨.past, some V3Sym.endSt :: L, none, []⟩ := by
  have hn := scan_not_halted L (some V3Sym.endSt) []
  have hδ : seekTableTM.δ .scan (some V3Sym.endSt)
      = (.past, some V3Sym.endSt, Dir.right) := δ_scan_endSt
  simp [TM.step, TM.move, hn, hδ]

/-- `past` ⇒ 一步进 accept，读头留在原地。 -/
theorem step_past (L : List Γ) (a : Γ) (R : List Γ) :
    seekTableTM.step ⟨.past, L, a, R⟩ = ⟨.done, L, a, R⟩ := by
  have hn := past_not_halted L a R
  have hδ : seekTableTM.δ .past a = (.done, a, Dir.stay) := δ_past a
  simp [TM.step, TM.move, hn, hδ]

/-! ## 3. 拒绝路径：撞空白 1 步 reject，带子不变 -/

theorem seekTable_reject (L R : List Γ) :
    (seekTableTM.run 1 ⟨.scan, L, none, R⟩).state = .bad ∧
    tapeΓ (seekTableTM.run 1 ⟨.scan, L, none, R⟩)
      = tapeΓ (⟨.scan, L, none, R⟩ : Cfg St Γ) := by
  refine ⟨?_, ?_⟩
  · rw [run_one, step_scan_none]
  · rw [run_one, step_scan_none]
    simp [tapeΓ]

/-! ## 4. 右扫成段：`ys.length + 1` 步踩上 `endSt` -/

/-- **扫到那一刻**：读头与 `endSt` 之间有 `ys`（都不含 `endSt` / 空白）时，
`ys.length + 1` 步后读头正压在 `endSt` 上，状态仍是 `scan`（还没认）。 -/
theorem seekTable_reach : ∀ (ys : List Γ) (b : Γ) (L M : List Γ),
    (∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none) →
    b ≠ some V3Sym.endSt → b ≠ none →
    seekTableTM.run (ys.length + 1) ⟨.scan, L, b, ys ++ some V3Sym.endSt :: M⟩
      = ⟨.scan, ys.reverse ++ b :: L, some V3Sym.endSt, M⟩
  | [], b, L, M, _, hb, hbn => by
    have hstep : seekTableTM.step ⟨.scan, L, b, ([] : List Γ) ++ some V3Sym.endSt :: M⟩
        = ⟨.scan, b :: L, some V3Sym.endSt, M⟩ := by
      cases b with
      | none => exact absurd rfl hbn
      | some s =>
        have hs : s ≠ V3Sym.endSt := fun h => hb (by rw [h])
        simpa using step_scan_right_cons (s := s) hs L (some V3Sym.endSt) M
    rw [show ([] : List Γ).length + 1 = 1 from rfl, run_one, hstep]
    simp
  | y :: ys', b, L, M, hys, hb, hbn => by
    have hy : y ≠ some V3Sym.endSt ∧ y ≠ none := hys y (List.mem_cons_self ..)
    have hys' : ∀ z ∈ ys', z ≠ some V3Sym.endSt ∧ z ≠ none :=
      fun z hz => hys z (List.mem_cons_of_mem _ hz)
    have hstep : seekTableTM.step ⟨.scan, L, b, (y :: ys') ++ some V3Sym.endSt :: M⟩
        = ⟨.scan, b :: L, y, ys' ++ some V3Sym.endSt :: M⟩ := by
      cases b with
      | none => exact absurd rfl hbn
      | some s =>
        have hs : s ≠ V3Sym.endSt := fun h => hb (by rw [h])
        simpa using step_scan_right_cons (s := s) hs L y (ys' ++ some V3Sym.endSt :: M)
    have hrec := seekTable_reach ys' y (b :: L) M hys' hy.1 hy.2
    have hlen : (y :: ys').length + 1 = 1 + (ys'.length + 1) := by
      simp only [List.length_cons]; omega
    rw [hlen, TM.run_add]
    simp only [run_one]
    rw [hstep, hrec]
    simp [List.reverse_cons, List.append_assoc]

/-- **精确落点**：`endSt` 右邻是 `c`（右带 `c :: M`）时，`ys.length + 3` 步后
accept，读头正压在 `c` 上，左右带逐字确定。 -/
theorem seekTable_run (ys : List Γ) (b : Γ) (L : List Γ) (c : Γ) (M : List Γ)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none)
    (hb : b ≠ some V3Sym.endSt) (hbn : b ≠ none) :
    seekTableTM.run (ys.length + 3)
        ⟨.scan, L, b, ys ++ some V3Sym.endSt :: c :: M⟩
      = ⟨.done, some V3Sym.endSt :: ys.reverse ++ b :: L, c, M⟩ := by
  have hreach := seekTable_reach ys b L (c :: M) hys hb hbn
  rw [show ys.length + 3 = (ys.length + 1) + 1 + 1 from by omega, TM.run_add,
    TM.run_add, hreach, run_one, run_one, step_scan_endSt_cons, step_past]
  simp [List.cons_append]

/-- **末端情形**：`endSt` 已是右带末符号时，读头落到空白仍 accept。
步数一样 `ys.length + 3`。 -/
theorem seekTable_run_blank (ys : List Γ) (b : Γ) (L : List Γ)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none)
    (hb : b ≠ some V3Sym.endSt) (hbn : b ≠ none) :
    seekTableTM.run (ys.length + 3) ⟨.scan, L, b, ys ++ [some V3Sym.endSt]⟩
      = ⟨.done, some V3Sym.endSt :: ys.reverse ++ b :: L, none, []⟩ := by
  have hreach := seekTable_reach ys b L [] hys hb hbn
  rw [show ys.length + 3 = (ys.length + 1) + 1 + 1 from by omega, TM.run_add,
    TM.run_add, hreach, run_one, run_one, step_scan_endSt_nil, step_past]
  simp [List.cons_append]

/-- **恰**：`ys.length + 1` 步时还没 accept（状态是 `scan`）。 -/
theorem seekTable_not_accept (ys : List Γ) (b : Γ) (L : List Γ) (c : Γ) (M : List Γ)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none)
    (hb : b ≠ some V3Sym.endSt) (hbn : b ≠ none) :
    (seekTableTM.run (ys.length + 1)
      ⟨.scan, L, b, ys ++ some V3Sym.endSt :: c :: M⟩).state ≠ .done := by
  rw [seekTable_reach ys b L (c :: M) hys hb hbn]
  simp

/-- **带子逐字不变**（接受路径）：`tapeΓ` 起点 = 终点。 -/
theorem seekTable_tape_eq (ys : List Γ) (b : Γ) (L : List Γ) (c : Γ) (M : List Γ)
    (hys : ∀ y ∈ ys, y ≠ some V3Sym.endSt ∧ y ≠ none)
    (hb : b ≠ some V3Sym.endSt) (hbn : b ≠ none) :
    tapeΓ (seekTableTM.run (ys.length + 3)
        ⟨.scan, L, b, ys ++ some V3Sym.endSt :: c :: M⟩)
      = tapeΓ (⟨.scan, L, b, ys ++ some V3Sym.endSt :: c :: M⟩ : Cfg St Γ) := by
  rw [seekTable_run ys b L c M hys hb hbn]
  simp [tapeΓ, List.reverse_cons, List.reverse_append, List.append_assoc]

/-- **步数上界**：`ys.length + 3 ≤ 带长 + 1`（够用的粗界）。 -/
theorem seekTable_steps_le (ys : List Γ) (b : Γ) (L : List Γ) (c : Γ) (M : List Γ) :
    ys.length + 3
      ≤ (tapeΓ (⟨.scan, L, b, ys ++ some V3Sym.endSt :: c :: M⟩ : Cfg St Γ)).length + 1 := by
  rw [tapeΓ_eq]
  simp only [List.length_append, List.length_reverse, List.length_cons]
  omega

/-! ## 5. 良形（`SeqTM.WF`） -/

theorem seekTable_wf : SeqTM.WF seekTableTM := by
  intro q a hq
  rcases hq with rfl | rfl
  · exact δ_done a
  · exact δ_bad a

/-! ## 6. 小测（`decide`，非 `native_decide`） -/

example : (seekTableTM.step ⟨.scan, [], none, []⟩).state = .bad := by decide

example : (seekTableTM.step ⟨.scan, [], some (.b 1), [some (.sep)]⟩).state = .scan := by
  decide

example : (seekTableTM.step ⟨.scan, [], some (.endSt), [some (.hd)]⟩).state = .past := by
  decide

example : (seekTableTM.step ⟨.past, [], some (.hd), []⟩).state = .done := by
  decide

example : (seekTableTM.step ⟨.done, [], some (.hd), []⟩).state = .done := by decide

/-- d = 1（`endSt` 就在读头右邻，`ys = []`）⇒ 恰 3 步（`d + 2`）accept，
读头停在 `endSt` 右邻的 `sep` 上。 -/
example :
    (seekTableTM.run 3 ⟨.scan, [], some (.b 0), [some (.endSt), some (.sep)]⟩).state
      = .done := by decide

example :
    seekTableTM.run 3 ⟨.scan, [], some (.b 0), [some (.endSt), some (.sep)]⟩
      = ⟨.done, [some (.endSt), some (.b 0)], some (.sep), []⟩ := by decide

/-- d = 3（`ys` 长 2）⇒ 5 步 accept，落点在尾巴首格 `hd`。 -/
example :
    seekTableTM.run 5
        ⟨.scan, [], some (.b 1), [some (.sep), some (.hd), some (.endSt), some (.hd), some (.sep)]⟩
      = ⟨.done, [some (.endSt), some (.hd), some (.sep), some (.b 1)],
          some (.hd), [some (.sep)]⟩ := by decide

end SeekTableV3TM
end PvsNP

#print axioms PvsNP.SeekTableV3TM.seekTable_run
#print axioms PvsNP.SeekTableV3TM.seekTable_run_blank
#print axioms PvsNP.SeekTableV3TM.seekTable_reject
#print axioms PvsNP.SeekTableV3TM.seekTable_tape_eq
#print axioms PvsNP.SeekTableV3TM.seekTable_steps_le
#print axioms PvsNP.SeekTableV3TM.seekTable_wf
