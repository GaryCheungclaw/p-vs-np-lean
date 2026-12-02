import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L7n · V3 上的右挪头机 `shiftRightV3TM`

交接卡：`CARD_L7n_V3右挪头.md`。依赖 `TapeV3`（布局 v3、`cell` / `cells` / `encodeV3`、
纯函数 `shiftRightV3`）与 `SeqTM`（`TM` 模型、`SeqTM.WF`）。

## 做法（照抄左移的逐格互换，方向相反）

右移 = 把窗口 `hd · cell` 左旋一格：`[hd b₀ … b_{k-1} sep] ↦ [b₀ … b_{k-1} sep hd]`。
同样**不缓冲整格**：反复做「`hd` 与右邻一格相邻换位」，每次只带 1 枚符号
（位 0 / 位 1 / sep），状态与 `k` 无关：

```
go      读 start 后右扫
scan    右扫到 hd（遇空白拒绝）
at1     右移一格（到 hd 右邻）
probe1  首次换位：读右邻（位 0 / 位 1 / sep），写 hd 并带走该符号
give c  把随身带的符号写回旧 hd 槽；c = sep ⇒ done（整格换完），否则 ⇒ at2
at2     右移一格（到新的 hd）
probe2  再右移一格（到待换符号）
probe3  读待换符号：位 0 / 位 1 / sep ⇒ 换位并带走；其余 ⇒ reject
done / bad  停机自环
```

`cell = b₀ … b_{k-1} sep`，故「一直换到 sep 为止」恰好把 `hd` 推过一整格；
换完 sep 即完成，无需知道 `k`。

## 步数

`|L|*(k+1) + 4k + 5`（`|L|*(k+1)` = `hd` 左侧整格符号数；整格共 `k+1` 枚，
首枚 2 步、其余各 4 步）。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace ShiftRightV3TM

open PvsNP.TapeV3

set_option autoImplicit false

/-- 机器字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 随身携带的符号（只可能是位 0 / 位 1 / 界）。 -/
inductive Car : Type
  | z
  | o
  | s
  deriving DecidableEq, Repr

/-- 携带符号写回带子时的形态。 -/
def carΓ : Car → Γ
  | .z => some (.b 0)
  | .o => some (.b 1)
  | .s => some V3Sym.sep

/-- 机器状态（10 枚，与 `k` 无关）。 -/
inductive St : Type
  | go
  | scan
  | at1
  | probe1
  | give (c : Car)
  | at2
  | probe2
  | probe3
  | done
  | bad
  deriving DecidableEq, Repr

/-- 转移函数（右移：`hd` 逐枚与右邻符号换位，越过 sep 即完成整格）。 -/
def δ : St → Γ → St × Γ × Dir
  | .go, a => match a with
      | some .start => (.scan, a, .right)
      | _ => (.bad, a, .stay)
  | .scan, a => match a with
      | some .hd => (.at1, a, .stay)
      | none => (.bad, a, .stay)
      | some _ => (.scan, a, .right)
  | .at1, a => (.probe1, a, .right)
  | .probe1, a => match a with
      | some (.b 0) => (.give .z, some .hd, .left)
      | some (.b 1) => (.give .o, some .hd, .left)
      | some .sep => (.give .s, some .hd, .left)
      | _ => (.bad, a, .stay)
  | .give .z, _ => (.at2, carΓ .z, .stay)
  | .give .o, _ => (.at2, carΓ .o, .stay)
  | .give .s, _ => (.done, carΓ .s, .stay)
  | .at2, a => (.probe2, a, .right)
  | .probe2, a => (.probe3, a, .right)
  | .probe3, a => match a with
      | some (.b 0) => (.give .z, some .hd, .left)
      | some (.b 1) => (.give .o, some .hd, .left)
      | some .sep => (.give .s, some .hd, .left)
      | _ => (.bad, a, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- 不带参数的核心机（`δ` 与 `k` 无关）。 -/
def tm : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δ

/-- 右挪头机：`k` 只用于规格（`δ` 不需要它）。 -/
def shiftRightV3TM (_k : ℕ) : TM St Γ := tm

/-! ## 1. 带子小工具 -/

/-- 符号列表提升进 `Option`。 -/
def emb (l : List V3Sym) : List Γ := l.map some

@[simp] theorem emb_nil : emb ([] : List V3Sym) = [] := rfl
@[simp] theorem emb_cons (a : V3Sym) (t : List V3Sym) : emb (a :: t) = some a :: emb t := rfl
@[simp] theorem emb_append (l m : List V3Sym) : emb (l ++ m) = emb l ++ emb m := by
  simp [emb]

/-- 从「第一格就是 `l` 的第一枚符号」起跑。 -/
def mkCfg (q : St) (l : List V3Sym) : Cfg St Γ :=
  match l with
  | [] => ⟨q, [], none, []⟩
  | a :: t => ⟨q, [], some a, emb t⟩

@[simp] theorem mkCfg_cons (q : St) (a : V3Sym) (t : List V3Sym) :
    mkCfg q (a :: t) = ⟨q, [], some a, emb t⟩ := rfl

/-- 整条带子（左带反序 + 读头格 + 右带）。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeΓ_eq {Q : Type} (q : Q) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeΓ (⟨q, L, a, R⟩ : Cfg Q Γ) = L.reverse ++ a :: R := rfl

@[simp] theorem run_one (c : Cfg St Γ) : tm.run 1 c = tm.step c := rfl

/-! ## 2. 单步化简 -/

theorem step_go_start (L : List Γ) (b : Γ) (R : List Γ) :
    tm.step ⟨.go, L, some .start, b :: R⟩ = ⟨.scan, some .start :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_go_bad (L : List Γ) (a : Γ) (R : List Γ) (ha : a ≠ some V3Sym.start) :
    tm.step ⟨.go, L, a, R⟩ = ⟨.bad, L, a, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_scan_more (L : List Γ) (s : V3Sym) (b : Γ) (R : List Γ) (hs : s ≠ .hd) :
    tm.step ⟨.scan, L, some s, b :: R⟩ = ⟨.scan, some s :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_scan_hd (L : List Γ) (R : List Γ) :
    tm.step ⟨.scan, L, some .hd, R⟩ = ⟨.at1, L, some .hd, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_scan_blank (L : List Γ) (R : List Γ) :
    tm.step ⟨.scan, L, none, R⟩ = ⟨.bad, L, none, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

/-- `at1` 右移一格。 -/
theorem step_at1_right (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.at1, L, a, R⟩ = ⟨.probe1, a :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b r => simp [tm, δ, TM.step, TM.halted, TM.move]

/-- `probe1` 读位 0：写 `hd` 并左移（`R` 任意）。 -/
theorem step_probe1_bit0 (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe1, L, some (.b 0), R⟩
      = ⟨.give .z, L.tail, L.headD none, some .hd :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe1_bit1 (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe1, L, some (.b 1), R⟩
      = ⟨.give .o, L.tail, L.headD none, some .hd :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe1_sep (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe1, L, some .sep, R⟩
      = ⟨.give .s, L.tail, L.headD none, some .hd :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe1_endCfg (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe1, L, some .endCfg, R⟩ = ⟨.bad, L, some .endCfg, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_give_z (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.give .z, L, a, R⟩ = ⟨.at2, L, some (.b 0), R⟩ := by
  simp [tm, δ, TM.step, TM.halted, carΓ]

theorem step_give_o (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.give .o, L, a, R⟩ = ⟨.at2, L, some (.b 1), R⟩ := by
  simp [tm, δ, TM.step, TM.halted, carΓ]

theorem step_give_s (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.give .s, L, a, R⟩ = ⟨.done, L, some V3Sym.sep, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, carΓ]

theorem step_at2_right (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.at2, L, a, R⟩ = ⟨.probe2, a :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b r => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe2_right (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.probe2, L, a, R⟩ = ⟨.probe3, a :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b r => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_bit0 (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some (.b 0), R⟩
      = ⟨.give .z, L.tail, L.headD none, some .hd :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_bit1 (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some (.b 1), R⟩
      = ⟨.give .o, L.tail, L.headD none, some .hd :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_sep (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some .sep, R⟩
      = ⟨.give .s, L.tail, L.headD none, some .hd :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_endCfg (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some .endCfg, R⟩ = ⟨.bad, L, some .endCfg, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

/-- `at1` 右移一格（右邻已知非空）。 -/
theorem step_at1_right_cons (L : List Γ) (a b : Γ) (R : List Γ) :
    tm.step ⟨.at1, L, a, b :: R⟩ = ⟨.probe1, a :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

/-- `probe1` + `give` 两步（位 0）。 -/
theorem run_probe1_bit0 (l : Γ) (L R : List Γ) :
    tm.run 2 ⟨.probe1, l :: L, some (.b 0), R⟩ = ⟨.at2, L, some (.b 0), some .hd :: R⟩ := by
  have ha : tm.run 1 ⟨.probe1, l :: L, some (.b 0), R⟩
      = ⟨.give .z, L, l, some .hd :: R⟩ := by
    rw [run_one, step_probe1_bit0]
    simp only [List.tail_cons, List.headD_cons]
  have hb : tm.run 1 ⟨.give .z, L, l, some .hd :: R⟩
      = ⟨.at2, L, some (.b 0), some .hd :: R⟩ := by rw [run_one, step_give_z]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, ha, hb]

/-- `probe1` + `give` 两步（位 1）。 -/
theorem run_probe1_bit1 (l : Γ) (L R : List Γ) :
    tm.run 2 ⟨.probe1, l :: L, some (.b 1), R⟩ = ⟨.at2, L, some (.b 1), some .hd :: R⟩ := by
  have ha : tm.run 1 ⟨.probe1, l :: L, some (.b 1), R⟩
      = ⟨.give .o, L, l, some .hd :: R⟩ := by
    rw [run_one, step_probe1_bit1]
    simp only [List.tail_cons, List.headD_cons]
  have hb : tm.run 1 ⟨.give .o, L, l, some .hd :: R⟩
      = ⟨.at2, L, some (.b 1), some .hd :: R⟩ := by rw [run_one, step_give_o]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, ha, hb]

/-- `probe1` + `give` 两步（sep ⇒ 整格换完，进 `done`）。 -/
theorem run_probe1_sep (l : Γ) (L R : List Γ) :
    tm.run 2 ⟨.probe1, l :: L, some .sep, R⟩ = ⟨.done, L, some .sep, some .hd :: R⟩ := by
  have ha : tm.run 1 ⟨.probe1, l :: L, some .sep, R⟩
      = ⟨.give .s, L, l, some .hd :: R⟩ := by
    rw [run_one, step_probe1_sep]
    simp only [List.tail_cons, List.headD_cons]
  have hb : tm.run 1 ⟨.give .s, L, l, some .hd :: R⟩
      = ⟨.done, L, some .sep, some .hd :: R⟩ := by rw [run_one, step_give_s]
  rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, ha, hb]

/-! ## 3. 良形（`SeqTM.WF`） -/

theorem shiftRightV3TM_wf (_k : ℕ) : SeqTM.WF (shiftRightV3TM _k) := by
  intro q a hq
  rcases hq with rfl | rfl
  · rfl
  · rfl

/-! ## 4. 长阶段整段运行（右扫 / 逐枚换位） -/

/-- 「一串位」：每个元素都是 `b 0` 或 `b 1`。 -/
def AllBits (l : List V3Sym) : Prop := ∀ s ∈ l, s = .b 0 ∨ s = .b 1

/-- 右扫：`scan` 态越过一串非 `hd` 符号，停在 `hd` 上。 -/
theorem scan_run : ∀ (W : List V3Sym) (w : V3Sym) (L : List Γ) (i : Γ) (R : List Γ),
    (∀ s ∈ w :: W, s ≠ .hd) →
    tm.run (W.length + 1) ⟨.scan, L, some w, emb W ++ i :: R⟩
      = ⟨.scan, (emb (w :: W)).reverse ++ L, i, R⟩
  | [], w, L, i, R, h0 => by
      have hw : w ≠ .hd := h0 w (by simp)
      rw [show ([] : List V3Sym).length + 1 = 1 from rfl, run_one]
      simp only [emb_nil, List.nil_append]
      rw [step_scan_more L w i R hw]
      simp [emb]
  | w' :: W, w, L, i, R, h => by
      have hw : w ≠ .hd := h w (by simp)
      have h' : ∀ s ∈ w' :: W, s ≠ .hd := fun s hs => h s (by simp [hs])
      rw [show (w' :: W).length + 1 = 1 + (W.length + 1) from by
        simp only [List.length_cons]; omega]
      rw [TM.run_add, run_one]
      simp only [emb_cons, List.cons_append]
      rw [step_scan_more L w (some w') (emb W ++ i :: R) hw]
      rw [scan_run W w' (some w :: L) i R h']
      exact congrArg (fun l => (⟨.scan, l, i, R⟩ : Cfg St Γ)) (by simp [List.reverse_cons])

/-- `go` + 右扫：从带首一路右扫到 `hd`。 -/
theorem go_scan (P : List V3Sym) (K : List Γ) (hP : ∀ s ∈ P, s ≠ .hd) :
    tm.run (P.length + 1) ⟨.go, [], some .start, emb P ++ some .hd :: K⟩
      = ⟨.scan, emb P.reverse ++ [some .start], some .hd, K⟩ := by
  cases P with
  | nil => simp [run_one, step_go_start]
  | cons w W =>
      have hw : w ≠ .hd := hP w (by simp)
      have h' : ∀ s ∈ w :: W, s ≠ .hd := hP
      rw [show (w :: W).length + 1 = 1 + (W.length + 1) from by
        simp only [List.length_cons]; omega]
      rw [TM.run_add, run_one]
      simp only [emb_cons, List.cons_append]
      rw [step_go_start [] (some w) (emb W ++ some .hd :: K)]
      rw [scan_run W w [some .start] (some .hd) K h']
      simp [emb]

/-- 一次「`hd` 与右邻位 0」换位（4 步）。 -/
theorem swapR_bit0 (L : List Γ) (x : Γ) (R : List Γ) :
    tm.run 4 ⟨.at2, L, x, some .hd :: some (.b 0) :: R⟩
      = ⟨.at2, x :: L, some (.b 0), some .hd :: R⟩ := by
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_at2_right]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe2_right]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe3_bit0, step_give_z]
  rfl

/-- 一次「`hd` 与右邻位 1」换位（4 步）。 -/
theorem swapR_bit1 (L : List Γ) (x : Γ) (R : List Γ) :
    tm.run 4 ⟨.at2, L, x, some .hd :: some (.b 1) :: R⟩
      = ⟨.at2, x :: L, some (.b 1), some .hd :: R⟩ := by
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_at2_right]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe2_right]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe3_bit1, step_give_o]
  rfl

/-- 换完整格：`4 * |B| + 4` 步后进 `done`，`hd` 已在 `B ++ [sep]` 右边。 -/
theorem swapR_rest : ∀ (B : List V3Sym) (acc : List Γ) (x e : Γ) (E : List Γ),
    AllBits B →
    tm.run (4 * B.length + 4) ⟨.at2, acc, x, some .hd :: (emb B ++ some .sep :: e :: E)⟩
      = ⟨.done, emb B.reverse ++ (x :: acc), some .sep, some .hd :: e :: E⟩
  | [], acc, x, e, E, _ => by
      rw [show 4 * ([] : List V3Sym).length + 4 = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
      simp only [run_one, emb_nil, List.nil_append]
      rw [step_at2_right]
      try simp only [List.tail_cons, List.headD_cons]
      rw [TM.run_add]
      simp only [run_one]
      rw [step_probe2_right]
      try simp only [List.tail_cons, List.headD_cons]
      rw [TM.run_add]
      simp only [run_one]
      rw [step_probe3_sep, step_give_s]
      rfl
  | b :: B', acc, x, e, E, h => by
      have hb : b = .b 0 ∨ b = .b 1 := h b (by simp)
      have h' : AllBits B' := fun s hs => h s (by simp [hs])
      rw [show 4 * (b :: B').length + 4 = 4 + (4 * B'.length + 4) from by
        simp only [List.length_cons]; ring]
      rw [TM.run_add]
      simp only [emb_cons, List.cons_append]
      rcases hb with rfl | rfl
      · rw [swapR_bit0 acc x (emb B' ++ some .sep :: e :: E)]
        exact (swapR_rest B' (x :: acc) (some (.b 0)) e E h').trans
          (by simp [emb, List.reverse_cons, List.append_assoc])
      · rw [swapR_bit1 acc x (emb B' ++ some .sep :: e :: E)]
        exact (swapR_rest B' (x :: acc) (some (.b 1)) e E h').trans
          (by simp [emb, List.reverse_cons, List.append_assoc])

/-! ## 5. 右移整机（`start · P · hd · B · sep · E` → `start · P · B · sep · hd · E`） -/

/-- **右移核心**：`start · P · hd · (B ++ sep) · E` →（`|P| + 4k + 5` 步，`|B| = k`）→
`start · P · (B ++ sep) · hd · E`，进 `accept`。 -/
theorem right_run (P B : List V3Sym) (E : List Γ)
    (hB : AllBits B) (hE : E ≠ [])
    (hne : ∀ s ∈ P, s ≠ .hd) :
    (tm.run (P.length + 4 * B.length + 5)
        ⟨.go, [], some .start, emb P ++ some .hd :: (emb (B ++ [V3Sym.sep]) ++ E)⟩).state = .done ∧
    tapeΓ (tm.run (P.length + 4 * B.length + 5)
        ⟨.go, [], some .start, emb P ++ some .hd :: (emb (B ++ [V3Sym.sep]) ++ E)⟩)
      = some .start :: (emb P ++ emb (B ++ [V3Sym.sep]) ++ some .hd :: E) := by
  obtain ⟨e, E', rfl⟩ := List.exists_cons_of_ne_nil hE
  have h1 : tm.run (P.length + 1)
      ⟨.go, [], some .start, emb P ++ some .hd :: (emb (B ++ [V3Sym.sep]) ++ e :: E')⟩
      = ⟨.scan, emb P.reverse ++ [some .start], some .hd,
          emb (B ++ [V3Sym.sep]) ++ e :: E'⟩ :=
    go_scan P (emb (B ++ [V3Sym.sep]) ++ e :: E') hne
  cases B with
  | nil =>
      have h2 : tm.run 1 ⟨.scan, emb P.reverse ++ [some .start], some .hd,
            emb ([] ++ [V3Sym.sep]) ++ e :: E'⟩
          = ⟨.at1, emb P.reverse ++ [some .start], some .hd,
              emb ([] ++ [V3Sym.sep]) ++ e :: E'⟩ := by
        rw [run_one, step_scan_hd]
      have h3 : tm.run 1 ⟨.at1, emb P.reverse ++ [some .start], some .hd,
            emb ([] ++ [V3Sym.sep]) ++ e :: E'⟩
          = ⟨.probe1, some .hd :: (emb P.reverse ++ [some .start]), some .sep, e :: E'⟩ := by
        rw [run_one]
        rw [show emb ([] ++ [V3Sym.sep]) ++ e :: E' = some V3Sym.sep :: (e :: E') from by simp [emb]]
        rw [step_at1_right_cons]
      have h4 : tm.run 2 ⟨.probe1, some .hd :: (emb P.reverse ++ [some .start]),
            some .sep, e :: E'⟩
          = ⟨.done, emb P.reverse ++ [some .start], some .sep, some .hd :: e :: E'⟩ :=
        run_probe1_sep (some V3Sym.hd) (emb P.reverse ++ [some .start]) (e :: E')
      have hN : P.length + 4 * ([] : List V3Sym).length + 5
          = (P.length + 1) + (1 + (1 + 2)) := by simp
      rw [hN, TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
      refine ⟨rfl, ?_⟩
      simp [emb, List.reverse_append, List.reverse_reverse, List.map_reverse]
  | cons b B' =>
      have hb : b = .b 0 ∨ b = .b 1 := hB b (by simp)
      have hB' : AllBits B' := fun s hs => hB s (by simp [hs])
      have h2 : tm.run 1 ⟨.scan, emb P.reverse ++ [some .start], some .hd,
            emb ((b :: B') ++ [V3Sym.sep]) ++ e :: E'⟩
          = ⟨.at1, emb P.reverse ++ [some .start], some .hd,
              emb ((b :: B') ++ [V3Sym.sep]) ++ e :: E'⟩ := by
        rw [run_one, step_scan_hd]
      have h3 : tm.run 1 ⟨.at1, emb P.reverse ++ [some .start], some .hd,
            emb ((b :: B') ++ [V3Sym.sep]) ++ e :: E'⟩
          = ⟨.probe1, some .hd :: (emb P.reverse ++ [some .start]), some b,
              emb (B' ++ [V3Sym.sep]) ++ e :: E'⟩ := by
        rw [run_one]
        rw [show emb ((b :: B') ++ [V3Sym.sep]) ++ e :: E'
            = some b :: (emb (B' ++ [V3Sym.sep]) ++ e :: E') from by simp [emb, List.cons_append]]
        rw [step_at1_right_cons]
      have h4 : tm.run 2 ⟨.probe1, some .hd :: (emb P.reverse ++ [some .start]), some b,
            emb (B' ++ [V3Sym.sep]) ++ e :: E'⟩
          = ⟨.at2, emb P.reverse ++ [some .start], some b,
              some .hd :: (emb (B' ++ [V3Sym.sep]) ++ e :: E')⟩ := by
        rcases hb with rfl | rfl
        · exact run_probe1_bit0 (some V3Sym.hd) (emb P.reverse ++ [some .start])
            (emb (B' ++ [V3Sym.sep]) ++ e :: E')
        · exact run_probe1_bit1 (some V3Sym.hd) (emb P.reverse ++ [some .start])
            (emb (B' ++ [V3Sym.sep]) ++ e :: E')
      have h5 := swapR_rest B' (emb P.reverse ++ [some .start]) (some b) e E' hB'
      have hN : P.length + 4 * (b :: B').length + 5
          = (P.length + 1) + (1 + (1 + (2 + (4 * B'.length + 4)))) := by
        simp only [List.length_cons]; ring
      rw [hN, TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4]
      rw [show emb (B' ++ [V3Sym.sep]) ++ e :: E' = emb B' ++ some V3Sym.sep :: e :: E'
        from by simp [emb, List.cons_append, List.append_assoc]]
      rw [h5]
      refine ⟨rfl, ?_⟩
      simp [emb, List.reverse_append, List.reverse_reverse, List.map_reverse, List.reverse_cons,
        List.append_assoc]

/-! ## 6. `bits` 的位性 / 格串良形 -/

theorem allBits_bits (k n : ℕ) : AllBits ((bits k n).map V3Sym.b) := by
  intro s hs
  rw [List.mem_map] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  rw [bits, List.mem_map] at hv
  obtain ⟨j, -, hvj⟩ := hv
  rw [← hvj]
  have hlt : n / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : n / 2 ^ j % 2 = 0 ∨ n / 2 ^ j % 2 = 1 := by omega
  rcases h2 with h2 | h2 <;> rw [h2] <;> simp

/-- `cells` 里没有 `hd`。 -/
theorem cells_no_hd' (k : ℕ) (vs : List ℕ) : ∀ s ∈ cells k vs, s ≠ V3Sym.hd :=
  PvsNP.TapeV3.cells_no_hd k vs

/-! ## 7. 主定理：真机器 = 纯函数 `shiftRightV3` -/

set_option maxHeartbeats 1200000 in
/-- **右移**：`encodeV3 ⟨L, h, y::R, s⟩` 起跑，`|L|*(k+1) + 4k + 5` 步后进 `accept`，
带面 = `encodeV3 ⟨h::L, y, R, s⟩`（恰是 `shiftRightV3` 的语义）。 -/
theorem shiftRightV3TM_run (k : ℕ) (L R : List ℕ) (h y s : ℕ) :
    ((shiftRightV3TM k).run (L.length * (k + 1) + 4 * k + 5)
        (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩))).state = .done ∧
    tapeΓ ((shiftRightV3TM k).run (L.length * (k + 1) + 4 * k + 5)
        (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩)))
      = emb (encodeV3 k ⟨h :: L, y, R, s⟩) := by
  simp only [shiftRightV3TM]
  have hne : ∀ t ∈ cells k L.reverse, t ≠ V3Sym.hd := cells_no_hd' k L.reverse
  have hE : emb (cells k (y :: R) ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))) ≠ [] := by
    simp [emb]
  have hmain := right_run (cells k L.reverse) ((bits k h).map V3Sym.b)
    (emb (cells k (y :: R) ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))))
    (allBits_bits k h) hE hne
  have hcfg : mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩)
      = ⟨.go, [], some .start,
          emb (cells k L.reverse) ++ some .hd :: (emb ((bits k h).map V3Sym.b ++ [V3Sym.sep]) ++
            emb (cells k (y :: R) ++ (V3Sym.endCfg :: (cell k s ++ [V3Sym.endSt]))))⟩ := by
    rw [encodeV3_mk, mkCfg_cons]
    simp only [emb_cons, emb_append, emb_nil, cell_eq, List.cons_append, List.nil_append,
      List.append_assoc]
  have hlen : (cells k L.reverse).length + 4 * (((bits k h).map V3Sym.b)).length + 5
      = L.length * (k + 1) + 4 * k + 5 := by
    simp only [List.length_map, cells_length, bits_length, List.length_reverse]
  rw [hcfg, ← hlen]
  obtain ⟨hst, htape⟩ := hmain
  refine ⟨hst, ?_⟩
  rw [htape, encodeV3_mk]
  simp only [emb_cons, emb_append, emb_nil, cells_append, cells_cons, cells_nil, cell_eq,
    List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- **格数不变**：带面总长不变 ⇒ `SeqTM.cells` 不变。 -/
theorem shiftRightV3TM_cells_eq (k : ℕ) (L R : List ℕ) (h y s : ℕ) :
    SeqTM.cells ((shiftRightV3TM k).run (L.length * (k + 1) + 4 * k + 5)
        (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩)))
      = SeqTM.cells (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩)) := by
  have hcell : ∀ c : Cfg St Γ, SeqTM.cells c + 1 = (tapeΓ c).length := by
    intro c; simp [SeqTM.cells, tapeΓ]; omega
  have hr := (shiftRightV3TM_run k L R h y s).2
  have htape0 : tapeΓ (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩))
      = emb (encodeV3 k ⟨L, h, y :: R, s⟩) := by
    rw [encodeV3_mk, mkCfg_cons]
    simp [emb]
  have hlen : (tapeΓ ((shiftRightV3TM k).run (L.length * (k + 1) + 4 * k + 5)
        (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩)))).length
      = (tapeΓ (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩))).length := by
    rw [hr, htape0]
    simp only [emb, List.length_map, encodeV3_length, List.length_cons]
    ring
  have h1 := hcell ((shiftRightV3TM k).run (L.length * (k + 1) + 4 * k + 5)
    (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩)))
  have h2 := hcell (mkCfg .go (encodeV3 k ⟨L, h, y :: R, s⟩))
  omega

/-- **右邻是 `endCfg`（无右格）⇒ reject**：4 步进 `reject`，带面逐字不变。 -/
theorem shiftRightV3TM_reject (k : ℕ) (E : List Γ) :
    ((shiftRightV3TM k).run 4
        ⟨.go, [], some .start, some .hd :: some .endCfg :: E⟩).state = .bad ∧
    tapeΓ ((shiftRightV3TM k).run 4
        ⟨.go, [], some .start, some .hd :: some .endCfg :: E⟩)
      = tapeΓ (⟨.go, [], some .start, some .hd :: some .endCfg :: E⟩ : Cfg St Γ) := by
  simp only [shiftRightV3TM]
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_go_start]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_scan_hd]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_at1_right]
  simp only [List.headD_cons, List.tail_cons]
  rw [step_probe1_endCfg]
  refine ⟨rfl, ?_⟩
  simp [tapeΓ]

/-! ## 8. 端到端小测（k = 1，`decide`） -/

/-- 小测：k=1 成功路径 9 步进 `accept`（`|P|=0`，`4k+5 = 9`）。 -/
example : ((shiftRightV3TM 1).run 9
      ⟨.go, [], some .start,
        [some .hd, some (.b 0), some .sep, some (.b 1), some .sep, some .endCfg,
          some (.b 0), some .endSt]⟩).state = .done := by
  decide

/-- 小测：带面恰是「`hd` 与右邻整格互换」。 -/
example : tapeΓ ((shiftRightV3TM 1).run 9
      ⟨.go, [], some .start,
        [some .hd, some (.b 0), some .sep, some (.b 1), some .sep, some .endCfg,
          some (.b 0), some .endSt]⟩)
    = [some V3Sym.start, some (.b 0), some .sep, some .hd, some (.b 1), some .sep,
        some .endCfg, some (.b 0), some .endSt] := by
  decide

/-- 小测：右邻是 `endCfg` ⇒ `reject`。 -/
example : ((shiftRightV3TM 1).run 4
      ⟨.go, [], some .start, some .hd :: [some .endCfg, some (.b 0), some .sep]⟩).state
    = .bad := by
  decide

/-- 小测：`probe1` 见 `start` ⇒ `bad`（非合法右邻）。 -/
example : ((shiftRightV3TM 1).step ⟨.probe1, [], some V3Sym.start, []⟩).state = .bad := by
  decide

/-- 小测（`decide`）：k=1 的机器带面 = 纯函数 `shiftRightV3` 的结果。 -/
example :
    tapeΓ ((shiftRightV3TM 1).run 11
        (mkCfg .go (encodeV3 1 ⟨[1], 0, [0], 0⟩)))
      = emb (encodeV3 1 ⟨[0, 1], 0, [], 0⟩) := by decide

/-- 小测（`decide`）：与纯函数逐字对齐。 -/
example : shiftRightV3 1 (encodeV3 1 ⟨[1], 0, [0], 0⟩) =
    some (encodeV3 1 ⟨[0, 1], 0, [], 0⟩) := by decide

end ShiftRightV3TM
end PvsNP

#print axioms PvsNP.ShiftRightV3TM.shiftRightV3TM_wf
#print axioms PvsNP.ShiftRightV3TM.shiftRightV3TM_run
#print axioms PvsNP.ShiftRightV3TM.shiftRightV3TM_cells_eq
#print axioms PvsNP.ShiftRightV3TM.shiftRightV3TM_reject
