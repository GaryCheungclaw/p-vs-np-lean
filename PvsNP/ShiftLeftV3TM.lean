import PvsNP.TapeV3
import PvsNP.SeqTM

/-!
# L7g · V3 上的左挪头机 `shiftLeftV3TM`

交接卡：`CARD_L7g_V3左挪头.md`。依赖 `TapeV3`（布局 v3、`cell` / `cells` / `encodeV3`、
纯函数 `shiftLeftV3`）与 `SeqTM`（`TM` 模型、`SeqTM.WF`）。

## 状态编码（无缓冲整格，也不必缓冲位串）

左移 = 把窗口 `[cell] hd` 右旋一格：`[b₀ … b_{k-1} sep hd] ↦ [hd b₀ … b_{k-1} sep]`。
不用把整格塞进状态：**反复做「`hd` 与左邻一格相邻换位」**，每次换位只带 1 枚符号
（位 0 / 位 1 / sep），故状态只需 10 枚：

```
go      读 start 后右扫
scan    右扫到 hd（遇空白拒绝）
at1     首次换位（和 sep 换）：左移
probe1  看 hd 左邻：sep ⇒ 换；start ⇒ reject（无左邻）；其余 ⇒ reject
at2     后续换位：左移（无条件，忽略当前符号）→ probe2
probe2  再左移一格（这一步不写）
probe3  看 hd 左邻：位 ⇒ 写 hd 并带该位；sep/start ⇒ hd 已到位，accept；其余 reject
give c  把随身带的符号（z/o/s）写回旧 hd 槽
done / bad  停机自环
```

状态数 10，与 `k` 无关（卡里 `Fin (2*(k+1)+4)` 的预算用不满）。

## 步数

`|pre| + 4k + 8`（`|pre|` = `hd` 左侧符号数；占位符位序：`hd` 左邻整格是
`b₀ … b_{k-1} sep`，低位在前）。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

namespace PvsNP
namespace ShiftLeftV3TM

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

/-- 机器状态（9 枚，与 `k` 无关）。 -/
inductive St : Type
  | go
  | scan
  | at1
  | probe1
  | at2
  | probe2
  | probe3
  | give (c : Car)
  | done
  | bad
  deriving DecidableEq, Repr

/-- 转移函数。 -/
def δ : St → Γ → St × Γ × Dir
  | .go, a => match a with
      | some .start => (.scan, a, .right)
      | _ => (.bad, a, .stay)
  | .scan, a => match a with
      | some .hd => (.at1, a, .stay)
      | none => (.bad, a, .stay)
      | some _ => (.scan, a, .right)
  | .at1, a => (.probe1, a, .left)
  | .probe1, a => match a with
      | some .sep => (.give .s, some .hd, .right)
      | _ => (.bad, a, .stay)
  | .at2, a => (.probe2, a, .left)
  | .probe2, a => (.probe3, a, .left)
  | .probe3, a => match a with
      | some (.b 0) => (.give .z, some .hd, .right)
      | some (.b 1) => (.give .o, some .hd, .right)
      | some .sep => (.done, a, .stay)
      | some .start => (.done, a, .stay)
      | _ => (.bad, a, .stay)
  | .give c, _ => (.at2, carΓ c, .stay)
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

/-- 左挪头机：`k` 只用于规格（`δ` 不需要它）。 -/
def shiftLeftV3TM (_k : ℕ) : TM St Γ := tm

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

@[simp] theorem move_left_cons (s : St) (b : Γ) (l : List Γ) (a : Γ) (r : List Γ) :
    tm.move s (b :: l) a r Dir.left = ⟨s, l, b, a :: r⟩ := rfl

theorem step_go_start (L : List Γ) (b : Γ) (R : List Γ) :
    tm.step ⟨.go, L, some .start, b :: R⟩
      = ⟨.scan, some .start :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_go_bad (L : List Γ) (a : Γ) (R : List Γ) (ha : a ≠ some V3Sym.start) :
    tm.step ⟨.go, L, a, R⟩ = ⟨.bad, L, a, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_scan_more (L : List Γ) (s : V3Sym) (b : Γ) (R : List Γ)
    (hs : s ≠ .hd) :
    tm.step ⟨.scan, L, some s, b :: R⟩
      = ⟨.scan, some s :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_scan_hd (L : List Γ) (R : List Γ) :
    tm.step ⟨.scan, L, some .hd, R⟩ = ⟨.at1, L, some .hd, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_scan_blank (L : List Γ) (R : List Γ) :
    tm.step ⟨.scan, L, none, R⟩ = ⟨.bad, L, none, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_at1 (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.at1, L, a, R⟩ = ⟨.probe1, L.tail, L.headD none, a :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe1_sep (L : List Γ) (b : Γ) (R : List Γ) :
    tm.step ⟨.probe1, L, some .sep, b :: R⟩
      = ⟨.give .s, some .hd :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe1_bad (L : List Γ) (a : Γ) (R : List Γ) (ha : a ≠ some V3Sym.sep) :
    tm.step ⟨.probe1, L, a, R⟩ = ⟨.bad, L, a, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_give (c : Car) (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.give c, L, a, R⟩ = ⟨.at2, L, carΓ c, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_at2 (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.at2, L, a, R⟩ = ⟨.probe2, L.tail, L.headD none, a :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe2 (L : List Γ) (a : Γ) (R : List Γ) :
    tm.step ⟨.probe2, L, a, R⟩ = ⟨.probe3, L.tail, L.headD none, a :: R⟩ := by
  cases L with
  | nil => simp [tm, δ, TM.step, TM.halted, TM.move]
  | cons b l => simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_bit0 (L : List Γ) (b : Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some (.b 0), b :: R⟩
      = ⟨.give .z, some .hd :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_bit1 (L : List Γ) (b : Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some (.b 1), b :: R⟩
      = ⟨.give .o, some .hd :: L, b, R⟩ := by
  simp [tm, δ, TM.step, TM.halted, TM.move]

theorem step_probe3_sep (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some .sep, R⟩
      = ⟨.done, L, some .sep, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

theorem step_probe3_start (L : List Γ) (R : List Γ) :
    tm.step ⟨.probe3, L, some .start, R⟩
      = ⟨.done, L, some .start, R⟩ := by
  simp [tm, δ, TM.step, TM.halted]

/-! ## 3. 良形（`SeqTM.WF`） -/

theorem shiftLeftV3TM_wf (_k : ℕ) : SeqTM.WF (shiftLeftV3TM _k) := by
  intro q a hq
  rcases hq with rfl | rfl
  · rfl
  · rfl

/-! ## 3.5 两个长阶段的整段运行（右扫 / 逐个相邻换位） -/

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
theorem go_scan (W : List V3Sym) (E : List Γ)
    (hW : ∀ s ∈ W, s ≠ .hd) (hne : W ≠ []) :
    tm.run (W.length + 1) ⟨.go, [], some .start, emb W ++ some .hd :: E⟩
      = ⟨.scan, (emb W).reverse ++ [some .start], some .hd, E⟩ := by
  cases W with
  | nil => exact absurd rfl hne
  | cons w W' =>
      have hw : w ≠ .hd := hW w (by simp)
      have h' : ∀ s ∈ w :: W', s ≠ .hd := hW
      rw [show (w :: W').length + 1 = 1 + (W'.length + 1) from by
        simp only [List.length_cons]; omega]
      rw [TM.run_add, run_one]
      simp only [emb_cons, List.cons_append]
      rw [step_go_start [] (some w) (emb W' ++ some .hd :: E)]
      rw [scan_run W' w [some .start] (some .hd) E h']
      simp [emb]

/-- 一次 `sep` 换位（3 步）：`sep hd` → `hd sep`。 -/
theorem swap_sep (L : List Γ) (E : List Γ) :
    tm.run 3 ⟨.at1, some V3Sym.sep :: L, some .hd, E⟩
      = ⟨.at2, some .hd :: L, some V3Sym.sep, E⟩ := by
  rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_at1]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe1_sep, step_give]
  rfl

/-- 一次「`hd` 与左邻位 0」换位（4 步）。 -/
theorem swap_bit0 (L : List Γ) (x : Γ) (R : List Γ) :
    tm.run 4 ⟨.at2, some .hd :: some (.b 0) :: L, x, R⟩
      = ⟨.at2, some .hd :: L, some (.b 0), x :: R⟩ := by
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_at2]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe2]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe3_bit0, step_give]
  rfl

/-- 一次「`hd` 与左邻位 1」换位（4 步）。 -/
theorem swap_bit1 (L : List Γ) (x : Γ) (R : List Γ) :
    tm.run 4 ⟨.at2, some .hd :: some (.b 1) :: L, x, R⟩
      = ⟨.at2, some .hd :: L, some (.b 1), x :: R⟩ := by
  rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_at2]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe2]
  simp only [List.tail_cons, List.headD_cons]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_probe3_bit1, step_give]
  rfl

/-- 交换整段（含收尾两步）：`4 * |B| + 2` 步后进 `probe3`，`hd` 已在 `B` 左边。 -/
theorem swap_all : ∀ (B : List V3Sym) (acc : List Γ) (x : Γ) (E : List Γ),
    AllBits B →
    tm.run (4 * B.length + 2) ⟨.at2, some .hd :: emb B ++ acc, x, E⟩
      = ⟨.probe3, acc.tail, acc.headD none, some .hd :: (emb B.reverse ++ x :: E)⟩
  | [], acc, x, E, _ => by
      rw [show 4 * ([] : List V3Sym).length + 2 = 1 + 1 from rfl, TM.run_add]
      simp only [run_one]
      rw [step_at2]
      simp only [List.singleton_append, List.tail_cons, List.headD_cons, emb_nil, List.reverse_nil, List.nil_append]
      rw [step_probe2]
  | b :: B', acc, x, E, h => by
      have hb : b = .b 0 ∨ b = .b 1 := h b (by simp)
      have h' : AllBits B' := fun s hs => h s (by simp [hs])
      rw [show 4 * (b :: B').length + 2 = 4 + (4 * B'.length + 2) from by
        simp only [List.length_cons]; ring]
      rw [TM.run_add]
      simp only [emb_cons, List.cons_append]
      rcases hb with rfl | rfl
      · rw [swap_bit0]
        exact (swap_all B' acc (some (.b 0)) (x :: E) h').trans (by simp [emb, List.reverse_cons])
      · rw [swap_bit1]
        exact (swap_all B' acc (some (.b 1)) (x :: E) h').trans (by simp [emb, List.reverse_cons])

/-! ## 3.6 左移整机（带面 = `P0 ++ hd ++ C ++ sep`，`N = |pre| + 4k + 8`） -/

/-- **左移核心**：`start · P0 · C · sep · hd · E` →（`|pre| + 4k + 8` 步）→
`start · P0 · hd · C · sep · E`，进 `accept`。

`P0` 是左侧其余整格（可能为空；非空时以 `sep` 结尾），`C` 是要被换到 `hd` 右边的位串
（低位在前），`|C| = k`。 -/
theorem left_run (P0 C : List V3Sym) (E : List Γ)
    (hne : ∀ s ∈ P0 ++ C ++ [V3Sym.sep], s ≠ .hd)
    (hP0 : P0 = [] ∨ ∃ Q, P0 = Q ++ [V3Sym.sep])
    (hC : AllBits C) :
    (tm.run ((P0 ++ C ++ [V3Sym.sep]).length + 4 * C.length + 8)
        ⟨.go, [], some .start, emb (P0 ++ C ++ [V3Sym.sep]) ++ some .hd :: E⟩).state = .done ∧
    tapeΓ (tm.run ((P0 ++ C ++ [V3Sym.sep]).length + 4 * C.length + 8)
        ⟨.go, [], some .start, emb (P0 ++ C ++ [V3Sym.sep]) ++ some .hd :: E⟩)
      = some .start :: (emb P0 ++ some .hd :: (emb C ++ some .sep :: E)) := by
  rcases hP0 with rfl | ⟨Q, rfl⟩
  · -- `P0 = []`
    simp only [List.nil_append]
    have hne' : C ++ [V3Sym.sep] ≠ [] := by simp
    have h1 : tm.run ((C ++ [V3Sym.sep]).length + 1)
        ⟨.go, [], some .start, emb (C ++ [V3Sym.sep]) ++ some .hd :: E⟩
        = ⟨.scan, some .sep :: (emb C.reverse ++ [some .start]), some .hd, E⟩ := by
      rw [go_scan (C ++ [V3Sym.sep]) E (fun s hs => hne s (by simpa using hs)) hne']
      simp [emb, List.reverse_append]
    have h2 : tm.run 4
        ⟨.scan, some .sep :: (emb C.reverse ++ [some .start]), some .hd, E⟩
        = ⟨.at2, some .hd :: (emb C.reverse ++ [some .start]), some .sep, E⟩ := by
      rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add]
      simp only [run_one]
      rw [step_scan_hd, swap_sep (emb C.reverse ++ [some V3Sym.start]) E]
    have h3 : tm.run (4 * C.length + 2)
        ⟨.at2, some .hd :: (emb C.reverse ++ [some .start]), some .sep, E⟩
        = ⟨.probe3, [], some V3Sym.start, some .hd :: (emb C ++ some .sep :: E)⟩ := by
      have h := swap_all C.reverse ([some V3Sym.start] : List Γ) (some .sep) E
        (fun s hs => hC s (List.mem_reverse.mp hs))
      simpa [List.reverse_reverse] using h
    have h4 : tm.run 1
        ⟨.probe3, [], some V3Sym.start, some .hd :: (emb C ++ some .sep :: E)⟩
        = ⟨.done, [], some V3Sym.start, some .hd :: (emb C ++ some .sep :: E)⟩ := by
      rw [run_one, step_probe3_start]
    have hN : (C ++ [V3Sym.sep]).length + 4 * C.length + 8
        = ((C ++ [V3Sym.sep]).length + 1) + (4 + (4 * C.length + 2 + 1)) := by
      rw [List.length_append]; simp; omega
    rw [hN, TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
    refine ⟨rfl, ?_⟩
    simp only [tapeΓ, List.reverse_nil, List.nil_append, emb_nil]
  · -- `P0 = Q ++ [sep]`
    have hne' : (Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep] ≠ [] := by simp
    have hpre : (Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep]
        = Q ++ (V3Sym.sep :: (C ++ [V3Sym.sep])) := by simp
    have h1 : tm.run (((Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep]).length + 1)
        ⟨.go, [], some .start, emb ((Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep]) ++ some .hd :: E⟩
        = ⟨.scan, some .sep :: (emb C.reverse ++
            (some V3Sym.sep :: (emb Q.reverse ++ [some V3Sym.start]))), some .hd, E⟩ := by
      rw [go_scan ((Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep]) E
        (fun s hs => hne s (by simpa using hs)) hne']
      simp [emb, List.reverse_append]
    have h2 : tm.run 4
        ⟨.scan, some .sep :: (emb C.reverse ++
            (some V3Sym.sep :: (emb Q.reverse ++ [some V3Sym.start]))), some .hd, E⟩
        = ⟨.at2, some .hd :: (emb C.reverse ++
            (some V3Sym.sep :: (emb Q.reverse ++ [some V3Sym.start]))), some .sep, E⟩ := by
      rw [show (4 : ℕ) = 1 + 3 from rfl, TM.run_add]
      simp only [run_one]
      rw [step_scan_hd, swap_sep (emb C.reverse ++
        (some V3Sym.sep :: (emb Q.reverse ++ [some V3Sym.start]))) E]
    have h3 : tm.run (4 * C.length + 2)
        ⟨.at2, some .hd :: (emb C.reverse ++
          (some V3Sym.sep :: (emb Q.reverse ++ [some V3Sym.start]))), some .sep, E⟩
        = ⟨.probe3, emb Q.reverse ++ [some V3Sym.start], some .sep,
            some .hd :: (emb C ++ some .sep :: E)⟩ := by
      have h := swap_all C.reverse (some V3Sym.sep :: (emb Q.reverse ++ [some V3Sym.start]))
        (some .sep) E (fun s hs => hC s (List.mem_reverse.mp hs))
      simpa [List.reverse_reverse] using h
    have h4 : tm.run 1
        ⟨.probe3, emb Q.reverse ++ [some V3Sym.start], some .sep,
          some .hd :: (emb C ++ some .sep :: E)⟩
        = ⟨.done, emb Q.reverse ++ [some V3Sym.start], some .sep,
            some .hd :: (emb C ++ some .sep :: E)⟩ := by
      rw [run_one, step_probe3_sep]
    have hN : ((Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep]).length + 4 * C.length + 8
        = (((Q ++ [V3Sym.sep]) ++ C ++ [V3Sym.sep]).length + 1) + (4 + (4 * C.length + 2 + 1)) := by
      rw [List.length_append]; simp; omega
    rw [hN, TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
    refine ⟨rfl, ?_⟩
    simp only [tapeΓ, emb, List.map_append, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.map_reverse, List.reverse_reverse,
      List.append_assoc, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil]


/-! ## 5. `bits` 的位性 / 格串的良形小引 -/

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

/-- `cells` 非空 ⇒ 可以拆成「前面一堆 + 末尾一个 `sep`」。 -/
theorem cells_exists_snoc (k : ℕ) : ∀ vs : List ℕ, vs ≠ [] → ∃ Q, cells k vs = Q ++ [V3Sym.sep]
  | [], h => absurd rfl h
  | [v], _ => ⟨(bits k v).map V3Sym.b, by rw [cells_cons, cells_nil, cell_eq]; simp⟩
  | v :: v' :: vs, _ => by
      obtain ⟨Q, hQ⟩ := cells_exists_snoc k (v' :: vs) (by simp)
      exact ⟨cell k v ++ Q, by rw [cells_cons, hQ, List.append_assoc]⟩

theorem tapeΓ_mkCfg (q : St) (l : List V3Sym) (h : l ≠ []) : tapeΓ (mkCfg q l) = emb l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

/-- `cells` 里没有 `hd`。 -/
theorem cells_no_hd' (k : ℕ) (vs : List ℕ) : ∀ s ∈ cells k vs, s ≠ V3Sym.hd :=
  PvsNP.TapeV3.cells_no_hd k vs

/-! ## 6. 主定理：真机器 = 纯函数 `shiftLeftV3` -/

/-- **左移**：`encodeV3 ⟨x::A, h, R, s⟩` 起跑，`(A.length+1)*(k+1) + 4k + 8` 步后进 `accept`，
带面 = `encodeV3 ⟨A, x, h::R, s⟩`（恰是 `shiftLeftV3` 的语义）。 -/
theorem shiftLeftV3TM_run (k : ℕ) (A R : List ℕ) (x h s : ℕ) :
    ((shiftLeftV3TM k).run ((A.length + 1) * (k + 1) + 4 * k + 8)
        (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩))).state = .done ∧
    tapeΓ ((shiftLeftV3TM k).run ((A.length + 1) * (k + 1) + 4 * k + 8)
        (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩)))
      = emb (encodeV3 k ⟨A, x, h :: R, s⟩) := by
  simp only [shiftLeftV3TM]
  have hP0 : cells k A.reverse = [] ∨ ∃ Q, cells k A.reverse = Q ++ [V3Sym.sep] := by
    cases hAr : A.reverse with
    | nil => exact Or.inl rfl
    | cons a A' => exact Or.inr (cells_exists_snoc k (a :: A') (by simp))
  have hne : ∀ t ∈ cells k A.reverse ++ (bits k x).map V3Sym.b ++ [V3Sym.sep],
      t ≠ V3Sym.hd := by
    intro t ht
    rw [List.mem_append, List.mem_append] at ht
    rcases ht with (h1 | h2) | h3
    · exact cells_no_hd' k A.reverse t h1
    · rw [List.mem_map] at h2
      obtain ⟨v, -, rfl⟩ := h2
      exact b_ne_hd v
    · simp only [List.mem_singleton] at h3
      subst h3
      exact sep_ne_hd
  have hC := allBits_bits k x
  have hmain := left_run (cells k A.reverse) ((bits k x).map V3Sym.b)
    (emb (cell k h ++ (cells k R ++ (.endCfg :: (cell k s ++ [.endSt]))))) hne hP0 hC
  have hcfg : mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩)
      = ⟨.go, [], some .start,
          emb (cells k A.reverse ++ (bits k x).map V3Sym.b ++ [V3Sym.sep]) ++
            some .hd :: (emb (cell k h ++ (cells k R ++
              (.endCfg :: (cell k s ++ [.endSt])))))⟩ := by
    have hl : encodeV3 k ⟨x :: A, h, R, s⟩
        = .start :: (cells k (x :: A).reverse ++ (.hd :: (cell k h ++ (cells k R ++
            (.endCfg :: (cell k s ++ [.endSt])))))) := rfl
    rw [hl, mkCfg_cons]
    simp [emb, List.reverse_cons, cells_append, cells_singleton, cell_eq, List.map_append,
      List.map_map, Function.comp_def, List.append_assoc]
  have hlen : ((cells k A.reverse ++ (bits k x).map V3Sym.b ++ [V3Sym.sep]).length
      + 4 * ((bits k x).map V3Sym.b).length + 8)
      = (A.length + 1) * (k + 1) + 4 * k + 8 := by
    simp only [List.length_append, List.length_map, List.length_singleton, cells_length,
      bits_length, List.length_reverse]
    ring
  rw [hcfg, ← hlen]
  obtain ⟨hst, htape⟩ := hmain
  refine ⟨hst, ?_⟩
  rw [htape, encodeV3_mk]
  simp [emb, cells_cons, cell_eq, List.map_map, List.map_append, Function.comp_def,
    List.append_assoc]

/-- **格数不变**：带面总长不变 ⇒ `SeqTM.cells` 不变。 -/
theorem shiftLeftV3TM_cells_eq (k : ℕ) (A R : List ℕ) (x h s : ℕ) :
    SeqTM.cells ((shiftLeftV3TM k).run ((A.length + 1) * (k + 1) + 4 * k + 8)
        (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩)))
      = SeqTM.cells (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩)) := by
  have hcell : ∀ c : Cfg St Γ, SeqTM.cells c + 1 = (tapeΓ c).length := by
    intro c; simp [SeqTM.cells, tapeΓ]; omega
  have hr := (shiftLeftV3TM_run k A R x h s).2
  have hlen : (tapeΓ ((shiftLeftV3TM k).run ((A.length + 1) * (k + 1) + 4 * k + 8)
        (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩)))).length
      = (tapeΓ (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩))).length := by
    rw [hr, tapeΓ_mkCfg _ _ (by rw [encodeV3_mk]; simp)]
    simp only [emb, List.length_map]
    rw [encodeV3_length, encodeV3_length]
    simp only [List.length_cons]
    ring
  have h1 := hcell ((shiftLeftV3TM k).run ((A.length + 1) * (k + 1) + 4 * k + 8)
    (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩)))
  have h2 := hcell (mkCfg .go (encodeV3 k ⟨x :: A, h, R, s⟩))
  omega

/-- **无左邻 ⇒ reject**：`start` 紧邻 `hd` 时 4 步进 `reject`，带面逐字不变。 -/
theorem shiftLeftV3TM_reject (k : ℕ) (h s : ℕ) (R : List ℕ) :
    ((shiftLeftV3TM k).run 4 (mkCfg .go (encodeV3 k ⟨[], h, R, s⟩))).state = .bad ∧
    tapeΓ ((shiftLeftV3TM k).run 4 (mkCfg .go (encodeV3 k ⟨[], h, R, s⟩)))
      = tapeΓ (mkCfg .go (encodeV3 k ⟨[], h, R, s⟩)) := by
  simp only [shiftLeftV3TM]
  have hcfg : mkCfg .go (encodeV3 k ⟨[], h, R, s⟩)
      = ⟨.go, [], some .start, some .hd :: (emb (cell k h ++ (cells k R ++
          (.endCfg :: (cell k s ++ [.endSt])))))⟩ := by
    have hl : encodeV3 k ⟨[], h, R, s⟩
        = .start :: (cells k ([] : List ℕ).reverse ++ (.hd :: (cell k h ++ (cells k R ++
            (.endCfg :: (cell k s ++ [.endSt])))))) := rfl
    rw [hl, mkCfg_cons]
    simp [emb, cells_nil]
  rw [hcfg, show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl, TM.run_add]
  simp only [run_one]
  rw [step_go_start]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_scan_hd]
  rw [TM.run_add]
  simp only [run_one]
  rw [step_at1]
  simp only [List.tail_cons, List.headD_cons]
  rw [step_probe1_bad [] (some V3Sym.start) _ (by intro hh; cases hh)]
  refine ⟨rfl, ?_⟩
  simp [tapeΓ]

/-! ## 4. 端到端小测（k = 1，`decide`）

带子 `start · cell 1 1 · hd · cell 1 0 · endCfg · cell 1 0 · endSt`
（`cell 1 n = [b (n%2), sep]`），即 `[start, b1, sep, hd, b0, sep, endCfg, b0, endSt]`。
左移一次后应为 `[start, hd, b1, sep, b0, sep, endCfg, b0, endSt]`，`|pre| + 4k + 8 = 14` 步。 -/

def t0 : Cfg St Γ :=
  ⟨.go, [],
    some V3Sym.start,
    [some (.b 1), some .sep, some .hd, some (.b 0), some .sep, some (.b 0)]⟩

/-- 小测：成功路径进 `accept`。 -/
example : ((shiftLeftV3TM 1).run 14 t0).state = .done := by decide

/-- 小测：带面恰是「`hd` 与左邻整格互换」。 -/
example : tapeΓ ((shiftLeftV3TM 1).run 14 t0)
    = [some V3Sym.start, some .hd, some (.b 1), some .sep, some (.b 0), some .sep,
       some (.b 0)] := by decide

/-- 小测：无左邻（`start` 紧邻 `hd`）⇒ `reject`，带面逐字不变。 -/
example : ((shiftLeftV3TM 1).run 4
      ⟨.go, [], some V3Sym.start, some .hd :: [some (.b 0), some .sep]⟩).state = .bad := by
  decide

/-- 小测：无左邻时带面不变（4 步 reject 后）。 -/
example : tapeΓ ((shiftLeftV3TM 1).run 4
      ⟨.go, [], some V3Sym.start, some .hd :: [some (.b 0), some .sep]⟩)
    = tapeΓ (⟨.go, [], some V3Sym.start, some .hd :: [some (.b 0), some .sep]⟩
      : Cfg St Γ) := by decide

/-- 小测：`scan` 遇到 `b 1` 继续右扫。 -/
example : ((shiftLeftV3TM 1).step ⟨.scan, [], some (.b 1), []⟩).state = .scan := by decide

/-- 小测：`probe1` 见 `start` ⇒ `bad`。 -/
example : ((shiftLeftV3TM 1).step ⟨.probe1, [], some V3Sym.start, []⟩).state = .bad := by
  decide

/-- 小测（`decide`）：k=1 的机器带面 = 纯函数 `shiftLeftV3` 的结果。 -/
example :
    tapeΓ ((shiftLeftV3TM 1).run 18
        (mkCfg .go (encodeV3 1 ⟨[1, 0], 0, [1], 0⟩)))
      = emb (encodeV3 1 ⟨[0], 1, [0, 1], 0⟩) := by decide

end ShiftLeftV3TM
end PvsNP

#print axioms PvsNP.ShiftLeftV3TM.shiftLeftV3TM_wf
#print axioms PvsNP.ShiftLeftV3TM.shiftLeftV3TM_run
#print axioms PvsNP.ShiftLeftV3TM.shiftLeftV3TM_cells_eq
#print axioms PvsNP.ShiftLeftV3TM.shiftLeftV3TM_reject
