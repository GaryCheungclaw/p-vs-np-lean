import PvsNP.SliceFamilyFin
import PvsNP.ChainFrontUnary
import PvsNP.EvalPolyTM

/-!
# L39 · 前端机接切片链：`m = q.eval |x|` 由机器物化进链（补 `SliceMachine` 缺口 1）

## 缺口

`SliceFamilyFin.sliceChainTMF B l m` 的 `m` 是**常数参数**：状态数
`stateCard = 4m + 2|tab| + T + 24 + |Qb|` 随 `m` 涨，所以它不是一台「对所有 `x`
同一台」的机器。`SliceFamilyAssembly.no_fixed_m_slice_chain_for_nil_slice` 已机检
「常数 `m` 必不够」。本文件把 `m` 改成**带子上的数据**：

```
unaryTM      : x -> 1^{|x|}                     （ChainFrontUnary，已绿）
H  (站 H)    : 1^n ↦ 1^{polyEval coeffs n}      （Horner 求值，契约见 `Station`）
CT (站 C+T)  : 1^m -> entryTape B l m            （计数器 0^m + 表段 + 归位）
frontTM      = unaryTM ▸ (H ▸ CT)
```

状态集 `Fin K'`，`K' = 6 + |QH| + |QCT|`（`unaryTM` 是 `Fin 6`），**只依赖码**
（`coeffs`、`tab = l.flatMap CodeBits.unary`、`B`），不依赖 `|x|`。

## 交付

| 名字 | 内容 |
|---|---|
| `Station` | 单段前端机**精确接口**：空白、出口带形（`PaddedTape`）、交接前不停机 |
| `Station.comp_exit` / `Station.comp_safe` / `Station.comp` | 两段复合（步数 `p n + 1 + q n`）|
| `oneEntry` / `polyEntry` | 三段之间的带形（头在标记 `0`、一元块在右边）|
| `frontTM` / `frontSteps` / `frontCard` | `Fin K'` 形态的整前端机 |
| **`sliceChainFront`** | **`ChainFront` 实例**：`mOf x = polyEval coeffs |x|` |
| **`sliceChainFront_accepts_iff`** | **接受 ⟺ `x ∈ rejectedCandLang B (q.eval |x|)`** |
| `sliceChainFront_steps` | 前端 + 链的步数面（第 4 条）|
| `sliceMachineFront` / `_OAccepts_iff` | `SliceMachine` 实例（`k = K' + |chain| + 1`、`m = 3`）|

第 2、3 条只以两段契约 `hH`、`hCT`（类型全是 `Station …`）为前提；两段真机
未落的原因与工作量见 `NOTES_L39_SLICEFRONT.md` §3。

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace SliceFamilyFront

open PvsNP.EnumChainFull (Triple tap ofTap PaddedTape ChainFront entryTape chainFront_accept_iff
  run_padded)
open PvsNP.UnaryPrinter (hdOf)
open PvsNP.UnaryPrinterFin2 (padQ firstTime encInputTMF)
open PvsNP.EvalPolyTM (polyEval)
open PvsNP.ChainFrontUnary (unaryTM unarySteps unaryTM_run unaryTM_noHalt unaryTM_blank)
open PvsNP.SliceFamilyFin (gammaEquiv)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

/-! ## 1. `PaddedTape` 的小算术 -/

theorem pad_refl (t : Triple) : PaddedTape t t :=
  ⟨rfl, 0, 0, by simp, by simp⟩

theorem pad_trans {t₁ t₂ t₃ : Triple} (h₁ : PaddedTape t₁ t₂) (h₂ : PaddedTape t₂ t₃) :
    PaddedTape t₁ t₃ := by
  obtain ⟨hh₁, p₁, q₁, hl₁, hr₁⟩ := h₁
  obtain ⟨hh₂, p₂, q₂, hl₂, hr₂⟩ := h₂
  refine ⟨hh₂.trans hh₁, p₁ + p₂, q₁ + q₂, ?_, ?_⟩
  · rw [hl₂, hl₁, List.append_assoc, ← List.replicate_add]
  · rw [hr₂, hr₁, List.append_assoc, ← List.replicate_add]

/-! ## 2. 单段接口 `Station` -/

/-- **单段前端机接口**：从「入口三元组 `In n`」跑 `p n` 步到**接受态**，
出口带子是 `Out n` 的「远端空白加宽版」；交接前不停机。 -/
structure Station {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (In Out : ℕ → Triple) (p : ℕ → ℕ) : Prop where
  blank_none : M.blank = none
  exit : ∀ n : ℕ, ∃ L : List (Option Bool), ∃ a : Option Bool, ∃ R : List (Option Bool),
    M.run (p n) (ofTap M.start (In n)) = ⟨M.accept, L, a, R⟩ ∧ PaddedTape (Out n) ⟨L, a, R⟩
  safe : ∀ (n j : ℕ), j < p n →
    (M.run j (ofTap M.start (In n))).state ≠ M.accept ∧
    (M.run j (ofTap M.start (In n))).state ≠ M.reject

/-- `Station` 的入口格局就是 `⟨start, In.left, In.head, In.right⟩`（定义展开）。 -/
theorem station_in {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)} {In : ℕ → Triple}
    (n : ℕ) :
    ofTap M.start (In n) = ⟨M.start, (In n).left, (In n).head, (In n).right⟩ := rfl

/-- 出口的 `PaddedTape` 逐项拆开。 -/
theorem pad_out {t : Triple} {L : List (Option Bool)} {a : Option Bool}
    {R : List (Option Bool)} (h : PaddedTape t ⟨L, a, R⟩) :
    a = t.head ∧ ∃ p q : ℕ, L = t.left ++ List.replicate p none ∧
      R = t.right ++ List.replicate q none := h

/-! ## 3. 两段复合：把「前半接受 → 带子原样交后半」写成 `Station.comp`

停机的两种编号：复合机的 accept/reject 都在 `Sum.inr` 半边，所以前半段任何时刻
都不可能撞上它们（构造子不同）；后半段靠 `run_padded` 把「实际（带远端空白）」
的轨迹搬回「理想入口」，再用后半段的 `safe`。 -/

section Comp

variable {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
  {M : TM Q₁ (Option Bool)} {N : TM Q₂ (Option Bool)}
  {In Mid Out : ℕ → Triple} {p q : ℕ → ℕ}

/-- 前半出口的格局（`accept` + `Mid n` 的空白加宽版）。 -/
theorem comp_run_eq (hM : Station M In Mid p) (n : ℕ) :
    (M.run (p n) (ofTap M.start (In n))).state = M.accept ∧
    PaddedTape (Mid n) ⟨(M.run (p n) (ofTap M.start (In n))).left,
      (M.run (p n) (ofTap M.start (In n))).head,
      (M.run (p n) (ofTap M.start (In n))).right⟩ := by
  obtain ⟨L, a, R, hrun, hpad⟩ := hM.exit n
  rw [hrun]
  exact ⟨rfl, hpad⟩

/-- **后半段在「带远端空白」的入口上跑**：状态与理想入口同步（`run_padded`）。 -/
theorem comp_N_safe (hM : Station M In Mid p) (hN : Station N Mid Out q) (n : ℕ) :
    ∀ i < q n,
      (N.run i ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
        (M.run (p n) (ofTap M.start (In n))).head,
        (M.run (p n) (ofTap M.start (In n))).right⟩).state ≠ N.accept ∧
      (N.run i ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
        (M.run (p n) (ofTap M.start (In n))).head,
        (M.run (p n) (ofTap M.start (In n))).right⟩).state ≠ N.reject := by
  intro i hi
  obtain ⟨-, hpad⟩ := comp_run_eq hM n
  obtain ⟨-, hst⟩ := run_padded N hN.blank_none i N.start hpad
  have hc := hN.safe n i hi
  exact ⟨fun h => hc.1 (hst.trans h), fun h => hc.2 (hst.trans h)⟩

/-- **交接前不停机**（任意 `j < p n + 1 + q n`）。前半的状态都在 `Sum.inl` 半边，
不可能撞上 `Sum.inr` 半边的 accept/reject；后半交给 `comp_N_safe`。 -/
theorem comp_safe (hM : Station M In Mid p) (hN : Station N Mid Out q) :
    ∀ (n j : ℕ), j < p n + 1 + q n →
      ((M.seq N).run j (ofTap (M.seq N).start (In n))).state ≠ (M.seq N).accept ∧
      ((M.seq N).run j (ofTap (M.seq N).start (In n))).state ≠ (M.seq N).reject := by
  intro n j hj
  rcases lt_or_ge j (p n + 1) with hj1 | hj1
  · have hMsafe : ∀ i < j, (M.run i (ofTap M.start (In n))).state ≠ M.accept ∧
        (M.run i (ofTap M.start (In n))).state ≠ M.reject :=
      fun i hi => hM.safe n i (by omega)
    have hst := TM.seq_run_inl_from (M := M) (N := N) (ofTap M.start (In n)) j hMsafe
    have hstate : ((M.seq N).run j (ofTap (M.seq N).start (In n))).state
        = Sum.inl ((M.run j (ofTap M.start (In n))).state) := by
      rw [station_in (M := M.seq N) n, station_in (M := M) n]
      exact congrArg Cfg.state hst
    refine ⟨?_, ?_⟩
    · intro h; rw [hstate] at h; exact Sum.inl_ne_inr h
    · intro h; rw [hstate] at h; exact Sum.inl_ne_inr h
  · obtain ⟨s, rfl⟩ : ∃ s, j = p n + 1 + s := ⟨j - (p n + 1), by omega⟩
    have hs : s < q n := by omega
    obtain ⟨hacc, -⟩ := comp_run_eq hM n
    have hres := TM.seq_run_accept_from' (M := M) (N := N)
      (by rw [hM.blank_none, hN.blank_none]) (ofTap M.start (In n)) _ rfl
      (fun i hi => hM.safe n i (by omega)) hacc s
      (fun i hi => comp_N_safe hM hN n i (by omega))
    have hstate : ((M.seq N).run (p n + 1 + s) (ofTap (M.seq N).start (In n))).state
        = Sum.inr ((N.run s ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
            (M.run (p n) (ofTap M.start (In n))).head,
            (M.run (p n) (ofTap M.start (In n))).right⟩).state) := by
      rw [station_in (M := M.seq N) n, station_in (M := M) n]
      exact congrArg Cfg.state hres
    obtain ⟨h1, h2⟩ := comp_N_safe hM hN n s hs
    refine ⟨?_, ?_⟩
    · intro h; rw [hstate] at h; exact h1 (Sum.inr.inj h)
    · intro h; rw [hstate] at h; exact h2 (Sum.inr.inj h)

/-- **复合机出口**：前半 `p n` 步接受 → 交接 1 步 → 后半 `q n` 步接受；
出口带形是 `Out n` 的空白加宽版。 -/
theorem comp_exit (hM : Station M In Mid p) (hN : Station N Mid Out q) (n : ℕ) :
    ∃ L : List (Option Bool), ∃ a : Option Bool, ∃ R : List (Option Bool),
      (M.seq N).run (p n + 1 + q n) (ofTap (M.seq N).start (In n))
        = ⟨(M.seq N).accept, L, a, R⟩ ∧ PaddedTape (Out n) ⟨L, a, R⟩ := by
  obtain ⟨hacc, hpad⟩ := comp_run_eq hM n
  obtain ⟨Lq, aq, Rq, hrunN, hpadN⟩ := hN.exit n
  obtain ⟨hpad', hst⟩ := run_padded N hN.blank_none (q n) N.start hpad
  have hstateq : (N.run (q n) ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
      (M.run (p n) (ofTap M.start (In n))).head,
      (M.run (p n) (ofTap M.start (In n))).right⟩).state = N.accept := by
    have h2 : (N.run (q n) (ofTap N.start (Mid n))).state = N.accept :=
      congrArg Cfg.state hrunN
    have h4 : (N.run (q n) (ofTap N.start ⟨(M.run (p n) (ofTap M.start (In n))).left,
        (M.run (p n) (ofTap M.start (In n))).head,
        (M.run (p n) (ofTap M.start (In n))).right⟩)).state
        = (N.run (q n) ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
          (M.run (p n) (ofTap M.start (In n))).head,
          (M.run (p n) (ofTap M.start (In n))).right⟩).state := rfl
    rw [← h4]
    exact hst.symm.trans h2
  have hres := TM.seq_run_accept_from' (M := M) (N := N)
    (by rw [hM.blank_none, hN.blank_none]) (ofTap M.start (In n)) _ rfl
    (fun i hi => hM.safe n i (by omega)) hacc (q n)
    (fun i hi => comp_N_safe hM hN n i (by omega))
  rw [hstateq] at hres
  refine ⟨(N.run (q n) ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
      (M.run (p n) (ofTap M.start (In n))).head,
      (M.run (p n) (ofTap M.start (In n))).right⟩).left,
    (N.run (q n) ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
      (M.run (p n) (ofTap M.start (In n))).head,
      (M.run (p n) (ofTap M.start (In n))).right⟩).head,
    (N.run (q n) ⟨N.start, (M.run (p n) (ofTap M.start (In n))).left,
      (M.run (p n) (ofTap M.start (In n))).head,
      (M.run (p n) (ofTap M.start (In n))).right⟩).right, ?_, ?_⟩
  · show (M.seq N).run (p n + 1 + q n)
        ⟨Sum.inl M.start, (In n).left, (In n).head, (In n).right⟩
      = ⟨(M.seq N).accept, _, _, _⟩
    exact hres
  · have h1 : tap (N.run (q n) (ofTap N.start (Mid n))) = ⟨Lq, aq, Rq⟩ := by
      rw [hrunN]; rfl
    refine pad_trans hpadN ?_
    rw [← h1]
    exact hpad'

/-- **两段复合仍是 `Station`**（步数 `p n + 1 + q n`）。 -/
theorem Station.comp (hM : Station M In Mid p) (hN : Station N Mid Out q) :
    Station (M.seq N) In Out (fun n => p n + 1 + q n) where
  blank_none := hM.blank_none
  exit := comp_exit hM hN
  safe := comp_safe hM hN

end Comp

/-! ## 4. 三段之间的带形 -/

/-- 入口带形：头在标记 `some false`，右边是 `1^n ++ [none]`。 -/
def oneEntry (n : ℕ) : Triple := ⟨[], some false, List.replicate n (some true) ++ [none]⟩

/-- Horner 求值后的带形：`1^{polyEval coeffs n}`。 -/
def polyEntry (coeffs : List ℕ) (n : ℕ) : Triple := oneEntry (polyEval coeffs n)

/-! ## 5. 整前端：`frontTM = unaryTM ▸ (H ▸ CT)`，状态数 `K'` 只依赖码

`unaryTM` 状态 `Fin 6`；`H`、`CT` 的状态数是码的一部分。所以整前端是
`Fin 6 ⊕ (QH ⊕ QCT)`，换名后是 `Fin K'`，`K' = 6 + |QH| + |QCT|`。 -/

section Front

variable {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT]
  (H : TM QH (Option Bool)) (CT : TM QCT (Option Bool))

/-- 整前端机：`unaryTM ▸ (H ▸ CT)`，状态集 `Fin 6 ⊕ (QH ⊕ QCT)`。 -/
noncomputable abbrev frontTM : TM (Fin 6 ⊕ (QH ⊕ QCT)) (Option Bool) :=
  unaryTM.seq (H.seq CT)

/-- 前端步数：`|x|` 物化 + Horner + 计数器。 -/
def frontSteps (coeffs : List ℕ) (hsteps ctsteps : ℕ → ℕ) (x : List Bool) : ℕ :=
  unarySteps x + 1 + (hsteps x.length + 1 + ctsteps (polyEval coeffs x.length))

/-- **`K'` 的显式式**：整前端状态数（只依赖码）。 -/
def frontCard (QH QCT : Type) [Fintype QH] [Fintype QCT] : ℕ :=
  6 + Fintype.card QH + Fintype.card QCT

end Front


/-! ## 6. 从「输入 `x`」出发的单段接口 `InitStation`

`TM.init` 的定义是 `match x with`，所以 `(M.init x).state` 不定义等于 `M.start`。
本节的接口一律写成 `ofTap M.start (initTriple M x)`（`initTriple` 是 `init` 的三元组），
用 `init_ofTap` 与真 `init` 互转。 -/

section InitStation

/-- `M.init x` 的三元组。 -/
def initTriple {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (x : List Bool) : Triple :=
  ⟨[], (M.init x).head, (M.init x).right⟩

theorem init_ofTap {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool)) (x : List Bool) :
    M.init x = ofTap M.start (initTriple M x) := by
  cases x <;> rfl

/-- `init` 的状态分量（`init` 是 `match x with`，投影不定义等价）。 -/
theorem init_state {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (x : List Bool) :
    (M.init x).state = M.start := by cases x <;> rfl

/-- 复合机的 `initTriple` 就是第一段的 `initTriple`（`seq` 的 `init` 定义）。 -/
theorem initTriple_seq {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    (M : TM Q₁ (Option Bool)) (N : TM Q₂ (Option Bool)) (x : List Bool) :
    initTriple (M.seq N) x = initTriple M x := by
  simp only [initTriple, TM.seq_init]

/-- 从 `TM.init x` 起步的单段接口（`p` 以整个 `x` 索引）。 -/
structure InitStation {Q : Type} [DecidableEq Q] (M : TM Q (Option Bool))
    (Out : ℕ → Triple) (p : List Bool → ℕ) : Prop where
  blank_none : M.blank = none
  exit : ∀ x : List Bool, ∃ L : List (Option Bool), ∃ a : Option Bool, ∃ R : List (Option Bool),
    M.run (p x) (ofTap M.start (initTriple M x)) = ⟨M.accept, L, a, R⟩ ∧
      PaddedTape (Out x.length) ⟨L, a, R⟩
  safe : ∀ (x : List Bool) (j : ℕ), j < p x →
    (M.run j (ofTap M.start (initTriple M x))).state ≠ M.accept ∧
    (M.run j (ofTap M.start (initTriple M x))).state ≠ M.reject

/-- `run_padded` 的「safe 搬运」版。 -/
theorem run_padded_safe {Q : Type} [DecidableEq Q] (N : TM Q (Option Bool))
    (hbl : N.blank = none) {t t' : Triple} (h : PaddedTape t t') (s : Q) {k : ℕ}
    (hsafe : ∀ i < k,
      (N.run i (ofTap s t)).state ≠ N.accept ∧ (N.run i (ofTap s t)).state ≠ N.reject) :
    ∀ i < k,
      (N.run i (ofTap s t')).state ≠ N.accept ∧ (N.run i (ofTap s t')).state ≠ N.reject := by
  intro i hi
  obtain ⟨-, hst⟩ := run_padded N hbl i s h
  obtain ⟨h1, h2⟩ := hsafe i hi
  exact ⟨fun hh => h1 (hst.trans hh), fun hh => h2 (hst.trans hh)⟩

/-- **`InitStation ▸ Station` 复合**：第一段从 `init x` 起步，之后交给 `Station`。 -/
theorem InitStation.comp {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂]
    {M : TM Q₁ (Option Bool)} {N : TM Q₂ (Option Bool)}
    {Mid Out : ℕ → Triple} {p : List Bool → ℕ} {q : ℕ → ℕ}
    (hM : InitStation M Mid p) (hN : Station N Mid Out q) :
    InitStation (M.seq N) Out (fun x => p x + 1 + q x.length) where
  blank_none := hM.blank_none
  exit := by
    intro x
    rw [initTriple_seq (M := M) (N := N)]
    obtain ⟨L, a, R, hrun, hpad⟩ := hM.exit x
    obtain ⟨Lq, aq, Rq, hrunN, hpadN⟩ := hN.exit x.length
    -- 前半出口格局的三个分量（用 `hrun` 换写）
    have hacc : (M.run (p x) (ofTap M.start (initTriple M x))).state = M.accept := by rw [hrun]
    have hpadAct : PaddedTape (Mid x.length)
        ⟨(M.run (p x) (ofTap M.start (initTriple M x))).left,
         (M.run (p x) (ofTap M.start (initTriple M x))).head,
         (M.run (p x) (ofTap M.start (initTriple M x))).right⟩ := by
      rw [hrun]; exact hpad
    obtain ⟨hpad', hst⟩ := run_padded N hN.blank_none (q x.length) N.start hpadAct
    have hNsafe : ∀ i < q x.length,
        (N.run i ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
          (M.run (p x) (ofTap M.start (initTriple M x))).head,
          (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).state ≠ N.accept ∧
        (N.run i ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
          (M.run (p x) (ofTap M.start (initTriple M x))).head,
          (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).state ≠ N.reject :=
      run_padded_safe N hN.blank_none hpadAct N.start (k := q x.length)
        (fun i hi => hN.safe x.length i hi)
    have hres := TM.seq_run_accept_from' (M := M) (N := N)
      (by rw [hM.blank_none, hN.blank_none]) (ofTap M.start (initTriple M x)) _ rfl
      (fun i hi => hM.safe x i hi) hacc (q x.length) hNsafe
    have hstateq : (N.run (q x.length) ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
        (M.run (p x) (ofTap M.start (initTriple M x))).head,
        (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).state = N.accept :=
      hst.symm.trans (congrArg Cfg.state hrunN)
    rw [hstateq] at hres
    refine ⟨(N.run (q x.length) ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
        (M.run (p x) (ofTap M.start (initTriple M x))).head,
        (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).left,
      (N.run (q x.length) ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
        (M.run (p x) (ofTap M.start (initTriple M x))).head,
        (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).head,
      (N.run (q x.length) ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
        (M.run (p x) (ofTap M.start (initTriple M x))).head,
        (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).right, ?_, ?_⟩
    · exact hres
    · have h1 : tap (N.run (q x.length) (ofTap N.start (Mid x.length))) = ⟨Lq, aq, Rq⟩ := by
        rw [hrunN]; rfl
      refine pad_trans hpadN ?_
      rw [← h1]
      exact hpad'
  safe := by
    intro x j hj
    rw [initTriple_seq (M := M) (N := N)]
    obtain ⟨L, a, R, hrun, hpad⟩ := hM.exit x
    have hacc : (M.run (p x) (ofTap M.start (initTriple M x))).state = M.accept := by rw [hrun]
    rcases lt_or_ge j (p x + 1) with hj1 | hj1
    · have hMsafe : ∀ i < j, (M.run i (ofTap M.start (initTriple M x))).state ≠ M.accept ∧
          (M.run i (ofTap M.start (initTriple M x))).state ≠ M.reject :=
        fun i hi => hM.safe x i (by omega)
      have hstl := TM.seq_run_inl_from (M := M) (N := N) (ofTap M.start (initTriple M x)) j hMsafe
      have hstate : ((M.seq N).run j (ofTap (M.seq N).start (initTriple M x))).state
          = Sum.inl ((M.run j (ofTap M.start (initTriple M x))).state) := by
        exact congrArg Cfg.state hstl
      refine ⟨?_, ?_⟩
      · intro h; rw [hstate] at h; exact Sum.inl_ne_inr h
      · intro h; rw [hstate] at h; exact Sum.inl_ne_inr h
    · obtain ⟨s, rfl⟩ : ∃ s, j = p x + 1 + s := ⟨j - (p x + 1), by omega⟩
      have hs : s < q x.length := by omega
      have hpadAct : PaddedTape (Mid x.length)
          ⟨(M.run (p x) (ofTap M.start (initTriple M x))).left,
           (M.run (p x) (ofTap M.start (initTriple M x))).head,
           (M.run (p x) (ofTap M.start (initTriple M x))).right⟩ := by
        rw [hrun]; exact hpad
      have hNsafe : ∀ i < q x.length,
          (N.run i ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
            (M.run (p x) (ofTap M.start (initTriple M x))).head,
            (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).state ≠ N.accept ∧
          (N.run i ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
            (M.run (p x) (ofTap M.start (initTriple M x))).head,
            (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).state ≠ N.reject :=
        run_padded_safe N hN.blank_none hpadAct N.start (k := q x.length)
          (fun i hi => hN.safe x.length i hi)
      have hres := TM.seq_run_accept_from' (M := M) (N := N)
        (by rw [hM.blank_none, hN.blank_none]) (ofTap M.start (initTriple M x)) _ rfl
        (fun i hi => hM.safe x i hi) hacc s (fun i hi => hNsafe i (by omega))
      have hstate : ((M.seq N).run (p x + 1 + s) (ofTap (M.seq N).start (initTriple M x))).state
          = Sum.inr ((N.run s ⟨N.start, (M.run (p x) (ofTap M.start (initTriple M x))).left,
              (M.run (p x) (ofTap M.start (initTriple M x))).head,
              (M.run (p x) (ofTap M.start (initTriple M x))).right⟩).state) := by
        exact congrArg Cfg.state hres
      obtain ⟨h1, h2⟩ := hNsafe s hs
      refine ⟨?_, ?_⟩
      · intro h; rw [hstate] at h; exact h1 (Sum.inr.inj h)
      · intro h; rw [hstate] at h; exact h2 (Sum.inr.inj h)

/-- `unaryTM` 的 `InitStation`：`x ↦ oneEntry |x|`，`2|x| + 4` 步。 -/
theorem unaryInitStation : InitStation unaryTM (fun n => oneEntry n) unarySteps where
  blank_none := unaryTM_blank
  exit := by
    intro x
    rw [← init_ofTap unaryTM x]
    refine ⟨[], some false, (oneEntry x.length).right, ?_, ?_⟩
    · rw [unaryTM_run]; rfl
    · exact pad_refl (oneEntry x.length)
  safe := fun x j hj => by
    rw [← init_ofTap unaryTM x]
    exact unaryTM_noHalt x j hj

end InitStation

/-! ## 7. `ChainFront` 实例：`mOf x = polyEval coeffs |x|` -/

section ChainFront

variable {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT]

/-- 把 `Station` 的索引换成 `f`（`In ∘ f`、`p ∘ f`）。 -/
theorem Station.pre {Q : Type} [DecidableEq Q] {M : TM Q (Option Bool)}
    {In Out : ℕ → Triple} {p : ℕ → ℕ} (f : ℕ → ℕ) (h : Station M In Out p) :
    Station M (fun n => In (f n)) (fun n => Out (f n)) (fun n => p (f n)) where
  blank_none := h.blank_none
  exit := fun n => h.exit (f n)
  safe := fun n j hj => h.safe (f n) j hj

/-- **`ChainFront` 实例**：`mOf x = polyEval coeffs |x|`，步数 `frontSteps`。 -/
theorem sliceChainFront {Qb : Type} [DecidableEq Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (coeffs : List ℕ)
    (H : TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps ctsteps : ℕ → ℕ}
    (hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps) :
    ChainFront B l (fun x => polyEval coeffs x.length) (fun _ => True)
      (frontTM H CT) (frontSteps coeffs hsteps ctsteps) := by
  refine ⟨?_, ?_⟩
  · show unaryTM.blank = none; exact unaryTM_blank
  · intro x _
    have hinner : Station (H.seq CT) (fun n => oneEntry n)
        (fun n => entryTape B l (polyEval coeffs n))
        (fun n => hsteps n + 1 + ctsteps (polyEval coeffs n)) :=
      Station.comp hH (Station.pre (fun n => polyEval coeffs n) hCT)
    have hfront : InitStation (unaryTM.seq (H.seq CT)) (fun n => entryTape B l (polyEval coeffs n))
        (frontSteps coeffs hsteps ctsteps) :=
      InitStation.comp unaryInitStation hinner
    obtain ⟨L, a, R, hrun, hpad⟩ := hfront.exit x
    rw [init_ofTap (unaryTM.seq (H.seq CT)) x]
    exact ⟨L, a, R, hrun, hpad, fun j hj => hfront.safe x j hj⟩

/-- **步数面（第 4 条）**：前端步数 = 一元物化 + 交接 + Horner + 交接 + 计数器。

（链那一段的步数由 `chainFront_accept_iff` 的 `p` 与 `TM.seq` 的 `+1+s` 结构给出：
前端 `p x` 步 → 交接 1 步 → 链 `s` 步，共 `frontSteps … x + 1 + s`。） -/
theorem frontSteps_eq (coeffs : List ℕ) (hsteps ctsteps : ℕ → ℕ) (x : List Bool) :
    frontSteps coeffs hsteps ctsteps x
      = unarySteps x + 1 + (hsteps x.length + 1 + ctsteps (polyEval coeffs x.length)) := rfl

theorem frontSteps_eq' (coeffs : List ℕ) (hsteps ctsteps : ℕ → ℕ) (x : List Bool) :
    frontSteps coeffs hsteps ctsteps x
      = 2 * x.length + 4 + 1 + hsteps x.length + 1 + ctsteps (polyEval coeffs x.length) := by
  rw [frontSteps_eq]; unfold unarySteps; omega

/-- **整链判定（第 2、3 条）**：接受 ⟺ `x ∈ rejectedCandLang B (q.eval |x|)`。

`mOf x = polyEval coeffs |x|`，`q.eval n = polyEval coeffs n`（`hq`）。 -/
theorem sliceChainFront_accepts_iff {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (coeffs : List ℕ)
    (H : TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    {hsteps ctsteps : ℕ → ℕ}
    (hH : Station H (fun n => oneEntry n) (fun n => oneEntry (polyEval coeffs n)) hsteps)
    (hCT : Station CT (fun m => oneEntry m) (fun m => entryTape B l m) ctsteps)
    (hblank : B.blank = none) (hne : B.reject ≠ B.accept)
    (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject) (hl : l ≠ [])
    (q : Polynomial ℕ) (hq : ∀ n : ℕ, q.eval n = polyEval coeffs n)
    (x : List Bool) {b : ℕ}
    (hclean : PvsNP.EnumLoop.CleanHaltsPTB B (polyEval coeffs x.length) b 1)
    (hm : 1 ≤ polyEval coeffs x.length) :
    (∃ T, (((frontTM H CT).seq (EnumChain.chainTM B l.length)).run T
        (((frontTM H CT).seq (EnumChain.chainTM B l.length)).init x)).state
      = ((frontTM H CT).seq (EnumChain.chainTM B l.length)).accept)
      ↔ x ∈ rejectedCandLang B (q.eval x.length) := by
  have hfront := sliceChainFront B l coeffs H CT hH hCT
  have h := chainFront_accept_iff hfront hblank hne hsA hsR hl (x := x) trivial hm hclean
  have hmem : (x ∈ rejectedCandLang B (q.eval x.length)) ↔
      (∃ (t : ℕ) (s : List Bool), s.length = q.eval x.length ∧
        B.run t (PvsNP.EnumLoop.homeBlanks B.start s 1)
          = PvsNP.EnumLoop.homeBlanks B.reject s 1) := by
    simp only [rejectedCandLang, Set.mem_ofPred_eq]
  refine h.trans ?_
  constructor
  · rintro ⟨t, s, hs, hr⟩
    exact ⟨t, s, by rw [hq]; exact hs, hr⟩
  · rintro ⟨t, s, hs, hr⟩
    exact ⟨t, s, by rw [← hq]; exact hs, hr⟩

/-! ## 8. `SliceMachine` 实例（第 5 条）

`k = |FrontState| + 1`：`|FrontState| = K' + (T + 6) + (4 + (|Qb| + 6))`，
`K' = 6 + |QH| + |QCT|`；末尾 `+1` 是「永不进」的问态（`otmOfTM` 的 `Sum.inr 0`）。
`d` 留参（与 `sliceMachineFin` 一致：空间常数由调用方接）。 -/

/-- 整链（前端 + 枚举链）的状态类型：`Fin 6 ⊕ (QH ⊕ QCT)` 复合 `chainTM` 的状态。 -/
abbrev FrontState (QH QCT Qb : Type) (l : List ℕ) :=
  (Fin 6 ⊕ (QH ⊕ QCT)) ⊕ (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Qb ⊕ Fin 6)))

/-- **整链的 `Fin 3` 形态**（状态换名到 `Fin |FrontState|`、字母表换 `Option Bool ≃ Fin 3`）。 -/
noncomputable abbrev sliceChainFrontGamma {Qb : Type} [DecidableEq Qb]
    {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT] [Fintype QH] [Fintype QCT] [Fintype Qb]
    (B : TM Qb (Option Bool)) (l : List ℕ) (H : TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) :
    TM (Fin (Fintype.card (FrontState QH QCT Qb l))) (Fin 3) :=
  (((frontTM H CT).seq (EnumChain.chainTM B l.length)).reindex
    (Fintype.equivFin (FrontState QH QCT Qb l))).mapSym
    (gammaEquiv)

/-- **`SliceMachine` 实例**：`k = |FrontState| + 1`、`m = 3`、`d` 留参。 -/
noncomputable def sliceMachineFront {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT] [Fintype QH] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (H : TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) : SliceMachine where
  k := Fintype.card (FrontState QH QCT Qb l) + 1
  m := 3
  M := (PvsNP.SliceFamilyFin.otmOfTM (sliceChainFrontGamma B l H CT)).reindex
    (sumFinEquiv (Fintype.card (FrontState QH QCT Qb l)) 1)
  d := d

@[simp] theorem sliceMachineFront_k {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT] [Fintype QH] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (H : TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) :
    (sliceMachineFront B l H CT d).k = Fintype.card (FrontState QH QCT Qb l) + 1 := rfl

@[simp] theorem sliceMachineFront_alph {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT] [Fintype QH] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (H : TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) :
    (sliceMachineFront B l H CT d).m = 3 := rfl

@[simp] theorem sliceMachineFront_d {Qb : Type} [DecidableEq Qb] [Fintype Qb]
    {QH QCT : Type} [DecidableEq QH] [DecidableEq QCT] [Fintype QH] [Fintype QCT]
    (B : TM Qb (Option Bool)) (l : List ℕ) (H : TM QH (Option Bool))
    (CT : TM QCT (Option Bool)) (d : ℕ) :
    (sliceMachineFront B l H CT d).d = d := rfl

/-- **`K'` 的显式值**：`6 + |QH| + |QCT|`（只依赖码）。 -/
theorem frontCard_eq (QH QCT : Type) [Fintype QH] [Fintype QCT] :
    Fintype.card (Fin 6 ⊕ (QH ⊕ QCT)) = frontCard QH QCT := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, frontCard]
  omega

/-- **整链状态数**：`K' + (T + 6) + (4 + (|Qb| + 6))`（只依赖码）。 -/
theorem frontState_card (QH QCT Qb : Type) [Fintype QH] [Fintype QCT] [Fintype Qb]
    (l : List ℕ) :
    Fintype.card (FrontState QH QCT Qb l)
      = frontCard QH QCT + ((l.length + 6) + (4 + (Fintype.card Qb + 6))) := by
  simp only [FrontState, Fintype.card_sum, Fintype.card_fin, frontCard]
  omega

end ChainFront

end SliceFamilyFront
end PvsNP

#print axioms PvsNP.SliceFamilyFront.sliceChainFront
#print axioms PvsNP.SliceFamilyFront.sliceChainFront_accepts_iff
#print axioms PvsNP.SliceFamilyFront.sliceMachineFront
