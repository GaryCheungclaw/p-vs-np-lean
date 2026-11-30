import PvsNP.InterpBSeg1Init

/-!
# L192 · δ 的初始化相（4′ 相）：`s.init x` → 单步相入口（逐字等式）

**不改任何已存在的 `.lean`。** 详见 `NOTES_L192_INITPHASE.md`。

## 这一相要交什么

L190（`NOTES_L190_SEG456.md` §2）把剩余义务收成「同一台 δ 的三个相」：
4′ 初始化相 / 5′ 单步相 / 6′ 写回相。本文件只做 **4′**：

1. 造一台**真的走带**的初始化机 `initPhaseTM`（三态相：右扫 → 写分隔 → 写计数），
   它的 `init x` **逐字**等于被模拟机初态的编码（复用 L189 的 `initTM`，不改它）。
2. 证**逐字等式**（不是 `≤`）：跑 `|x| + 1 + N` 步后，配置**恰好**是单步相的入口形状
   `entryOfCfg`（外层区 ‖ 分隔标记 ‖ `N` 个一元计数标记，头在右端空白）。
3. 证**初始化相不停机**（整段 `|x|+1+N` 步内状态恒为两个相态之一）。
4. 证入口形状的**空间精确等式**：`= c.space + N + 2`（三区布局的常数开销，L190 §2 的口径）。
5. 把 `Residual` 里属于初始化相的那部分**精确收窄**成 `InitPhaseLanded`（`def … : Prop`）
   并**真证**它；同时引用 L189 已兑现的 `Seg1InitPending`（弱版，0 步）不重证。

## 口径（与 L189 / L190 一致）

* 空间给**精确等式**（`acceptsInSpace` 对预算不单调）。
* 步数给**闭式**：`|x| + 1 + N`（扫描 `|x|` + 分隔 `1` + 计数 `N`）。
* 唯一额外假设：被模拟机的输入字母表**不碰空白**（`hinp : ∀ b, M.inp b ≠ M.blank`）。
  这是「初始化相能把输入格与带尾空白区分开」的最小诚实前提；不假设它时，
  扫描态无法在正确的格子上切换到「写分隔」分支（见 NOTES §5）。
-/

namespace PvsNP
namespace InterpBMachineInit

open PvsNP.InterpBSeg2

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- 模拟器状态空间 `Fin K` 的简写。 -/
abbrev Q (k P ki ctrl : ℕ) := Fin (stateCount k P ki ctrl)

/-- 模拟器字母表 `Fin Γ` 的简写。 -/
abbrev G (m B : ℕ) := Fin (altCount m B)

variable {k m P ki ctrl B : ℕ}

/-! ## §1 三个定义：扫描相态 / 初始化机 / 单步相入口形状 -/

/-- **扫描相的状态**：外层状态 `M.start` 在相位 `p` 下的射入（= `initTM.start`）。 -/
def scanState (p : Fin P) (M : OTM (Fin k) (Fin m)) : Q k P ki ctrl :=
  outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.start

/-- **初始化相机器**。三态相都在这一台机上（不换机器）：

* 态 `scanState p M`，头格 ≠ 空白 ⇒ 原样写回、右移（右扫）；
* 态 `scanState p M`，头格 = 空白 ⇒ 写**分隔标记** `sep`、转 `qcnt`、右移；
* 态 `qcnt` ⇒ 写一个**计数标记** `cnt`、右移（一元预算计数器落带）。

`acc` / `rej` 由外部指定（本文件只要求它们与两个相态不撞，见 §3 的假设）。 -/
def initPhaseTM (p : Fin P) (M : OTM (Fin k) (Fin m)) (sep cnt : Fin B)
    (qcnt acc rej : Q k P ki ctrl) : TM (Q k P ki ctrl) (G m B) where
  start := scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M
  accept := acc
  reject := rej
  blank := symEmbed (m := m) (B := B) M.toTM.blank
  inp := fun b => symEmbed (m := m) (B := B) (M.toTM.inp b)
  δ := fun q g =>
    if q = scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M then
      if g = symEmbed (m := m) (B := B) M.toTM.blank then
        (qcnt, markEmbed (m := m) (B := B) sep, Dir.right)
      else (q, g, Dir.right)
    else (q, markEmbed (m := m) (B := B) cnt, Dir.right)

/-- **单步相的入口形状**（按被模拟机的编码配置 `c` 表述）：
状态 = 控制态 `qcnt`；左栈 = `N` 个计数标记 ++ 分隔标记 :: 纸带编码的反读；
头 = 空白；右带空。即「外层区 ‖ 分隔 ‖ `N` 个一元计数标记」，头在最右空白。

这就是 L190 §2 的「三区并排、标记隔开」在**配置层**的逐字形状。 -/
def entryOfCfg (p : Fin P) (M : OTM (Fin k) (Fin m)) (c : Cfg (Fin k) (Fin m))
    (N : ℕ) (sep cnt : Fin B) (qcnt : Q k P ki ctrl) : Cfg (Q k P ki ctrl) (G m B) where
  state := qcnt
  left := List.replicate N (markEmbed (m := m) (B := B) cnt)
    ++ markEmbed (m := m) (B := B) sep
      :: (encCells (m := m) (B := B) c.left
            ++ symEmbed (m := m) (B := B) c.head :: encCells (m := m) (B := B) c.right).reverse
  head := symEmbed (m := m) (B := B) M.toTM.blank
  right := []

variable {p : Fin P} {M : OTM (Fin k) (Fin m)} {sep cnt : Fin B}

/-- **单步相入口形状（按输入 `x` 表述）**：这是初始化相**逐字**跑到的配置。
左栈 = `N` 个计数标记 ++ 分隔标记 :: 输入编码的反读；头 = 空白；右带空。
（与 `entryOfCfg` 的区别只在空输入：`x = []` 时初态纸带的「头」是空白本身。） -/
def entryTape (x : List Bool) (N : ℕ) (sep cnt : Fin B)
    (qcnt : Q k P ki ctrl) : Cfg (Q k P ki ctrl) (G m B) where
  state := qcnt
  left := List.replicate N (markEmbed (m := m) (B := B) cnt)
    ++ markEmbed (m := m) (B := B) sep
      :: (encCells (m := m) (B := B) (x.map M.toTM.inp)).reverse
  head := symEmbed (m := m) (B := B) M.toTM.blank
  right := []

/-- 空白符号（模拟器字母表里）。 -/
abbrev blankSym (M : OTM (Fin k) (Fin m)) : G m B :=
  symEmbed (m := m) (B := B) M.toTM.blank



/-! ## §2 初始化等式：`init x` 就是编码后的初态（复用 L189，0 例外） -/

/-- `initPhaseTM` 的 `init` 与 L189 的 `initTM` 的 `init` **逐字相同**
（`TM.init` 只看 `start/blank/inp`，不看 `δ`）。 -/
theorem initPhase_init_eq (qcnt acc rej : Q k P ki ctrl) (x : List Bool) :
    (initPhaseTM p M sep cnt qcnt acc rej).init x
      = (PvsNP.InterpBSeg1Init.initTM (B := B) p M acc rej).init x := rfl

/-- **初始化等式（本相第一交付）**：`init x` **逐字**等于被模拟机初态经 `encCfg p` 的编码。 -/
theorem initPhase_init (qcnt acc rej : Q k P ki ctrl) (x : List Bool) :
    (initPhaseTM p M sep cnt qcnt acc rej).init x
      = encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p (M.oinit x).cfg := by
  rw [initPhase_init_eq]
  exact PvsNP.InterpBSeg1Init.initTM_init (B := B) p M acc rej x

/-- `init` 在非空输入上的展开（`List.map` 复合需要 `List.map_map`，不是 `rfl`）。 -/
theorem initPhase_init_cons (qcnt acc rej : Q k P ki ctrl) (b : Bool) (bs : List Bool) :
    (initPhaseTM p M sep cnt qcnt acc rej).init (b :: bs)
      = ⟨scanState (p := p) M, [], symEmbed (m := m) (B := B) (M.toTM.inp b),
          encCells (m := m) (B := B) (bs.map M.toTM.inp)⟩ := by
  simp [TM.init, initPhaseTM, encCells, List.map_map]

/-- `init` 在空输入上的展开（`rfl` 级）。 -/
theorem initPhase_init_nil (qcnt acc rej : Q k P ki ctrl) :
    (initPhaseTM p M sep cnt qcnt acc rej).init []
      = ⟨scanState (p := p) M, [], blankSym M, []⟩ := rfl

/-! ## §3 三段的 `run` 引理：右扫 / 分隔 / 计数

全部是**逐字等式**。三段各自的步数是 `|R|`（右扫）/ `1`（分隔）/ `N`（计数）。
每段都要 `¬ halted`，故带上「相态 ≠ `acc` ∧ 相态 ≠ `rej`」的假设。 -/

section Steps

variable {sep cnt : Fin B}

/-- `run 1 = step`（定义级）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (T : TM Q Γ) (c : Cfg Q Γ) :
    T.run 1 c = T.step c := rfl

/-- 扫描相单向步（右带有格）：状态不变，原样写回、右移。 -/
theorem step_scan_cons {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (L : List (G m B)) (a b : G m B) (r : List (G m B))
    (ha : a ≠ blankSym M) :
    (initPhaseTM p M sep cnt qcnt acc rej).step
        ⟨scanState (p := p) M, L, a, b :: r⟩
      = ⟨scanState (p := p) M, a :: L, b, r⟩ := by
  have hnh : ¬ (initPhaseTM p M sep cnt qcnt acc rej).halted
      ⟨scanState (p := p) M, L, a, b :: r⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (initPhaseTM p M sep cnt qcnt acc rej).δ (scanState (p := p) M) a = (scanState (p := p) M, a, Dir.right) := by
    simp [initPhaseTM, ha]
  rw [hδ]
  rfl

/-- 扫描相单向步（右带空）：右移后头落在空白。 -/
theorem step_scan_nil {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (L : List (G m B)) (a : G m B) (ha : a ≠ blankSym M) :
    (initPhaseTM p M sep cnt qcnt acc rej).step ⟨scanState (p := p) M, L, a, []⟩
      = ⟨scanState (p := p) M, a :: L, blankSym M, []⟩ := by
  have hnh : ¬ (initPhaseTM p M sep cnt qcnt acc rej).halted
      ⟨scanState (p := p) M, L, a, []⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (initPhaseTM p M sep cnt qcnt acc rej).δ (scanState (p := p) M) a = (scanState (p := p) M, a, Dir.right) := by
    simp [initPhaseTM, ha]
  rw [hδ]
  rfl

/-- **分隔步**：扫描相站在带尾空白上 ⇒ 写分隔标记、转 `qcnt`、右移一格。 -/
theorem step_seam {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (L : List (G m B)) :
    (initPhaseTM p M sep cnt qcnt acc rej).step
        ⟨scanState (p := p) M, L, blankSym M, []⟩
      = ⟨qcnt, markEmbed (m := m) (B := B) sep :: L, blankSym M, []⟩ := by
  have hnh : ¬ (initPhaseTM p M sep cnt qcnt acc rej).halted
      ⟨scanState (p := p) M, L, blankSym M, []⟩ := by
    rintro (h | h)
    · exact hA h
    · exact hR h
  rw [TM.step, if_neg hnh]
  have hδ : (initPhaseTM p M sep cnt qcnt acc rej).δ (scanState (p := p) M) (blankSym M)
      = (qcnt, markEmbed (m := m) (B := B) sep, Dir.right) := by
    simp [initPhaseTM]
  rw [hδ]
  rfl

/-- **计数步**：`qcnt` 态写一个计数标记、右移一格（右带空时头仍落空白）。 -/
theorem step_cnt_nil {qcnt acc rej : Q k P ki ctrl}
    (hC : qcnt ≠ acc) (hC' : qcnt ≠ rej)
    (hqs : qcnt ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (L : List (G m B)) :
    (initPhaseTM p M sep cnt qcnt acc rej).step
        ⟨qcnt, L, blankSym M, []⟩
      = ⟨qcnt, markEmbed (m := m) (B := B) cnt :: L, blankSym M, []⟩ := by
  have hnh : ¬ (initPhaseTM p M sep cnt qcnt acc rej).halted
      ⟨qcnt, L, blankSym M, []⟩ := by
    rintro (h | h)
    · exact hC h
    · exact hC' h
  rw [TM.step, if_neg hnh]
  have hδ : (initPhaseTM p M sep cnt qcnt acc rej).δ qcnt (blankSym M)
      = (qcnt, markEmbed (m := m) (B := B) cnt, Dir.right) := by
    simp [initPhaseTM, hqs]
  rw [hδ]
  rfl

end Steps

/-! ## §4 三段的 `run` 等式（闭式） -/

section RunLemmas

variable {sep cnt : Fin B}

/-- **右扫相 `run` 等式**（真走带）：`|R|+1` 步把右带整段扛到左栈，头落空白。
前提：右带整段不是空白（`hw`），保证扫描相不会提前触发分隔分支。 -/
theorem scan_run {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (L : List (G m B)) (a : G m B) (R : List (G m B))
    (hw : ∀ g ∈ a :: R, g ≠ blankSym M) :
    (initPhaseTM p M sep cnt qcnt acc rej).run (R.length + 1)
        ⟨scanState (p := p) M, L, a, R⟩
      = ⟨scanState (p := p) M, (a :: R).reverse ++ L, blankSym M, []⟩ := by
  induction R generalizing L a with
  | nil =>
      rw [show ([] : List (G m B)).length + 1 = 1 from rfl]
      rw [show (1 : ℕ) = 0 + 1 from rfl, TM.run]
      rw [step_scan_nil hA hR L a (hw a (by simp))]
      rfl
  | cons b r ih =>
      rw [show (b :: r).length + 1 = (r.length + 1) + 1 from rfl, TM.run]
      rw [step_scan_cons hA hR L a b r (hw a (by simp))]
      rw [ih (L := a :: L) (a := b)
            (fun g hg => hw g (List.mem_cons_of_mem a hg))]
      simp

/-- **扫描相状态不变**（`t ≤ |R|+1` 步内）：状态恒 `scanState p M`。
（`|R|+1` 是精确的：第 `|R|+1` 步踩在带尾空白上，触发**分隔**分支前状态仍是扫描相。） -/
theorem scan_state_inv {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (L : List (G m B)) (a : G m B) (R : List (G m B))
    (hw : ∀ g ∈ a :: R, g ≠ blankSym M) :
    ∀ t ≤ R.length + 1,
      ((initPhaseTM p M sep cnt qcnt acc rej).run t
        ⟨scanState (p := p) M, L, a, R⟩).state = scanState (p := p) M := by
  intro t
  induction t generalizing L a R with
  | zero => intro _; rfl
  | succ t ih =>
      intro ht
      cases R with
      | nil =>
          have ht1 : t = 0 := by simp at ht; omega
          subst ht1
          rw [run_one, step_scan_nil hA hR L a (hw a (by simp))]
      | cons b r =>
          have ha : a ≠ blankSym M := hw a (by simp)
          have ht' : t ≤ r.length + 1 := by simp at ht; omega
          rw [show t + 1 = Nat.succ t from rfl, TM.run]
          rw [step_scan_cons hA hR L a b r ha]
          exact ih (a :: L) b r (fun g hg => hw g (List.mem_cons_of_mem a hg)) ht'

/-- `a :: (replicate n a ++ L) = replicate n a ++ (a :: L)`（`replicate` 的 cons/append 交换）。 -/
theorem cons_replicate_app {α : Type} (a : α) : ∀ (n : ℕ) (L : List α),
    a :: (List.replicate n a ++ L) = List.replicate n a ++ (a :: L) := by
  intro n
  induction n with
  | zero => intro L; rfl
  | succ n ih =>
      intro L
      simp only [List.replicate_succ, List.cons_append]
      rw [ih]

/-- **计数相 `run` 等式**：`N` 步写下 `N` 个计数标记（右带空、头恒空白）。 -/
theorem cnt_run_nil {qcnt acc rej : Q k P ki ctrl}
    (hC : qcnt ≠ acc) (hC' : qcnt ≠ rej)
    (hqs : qcnt ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (L : List (G m B)) (N : ℕ) :
    (initPhaseTM p M sep cnt qcnt acc rej).run N
        ⟨qcnt, L, blankSym M, []⟩
      = ⟨qcnt, List.replicate N (markEmbed (m := m) (B := B) cnt) ++ L,
          blankSym M, []⟩ := by
  induction N generalizing L with
  | zero => rfl
  | succ N ih =>
      rw [show N + 1 = Nat.succ N from rfl, TM.run]
      rw [step_cnt_nil hC hC' hqs L, ih (markEmbed (m := m) (B := B) cnt :: L)]
      rw [List.replicate_succ, List.cons_append, cons_replicate_app]

end RunLemmas

/-! ## §5 主定理：初始化相跑到**单步相入口形状**（逐字等式）+ 不停机 + 空间精确 -/

section Main

variable {sep cnt : Fin B}

/-- 输入片段的编码里没有空白格（`hinp` 的直接推论）。 -/
theorem encCells_ne_blank (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (t : List Bool) :
    ∀ g ∈ encCells (m := m) (B := B) (t.map M.toTM.inp), g ≠ blankSym M := by
  intro g hg
  simp only [encCells, List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  obtain ⟨b, -, hb⟩ := ha
  intro hEq
  exact hinp b (by rw [hb]; exact symEmbed_injective (B := B) hEq)

/-- **扫描相 + 输入落带的 `run` 等式**：`|x|` 步后左栈是输入编码的反读，头落空白。 -/
theorem initPhase_run_scan {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (x : List Bool) :
    (initPhaseTM p M sep cnt qcnt acc rej).run x.length
        ((initPhaseTM p M sep cnt qcnt acc rej).init x)
      = ⟨scanState (p := p) M,
          (encCells (m := m) (B := B) (x.map M.toTM.inp)).reverse,
          blankSym M, []⟩ := by
  cases x with
  | nil => rfl
  | cons b bs =>
      rw [initPhase_init_cons (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt)
        qcnt acc rej b bs]
      rw [show (b :: bs).length = bs.length + 1 from rfl]
      rw [show bs.length = (encCells (m := m) (B := B) (bs.map M.toTM.inp)).length
        from by simp [encCells_length]]
      rw [scan_run hA hR [] _ _ (fun g hg => ?_)]
      · simp [encCells, List.map_cons]
      · rw [List.mem_cons] at hg
        rcases hg with rfl | hg
        · intro h; exact hinp b (symEmbed_injective (B := B) h)
        · exact encCells_ne_blank (B := B) (M := M) hinp bs g hg

/-- **分隔完成后的配置（`|x| + 1` 步）**：扫描 + 写分隔标记。 -/
theorem initPhase_run_seam {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (x : List Bool) :
    (initPhaseTM p M sep cnt qcnt acc rej).run (x.length + 1)
        ((initPhaseTM p M sep cnt qcnt acc rej).init x)
      = ⟨qcnt, markEmbed (m := m) (B := B) sep
            :: (encCells (m := m) (B := B) (x.map M.toTM.inp)).reverse,
          blankSym M, []⟩ := by
  rw [TM.run_add (M := initPhaseTM p M sep cnt qcnt acc rej) x.length 1,
    initPhase_run_scan hA hR hinp x, run_one, step_seam hA hR _]

/-- **主定理（逐字等式）**：从 `s.init x` 起跑 `|x| + 1 + N` 步，
配置**恰好**是单步相入口形状 `entryTape p M x N sep cnt qcnt`。

步数拆分：`|x|`（右扫）+ `1`（写分隔）+ `N`（写计数）。 -/
theorem initPhase_run {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (hC : qcnt ≠ acc) (hC' : qcnt ≠ rej)
    (hqs : qcnt ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (x : List Bool) (N : ℕ) :
    (initPhaseTM p M sep cnt qcnt acc rej).run (x.length + 1 + N)
        ((initPhaseTM p M sep cnt qcnt acc rej).init x)
      = entryTape (B := B) (M := M) x N sep cnt qcnt := by
  rw [TM.run_add (M := initPhaseTM p M sep cnt qcnt acc rej) (x.length + 1) N,
    initPhase_run_seam hA hR hinp x,
    cnt_run_nil hC hC' hqs _ N]
  rfl

end Main

/-! ## §6 不停机 + 空间精确等式 + 入口的区段分解 -/

section PhaseProps

variable {sep cnt : Fin B}

/-- 扫描段状态不变（`t ≤ |x|` 步内状态恒 `scanState p M`）。 -/
theorem scan_phase_state {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (x : List Bool) {t : ℕ} (ht : t ≤ x.length) :
    ((initPhaseTM p M sep cnt qcnt acc rej).run t
      ((initPhaseTM p M sep cnt qcnt acc rej).init x)).state
      = scanState (p := p) M := by
  cases x with
  | nil =>
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0
      rfl
  | cons b bs =>
      rw [initPhase_init_cons (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt)
        qcnt acc rej b bs]
      exact scan_state_inv hA hR [] _ _
        (fun g hg => by
          rw [List.mem_cons] at hg
          rcases hg with rfl | hg
          · intro h; exact hinp b (symEmbed_injective (B := B) h)
          · exact encCells_ne_blank (B := B) (M := M) hinp bs g hg)
        t (by simpa [encCells_length] using ht)

/-- **初始化相不停机**：整段 `|x| + 1 + N` 步内，状态恒为「扫描相」或「计数相」，
两者都不在 `{acc, rej}`。 -/
theorem initPhase_noHalt {qcnt acc rej : Q k P ki ctrl}
    (hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ acc)
    (hR : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M ≠ rej)
    (hC : qcnt ≠ acc) (hC' : qcnt ≠ rej)
    (hqs : qcnt ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) (p := p) M)
    (hinp : ∀ b, M.toTM.inp b ≠ M.toTM.blank) (x : List Bool) (N : ℕ) :
    ∀ t ≤ x.length + 1 + N,
      ¬ (initPhaseTM p M sep cnt qcnt acc rej).halted
          ((initPhaseTM p M sep cnt qcnt acc rej).run t
            ((initPhaseTM p M sep cnt qcnt acc rej).init x)) := by
  intro t ht
  rcases Nat.lt_or_ge t (x.length + 1) with hlt | hge
  · have hle : t ≤ x.length := by omega
    have hst := scan_phase_state (B := B) (sep := sep) (cnt := cnt)
      (qcnt := qcnt) (acc := acc) (rej := rej) hA hR hinp x hle
    simp only [TM.halted]
    rw [hst]
    rintro (h | h)
    · exact hA h
    · exact hR h
  · obtain ⟨t', rfl⟩ : ∃ t', t = x.length + 1 + t' := ⟨t - (x.length + 1), by omega⟩
    have hst : ((initPhaseTM p M sep cnt qcnt acc rej).run (x.length + 1 + t')
        ((initPhaseTM p M sep cnt qcnt acc rej).init x)).state = qcnt := by
      rw [TM.run_add (M := initPhaseTM p M sep cnt qcnt acc rej),
        initPhase_run_seam hA hR hinp x, cnt_run_nil hC hC' hqs]
    simp only [TM.halted]
    rw [hst]
    rintro (h | h)
    · exact hC h
    · exact hC' h

/-- **入口形状的空间（精确等式，按 x 表述）**：`= |x| + N + 2`。 -/
theorem entryTape_space (x : List Bool) (N : ℕ) (qcnt : Q k P ki ctrl) :
    (entryTape (B := B) (M := M) x N sep cnt qcnt).space = x.length + N + 2 := by
  unfold entryTape Cfg.space
  simp [encCells_length, List.length_append, List.length_replicate]
  omega

/-- **入口形状的空间（精确等式，按编码配置表述）**：`= c.space + N + 2`。
三区（外层编码 / 分隔 / 计数）的常数开销只有 2 格，与段长无关（L190 §2 的账）。 -/
theorem entryOfCfg_space (c : Cfg (Fin k) (Fin m)) (N : ℕ) (qcnt : Q k P ki ctrl) :
    (entryOfCfg (B := B) p M c N sep cnt qcnt).space = c.space + N + 2 := by
  unfold entryOfCfg Cfg.space
  simp [encCells_length, List.length_append, List.length_replicate]
  omega

/-- **入口的区段分解（读带意义上的逐字形状）**：
`左栈反读 ++ 头 :: 右带 = 外层编码 ‖ 分隔 ‖ N 个计数标记 ‖ 空白`。
这就是「三区并排、标记隔开」的读带层陈述（L190 §2 / `glueCfg` 口径）。 -/
theorem entryOfCfg_readout (c : Cfg (Fin k) (Fin m)) (N : ℕ) (qcnt : Q k P ki ctrl) :
    (entryOfCfg (B := B) p M c N sep cnt qcnt).left.reverse
        ++ (entryOfCfg (B := B) p M c N sep cnt qcnt).head
          :: (entryOfCfg (B := B) p M c N sep cnt qcnt).right
      = encCells (m := m) (B := B) c.left
          ++ symEmbed (m := m) (B := B) c.head :: encCells (m := m) (B := B) c.right
        ++ markEmbed (m := m) (B := B) sep
          :: (List.replicate N (markEmbed (m := m) (B := B) cnt)
              ++ [blankSym M]) := by
  unfold entryOfCfg
  simp [List.reverse_append, List.reverse_replicate, List.append_assoc]

end PhaseProps

/-! ## §7 `Residual` 的初始化相部分：精确收窄 + 兑现

L190 的 `Residual` 第一件是 `Seg2MachinePending`（整机，5′ 相），第二件是
`Seg1InitPending`（弱版，L189 已 0 步兑现，本文件不重证）。本文件把初始化相的**实质**
收窄成 `InitPhaseLanded`：入口形状**逐字**、步数**闭式**、机器**不随输入/预算定制**
（只随 `p, M, sep, cnt`）。这是比 `Seg1InitPending` 强的一条，且**真证**。 -/

section Residual

variable {sep cnt : Fin B}

/-- **单步相入口谓词**：状态 = 控制态 `qcnt`；左栈 / 头 / 右带逐字是入口形状。 -/
def IsStepEntry (sep cnt : Fin B) (x : List Bool) (N : ℕ) (qcnt : Fin ctrl)
    (γ : Cfg (Q k P ki ctrl) (G m B)) : Prop :=
  γ.state = ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qcnt
    ∧ γ.left = List.replicate N (markEmbed (m := m) (B := B) cnt)
        ++ markEmbed (m := m) (B := B) sep
          :: (encCells (m := m) (B := B) (x.map M.toTM.inp)).reverse
    ∧ γ.head = blankSym M
    ∧ γ.right = []

/-- 入口形状满足 `IsStepEntry`（逐字，四个分量全 `rfl`）。 -/
theorem isStepEntry_entryTape (x : List Bool) (N : ℕ) (qcnt : Fin ctrl) :
    IsStepEntry (B := B) (M := M) sep cnt x N qcnt
      (entryTape (B := B) (M := M) x N sep cnt
        (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) qcnt)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **入口形状（按编码配置）与（按输入）的对接口**：非空输入时两者逐字相同。 -/
theorem entryTape_cons_eq (b : Bool) (bs : List Bool) (N : ℕ) (qcnt : Q k P ki ctrl) :
    entryTape (B := B) (M := M) (b :: bs) N sep cnt qcnt
      = entryOfCfg (B := B) p M (M.oinit (b :: bs)).cfg N sep cnt qcnt := by
  simp [entryTape, entryOfCfg, encCells, PvsNP.InterpBSeg1Init.oinit_cfg_cons,
    List.map_cons]

/-- **初始化相收窄义务（`def … : Prop`，本文件真证）**：
存在**一台**机 `s`（只依赖 `p, M, sep, cnt`，不依赖输入内容与预算 `N`，
且 `s.start` 就是外层起始态），对任意输入 `x` 与预算 `N`，在**闭式**
`|x| + 1 + N` 步内到达单步相入口形状（状态为某个控制态；
纸带 = 外层编码 ‖ 分隔 ‖ `N` 个计数标记）。唯一前提：输入字母表不碰空白。 -/
def InitPhaseLanded : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (hC2 : 1 < ctrl) (M : OTM (Fin k) (Fin m)) (p : Fin P)
    (sep cnt : Fin B),
    (∀ b, M.toTM.inp b ≠ M.toTM.blank) →
    ∃ qcnt : Fin ctrl, ∃ s : TM (Q k P ki ctrl) (G m B),
      s.start = outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M.toTM.start
        ∧ ∀ (x : List Bool) (N : ℕ),
            IsStepEntry (B := B) (M := M) sep cnt x N qcnt
              (s.run (x.length + 1 + N) (s.init x))

/-- **`InitPhaseLanded` 的兑现（真证）**：取 `qcnt := ⟨0,·⟩`、停机态取 `⟨1,·⟩`，
机器 = `initPhaseTM`，步数 = `|x| + 1 + N`。三个相态互不相同 ⇒ 不停机 ⇒ 等式成立。 -/
theorem initPhaseLanded_holds : InitPhaseLanded := by
  intro k m P ki ctrl B hC2 M p sep cnt hinp
  -- 控制态：qcnt = ⟨0,·⟩，停机态 = ⟨1,·⟩（需要 ctrl ≥ 2 ⇒ 两个控制态够用）
  have h0 : 0 < ctrl := by omega
  have h1 : 1 < ctrl := hC2
  refine ⟨⟨0, h0⟩, initPhaseTM p M sep cnt
      (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨0, h0⟩)
      (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, h1⟩)
      (ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, h1⟩),
    rfl, ?_⟩
  intro x N
  have hA : scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M
      ≠ ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, h1⟩ :=
    outerState_ne_ctrl p M.toTM.start ⟨1, h1⟩
  have hCne : ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨0, h0⟩
      ≠ ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, h1⟩ := by
    intro h
    have hv := congrArg Fin.val (ctrlState_injective h)
    simp at hv
  have hqs : ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨0, h0⟩
      ≠ scanState (k := k) (P := P) (ki := ki) (ctrl := ctrl) p M :=
    fun h => outerState_ne_ctrl p M.toTM.start ⟨0, h0⟩ h.symm
  have hrun := initPhase_run (B := B) (p := p) (M := M) (sep := sep) (cnt := cnt)
    (qcnt := ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨0, h0⟩)
    (acc := ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, h1⟩)
    (rej := ctrlState (k := k) (P := P) (ki := ki) (ctrl := ctrl) ⟨1, h1⟩)
    hA hA hCne hCne hqs hinp x N
  exact hrun ▸ isStepEntry_entryTape (B := B) (M := M) (sep := sep) (cnt := cnt) x N ⟨0, h0⟩

end Residual

end InterpBMachineInit
end PvsNP

#print axioms PvsNP.InterpBMachineInit.initPhase_init
#print axioms PvsNP.InterpBMachineInit.step_scan_cons
#print axioms PvsNP.InterpBMachineInit.step_scan_nil
#print axioms PvsNP.InterpBMachineInit.step_seam
#print axioms PvsNP.InterpBMachineInit.step_cnt_nil
#print axioms PvsNP.InterpBMachineInit.scan_run
#print axioms PvsNP.InterpBMachineInit.scan_state_inv
#print axioms PvsNP.InterpBMachineInit.cnt_run_nil
#print axioms PvsNP.InterpBMachineInit.encCells_ne_blank
#print axioms PvsNP.InterpBMachineInit.initPhase_run_scan
#print axioms PvsNP.InterpBMachineInit.initPhase_run_seam
#print axioms PvsNP.InterpBMachineInit.initPhase_run
#print axioms PvsNP.InterpBMachineInit.initPhase_noHalt
#print axioms PvsNP.InterpBMachineInit.entryTape_space
#print axioms PvsNP.InterpBMachineInit.entryOfCfg_space
#print axioms PvsNP.InterpBMachineInit.entryOfCfg_readout
#print axioms PvsNP.InterpBMachineInit.entryTape_cons_eq
#print axioms PvsNP.InterpBMachineInit.initPhaseLanded_holds
