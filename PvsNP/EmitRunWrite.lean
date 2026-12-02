import PvsNP.EmitRunC

/-!
# L7cp · 段 C②：`eFwdWrite`（插入 `hd`，`5k+7` 步）

入口（`eFwd_run` 出口）：`left = (start :: cellm na ++ cellm nq' ++ cellm na').reverse`，
头在 `cellm nd` 首格。

`eFwdWrite` 六子模式（`cnt`）：
0 = 右走到空白；1 = 读符携带（`sym`）；2 = 右移写回携带符（真「插入」）；
3 = 左移一格；4 = 探左邻（`sep` ⇒ 5，否则携带继续）；5 = 块首写 `hd`、右移 ⇒ `eTail`。

本文件证：`5k+7` 步落 `⟨eTail,0,0⟩`，带面 `start :: cellm na ++ cellm nq' ++ cellm na' ++ hd :: cellm nd`，
头 = `cellm nd` 首格（`k = 0` 时 `cellm = [sep]`，同）。

无 sorry / admit / 新公理。
-/

namespace PvsNP
namespace EmitTM

set_option maxHeartbeats 1000000

open PvsNP.TapeV3
open PvsNP.ReadToWriteBridge (flat)
open PvsNP.Read3Fixed (cellm)

/-! ## 0. 小工具 -/

/-- `cellm` 的格全不是空白。 -/
theorem cellm_ne_none (k n : ℕ) : ∀ g ∈ cellm k n, g ≠ none := by
  intro g hg
  rw [cellm_eq_blk'] at hg
  rcases List.mem_append.mp hg with h | h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
    simp
  · simp at h
    subst h
    simp

theorem cellm_ne_none_take (k n m : ℕ) :
    ∀ g ∈ (cellm k n).take m, g ≠ none := fun g hg =>
  cellm_ne_none k n g (List.mem_of_mem_take hg)

/-- `cellm` 反序 = `sep ::` 块反序。 -/
theorem cellm_reverse_cons (k n : ℕ) :
    (cellm k n).reverse = some V3Sym.sep :: ((PvsNP.TapeV3.blk k n).map some).reverse := by
  rw [cellm_eq_blk', List.reverse_append]
  simp

/-! ## 1. δ 单步（六子模式） -/

/-- `eFwdWrite` cnt0，非空白：右移。 -/
theorem eFwdWrite_step_go (k s : ℕ) (g : Γ) (h : g ≠ none) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 0, 0⟩, L, g, R⟩
      = ⟨⟨EPh.eFwdWrite, 0, 0⟩, g :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]

/-- `eFwdWrite` cnt0，空白：转入 cnt1（左移读最后符号）。 -/
theorem eFwdWrite_step_blank (k s : ℕ) (b : Γ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 0, 0⟩, b :: L, none, R⟩
      = ⟨⟨EPh.eFwdWrite, 1, 0⟩, L, b, none :: R⟩ := by
  simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- `eFwdWrite` cnt1：携带符号。 -/
theorem eFwdWrite_step_carry (k s sym : ℕ) (g : Γ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 1, sym⟩, L, g, R⟩
      = ⟨⟨EPh.eFwdWrite, 2, symCode g⟩, g :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- `eFwdWrite` cnt2：写回携带符（右移一格后落笔），左移。 -/
theorem eFwdWrite_step_write (k s sym : ℕ) (g b : Γ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 2, sym⟩, b :: L, g, R⟩
      = ⟨⟨EPh.eFwdWrite, 3, sym⟩, L, b, symDec sym :: R⟩ := by
  simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- `eFwdWrite` cnt3：左移一格。 -/
theorem eFwdWrite_step_back (k s sym : ℕ) (g b : Γ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 3, sym⟩, b :: L, g, R⟩
      = ⟨⟨EPh.eFwdWrite, 4, sym⟩, L, b, g :: R⟩ := by
  simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- `eFwdWrite` cnt4，左邻 `sep`：转入 cnt5（右移回块首）。 -/
theorem eFwdWrite_step_sep (k s sym : ℕ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 4, sym⟩, L, some V3Sym.sep, R⟩
      = ⟨⟨EPh.eFwdWrite, 5, sym⟩, some V3Sym.sep :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-- `eFwdWrite` cnt4，非 `sep`：携带并回到 cnt1。 -/
theorem eFwdWrite_step_carry4 (k s sym : ℕ) (g : Γ) (h : g ≠ some V3Sym.sep)
    (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 4, sym⟩, L, g, R⟩
      = ⟨⟨EPh.eFwdWrite, 1, symCode g⟩, L, g, R⟩ := by
  simp [TM.step, TM.halted, emitTM, emitδ, h, TM.move]

/-- `eFwdWrite` cnt5：块首写 `hd`，右移，转 `eTail`。 -/
theorem eFwdWrite_step_hd (k s sym : ℕ) (g : Γ) (L R : List Γ) :
    (emitTM k s).step ⟨⟨EPh.eFwdWrite, 5, sym⟩, L, g, R⟩
      = ⟨⟨EPh.eTail, 0, 0⟩, some V3Sym.hd :: L, R.headD none, R.tail⟩ := by
  cases R with
  | nil => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]
  | cons b r' => simp [TM.step, TM.halted, emitTM, emitδ, TM.move]

/-! ## 2. cnt0 右走（不碰空白） -/

theorem eFwdWrite_walk0 (k s : ℕ) :
    ∀ (m : ℕ) (L xs : List Γ),
      m ≤ xs.length → (∀ g ∈ xs.take m, g ≠ none) →
      (emitTM k s).run m ⟨⟨EPh.eFwdWrite, 0, 0⟩, L, xs.headD none, xs.tail⟩
        = ⟨⟨EPh.eFwdWrite, 0, 0⟩, (xs.take m).reverse ++ L,
            (xs.drop m).headD none, (xs.drop m).tail⟩ := by
  intro m
  induction m with
  | zero =>
      intro L xs _ _
      simp [TM.run]
  | succ m ih =>
      intro L xs hlen hns
      obtain ⟨x, xs', rfl⟩ : ∃ x xs', xs = x :: xs' := by
        cases xs with
        | nil => simp at hlen
        | cons x xs' => exact ⟨x, xs', rfl⟩
      have hx : x ≠ none := hns x (by simp)
      have hstep : (emitTM k s).step
            ⟨⟨EPh.eFwdWrite, 0, 0⟩, L, (x :: xs').headD none, (x :: xs').tail⟩
          = ⟨⟨EPh.eFwdWrite, 0, 0⟩, x :: L, xs'.headD none, xs'.tail⟩ := by
        rw [List.headD_cons, List.tail_cons]
        exact eFwdWrite_step_go k s x hx L xs'
      rw [show (emitTM k s).run (m + 1)
            ⟨⟨EPh.eFwdWrite, 0, 0⟩, L, (x :: xs').headD none, (x :: xs').tail⟩
          = (emitTM k s).run m ((emitTM k s).step
              ⟨⟨EPh.eFwdWrite, 0, 0⟩, L, (x :: xs').headD none, (x :: xs').tail⟩) from rfl,
        hstep,
        ih (x :: L) xs' (by simpa using hlen)
          (by intro g hg; exact hns g (List.mem_cons_of_mem x hg))]
      simp [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc]

/-- `headD` 只取追加的左段。 -/
theorem headD_append_of_ne {α : Type} (a b : List α) (d : α) (ha : a ≠ []) :
    (a ++ b).headD d = a.headD d := by
  cases a with
  | nil => exact absurd rfl ha
  | cons x xs => rfl

/-! ## 3. 移位环：一格 4 步（cnt4 携带 → 写回 → 回探） -/

/-- 移位一格：`cnt4` 头压 `x`（非 `sep`），`4` 步后头左移一格、`x` 右移一格。 -/
theorem eFwdWrite_shift4 (k s sym0 : ℕ) (x b : Γ) (L R : List Γ)
    (hx : x ≠ some V3Sym.sep) :
    (emitTM k s).run 4 ⟨⟨EPh.eFwdWrite, 4, sym0⟩, b :: L, x, R⟩
      = ⟨⟨EPh.eFwdWrite, 4, symCode x⟩, L, b, x :: x :: R.tail⟩ := by
  rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from by norm_num,
    TM.run_add, TM.run_add, TM.run_add]
  simp only [TM.run]
  rw [eFwdWrite_step_carry4 k s sym0 x hx (b :: L) R]
  rw [eFwdWrite_step_carry k s (symCode x) x (b :: L) R]
  rw [eFwdWrite_step_write k s (symCode x) (R.headD none) x (b :: L) (R.tail)]
  rw [eFwdWrite_step_back k s (symCode x) x b L (symDec (symCode x) :: R.tail)]
  rw [symDec_symCode]

/-- **移位环**：`B` 里的符号从尾往头逐个右移一格；`4|B|` 步后头落到 `L` 首格。 -/
theorem eFwdWrite_shiftLoop (k s : ℕ) :
    ∀ (B D L : List Γ) (sym0 : ℕ),
      B ≠ [] → (∀ g ∈ B, g ≠ some V3Sym.sep) → D ≠ [] → L ≠ [] →
      (emitTM k s).run (4 * B.length)
        ⟨⟨EPh.eFwdWrite, 4, sym0⟩, B.tail ++ L, B.headD none, D.headD none :: D⟩
        = ⟨⟨EPh.eFwdWrite, 4, symCode (B.reverse.headD none)⟩, L.tail, L.headD none,
            B.reverse.headD none :: (B.reverse ++ D)⟩ := by
  intro B
  induction B with
  | nil => intro D L sym0 hB _ _ _; exact absurd rfl hB
  | cons x B' ih =>
      intro D L sym0 _ hsep hD hL
      rcases B' with _ | ⟨y, B''⟩
      · -- B = [x]
        obtain ⟨a, L', rfl⟩ : ∃ a L', L = a :: L' := by
          cases L with
          | nil => exact absurd rfl hL
          | cons a L' => exact ⟨a, L', rfl⟩
        change (emitTM k s).run 4 ⟨⟨EPh.eFwdWrite, 4, sym0⟩, a :: L', x, D.headD none :: D⟩
          = ⟨⟨EPh.eFwdWrite, 4, symCode x⟩, L', a, x :: x :: (D.headD none :: D).tail⟩
        rw [eFwdWrite_shift4 k s sym0 x a L' (D.headD none :: D) (hsep x (by simp))]
      · -- B = x :: y :: B''
        have hBh : x ≠ some V3Sym.sep := hsep x (by simp)
        rw [show 4 * (x :: y :: B'').length = 4 + 4 * (y :: B'').length from by
          simp [List.length_cons]; ring]
        rw [TM.run_add]
        rw [show (x :: y :: B'').tail ++ L = y :: (B'' ++ L) from by simp]
        rw [show (x :: y :: B'').headD none = x from rfl]
        rw [eFwdWrite_shift4 k s sym0 x y (B'' ++ L) (D.headD none :: D) hBh]
        rw [show (x :: x :: (D.headD none :: D).tail) = (x :: D).headD none :: (x :: D) from by simp]
        have h1 : (x :: y :: B'').reverse.headD none = (y :: B'').reverse.headD none := by
          rw [List.reverse_cons]
          exact headD_append_of_ne _ _ _ (by simp)
        have h2 : ((x :: y :: B'').reverse ++ D) = (y :: B'').reverse ++ (x :: D) := by
          rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        rw [h1, h2]
        exact ih (x :: D) L (symCode x) (by simp)
          (by intro g hg; exact hsep g (List.mem_cons_of_mem x hg)) (by simp) hL

#print axioms cellm_ne_none
#print axioms cellm_reverse_cons
#print axioms eFwdWrite_step_go
#print axioms eFwdWrite_step_blank
#print axioms eFwdWrite_step_carry
#print axioms eFwdWrite_step_write
#print axioms eFwdWrite_step_back
#print axioms eFwdWrite_step_sep
#print axioms eFwdWrite_step_carry4
#print axioms eFwdWrite_step_hd
#print axioms eFwdWrite_walk0
#print axioms eFwdWrite_shift4
#print axioms eFwdWrite_shiftLoop

/-! ## 4. 主定理：`5k+7` 步 -/

/-- `L0` 头是 `sep`（`A_A` 以 `cellm` 结尾）。 -/
theorem L0_headD (k na nq' na' : ℕ) :
    ((some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse).headD none
      = some V3Sym.sep := by
  simp [List.reverse_cons, List.reverse_append, List.append_assoc, cellm_eq_blk']

theorem L0_ne_nil (k na nq' na' : ℕ) :
    (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp [List.length_reverse] at hl

/-- `B.reverse ++ [sep]` 拼回 `cellm`。 -/
theorem B_reverse_append (k nd : ℕ) :
    (((PvsNP.TapeV3.blk k nd).map some).reverse).reverse ++ [some V3Sym.sep] = cellm k nd := by
  rw [List.reverse_reverse, cellm_eq_blk']

/-- 末尾带面等式。 -/
theorem final_face (k na nq' na' : ℕ) :
    some V3Sym.hd :: some V3Sym.sep ::
        ((some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse).tail
      = (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na' ++ [some V3Sym.hd]).reverse := by
  simp [List.reverse_cons, List.reverse_append, List.append_assoc, cellm_eq_blk']

/-- **段 C②**：`eFwdWrite` 恰 `5k+7` 步，把 `hd` 插在 `na'` 项尾后、`cellm nd` 之前。 -/
theorem eFwdWrite_run (k s na nq' na' nd : ℕ) :
    (emitTM k s).run (5 * k + 7)
        ⟨⟨EPh.eFwdWrite, 0, 0⟩,
          (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na').reverse,
          (cellm k nd).headD none, (cellm k nd).tail⟩
      = ⟨⟨EPh.eTail, 0, 0⟩,
          (some V3Sym.start :: cellm k na ++ cellm k nq' ++ cellm k na' ++ [some V3Sym.hd]).reverse,
          (cellm k nd).headD none, (cellm k nd).tail⟩ := by
  cases k with
  | zero =>
      simp [cellm_eq_blk', PvsNP.TapeV3.blk, PvsNP.TapeV3.bits,
        TM.run, TM.step, TM.halted, emitTM, emitδ, TM.move, symDec_symCode,
        List.reverse_cons]
  | succ k' =>
      set B : List Γ := ((PvsNP.TapeV3.blk (k'+1) nd).map some).reverse with hBdef
      have hBlen : B.length = k' + 1 := by
        rw [hBdef]; simp [List.length_reverse, PvsNP.TapeV3.blk_length]
      have hBne : B ≠ [] := by
        intro h; rw [h] at hBlen; simp at hBlen
      have hBsep : ∀ g ∈ B, g ≠ some V3Sym.sep := by
        intro g hg
        rw [hBdef, List.mem_reverse] at hg
        exact blkm_ne_sep (k'+1) nd g hg
      obtain ⟨b0, B', hBcons⟩ : ∃ b0 B', B = b0 :: B' := by
        cases hBeq : B with
        | nil => rw [hBeq] at hBne; exact absurd rfl hBne
        | cons b0 B' => exact ⟨b0, B', rfl⟩
      have hrev : (cellm (k'+1) nd).reverse = some V3Sym.sep :: B := by
        rw [cellm_reverse_cons, ← hBdef]
      have hBS : B.reverse ++ [some V3Sym.sep] = cellm (k'+1) nd := by
        rw [hBdef]; exact B_reverse_append (k'+1) nd
      -- ① walk
      have hwalk := eFwdWrite_walk0 (k'+1) s (k'+2)
        ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse)
        (cellm (k'+1) nd) (by rw [cellm_len]) (cellm_ne_none_take (k'+1) nd (k'+2))
      have htake : (cellm (k'+1) nd).take (k'+2) = cellm (k'+1) nd := by
        rw [List.take_of_length_le (by rw [cellm_len])]
      have hdrop : (cellm (k'+1) nd).drop (k'+2) = [] := by
        rw [List.drop_eq_nil_of_le (by rw [cellm_len])]
      have h1 : (emitTM (k'+1) s).run (k'+2)
          ⟨⟨EPh.eFwdWrite, 0, 0⟩,
            (some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse,
            (cellm (k'+1) nd).headD none, (cellm (k'+1) nd).tail⟩
          = ⟨⟨EPh.eFwdWrite, 0, 0⟩,
              (cellm (k'+1) nd).reverse
                ++ (some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse,
              none, []⟩ := by
        rw [htake, hdrop] at hwalk
        simpa using hwalk
      -- ② 空白探测：转 cnt1
      have h2 : (emitTM (k'+1) s).run 1
          ⟨⟨EPh.eFwdWrite, 0, 0⟩,
            (cellm (k'+1) nd).reverse
              ++ (some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse,
            none, []⟩
          = ⟨⟨EPh.eFwdWrite, 1, 0⟩,
              B ++ (some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse,
              some V3Sym.sep, [none]⟩ := by
        rw [show (emitTM (k'+1) s).run 1 _ = (emitTM (k'+1) s).step _ from rfl,
          hrev, List.cons_append]
        exact eFwdWrite_step_blank (k'+1) s (some V3Sym.sep) _ []
      -- ③ 首格移位（mode1/2/3）
      have h3 : (emitTM (k'+1) s).run 3
          ⟨⟨EPh.eFwdWrite, 1, 0⟩,
            B ++ (some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse,
            some V3Sym.sep, [none]⟩
          = ⟨⟨EPh.eFwdWrite, 4, symCode (some V3Sym.sep)⟩,
              B.tail ++ (some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse,
              B.headD none, [some V3Sym.sep].headD none :: [some V3Sym.sep]⟩ := by
        simp only [TM.run]
        rw [hBcons, List.cons_append]
        simp only [List.headD_cons, List.tail_cons]
        rw [eFwdWrite_step_carry (k'+1) s 0 (some V3Sym.sep) (b0 :: (B' ++ _)) [none]]
        simp only [List.headD_cons, List.tail_cons]
        rw [eFwdWrite_step_write (k'+1) s (symCode (some V3Sym.sep)) none (some V3Sym.sep)
          (b0 :: (B' ++ _)) []]
        rw [eFwdWrite_step_back (k'+1) s (symCode (some V3Sym.sep))
          (some V3Sym.sep) b0 (B' ++ _) [symDec (symCode (some V3Sym.sep))]]
        rw [symDec_symCode]
      -- ④ 移位环
      have h4 := eFwdWrite_shiftLoop (k'+1) s B [some V3Sym.sep]
        ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse)
        (symCode (some V3Sym.sep)) hBne hBsep (by simp) (L0_ne_nil _ _ _ _)
      -- ⑤ 左邻 sep：转 cnt5
      have h5 : (emitTM (k'+1) s).run 1
          ⟨⟨EPh.eFwdWrite, 4, symCode (B.reverse.headD none)⟩,
            ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse).tail,
            ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse).headD none,
            B.reverse.headD none :: (B.reverse ++ [some V3Sym.sep])⟩
          = ⟨⟨EPh.eFwdWrite, 5, symCode (B.reverse.headD none)⟩,
              some V3Sym.sep
                :: ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse).tail,
              B.reverse.headD none, B.reverse ++ [some V3Sym.sep]⟩ := by
        rw [show (emitTM (k'+1) s).run 1 _ = (emitTM (k'+1) s).step _ from rfl,
          L0_headD]
        exact eFwdWrite_step_sep (k'+1) s _ _ (B.reverse.headD none :: (B.reverse ++ [some V3Sym.sep]))
      -- ⑥ 写 hd
      have h6 : (emitTM (k'+1) s).run 1
          ⟨⟨EPh.eFwdWrite, 5, symCode (B.reverse.headD none)⟩,
            some V3Sym.sep
              :: ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse).tail,
            B.reverse.headD none, B.reverse ++ [some V3Sym.sep]⟩
          = ⟨⟨EPh.eTail, 0, 0⟩,
              some V3Sym.hd :: some V3Sym.sep
                :: ((some V3Sym.start :: cellm (k'+1) na ++ cellm (k'+1) nq' ++ cellm (k'+1) na').reverse).tail,
              (cellm (k'+1) nd).headD none, (cellm (k'+1) nd).tail⟩ := by
        rw [show (emitTM (k'+1) s).run 1 _ = (emitTM (k'+1) s).step _ from rfl, hBS]
        exact eFwdWrite_step_hd (k'+1) s _ _ _ _
      rw [show 5 * (k'+1) + 7 = (k'+2) + (1 + (3 + (4 * B.length + (1 + 1)))) from by
        rw [hBlen]; ring]
      rw [TM.run_add, TM.run_add, TM.run_add, TM.run_add, TM.run_add]
      rw [h1, h2, h3, h4, h5, h6]
      rw [final_face (k'+1) na nq' na']

#print axioms headD_append_of_ne
#print axioms L0_headD
#print axioms L0_ne_nil
#print axioms B_reverse_append
#print axioms final_face
#print axioms eFwdWrite_run

end EmitTM
end PvsNP
