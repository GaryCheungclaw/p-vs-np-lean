import PvsNP.TapeV2
import PvsNP.SeqTM

/-!
# L6i · 读头符号机 `readHeadTM`（右扫到 `hd` 并接受）

交接卡：`CARD_L6i_读头符号.md`。建在 V2 布局（`PvsNP.TapeV2`，`Γ = Option V2Sym`）上。

## 载荷真类型（先说结论，卡 §1 的前提有误）

`TapeV2` 里 `V2Sym.hd (n : ℕ)` 的载荷 `n` 是**裸 ℕ 符号编号**
（`encodeV2 c = … .hd c.head …`，`c.head : ℕ`），**不是 k 位块**。
`stateBlock k n` 是另一套（`LSym`）表示，和 `V2Sym` 无关。

于是本卡按 §2 的「若是 ℕ」分支执行：**只做「扫到 `hd`」**，
停机时 `state = accept`、读头正压在 `hd` 上，载荷 `n` 原样留在带面上，
由下一相位（`stepTM` 的第三相位）自取。

## 为什么值不上状态（两条独立原因，都写清）

1. **载荷无界**：`n : ℕ` 是符号编号，可以 ≥ `2^k`，有限状态
   `Fin (2^k + 2)` 存不下任意 `n`。
2. **状态个数根本不够**：`0` 要留给 `scan`，`2^k` = accept，`2^k+1` = reject，
   只剩 `1 … 2^k-1` 共 `2^k-1` 个位置，而载荷有 `2^k` 个值（`0 … 2^k-1`）——
   即使加假设 `n < 2^k` 也差一个槽（`n = 0` 与 `scan` 撞车）。
   要真正把值搬进状态必须换状态型（如 `Fin (2^k+3)`），本卡不改签名。

故 `readHead_run` 的结论写成「`state = accept` ∧ 读头格 = `some (hd n)` ∧ 带子逐字不变」，
值在带上的位置被精确钉死（`readHead_head_eq`），供下一相位读取。

## 状态布局

* `0`：`scan`，右扫 `d` 格；
* `2^k`：**accept**（命中 `hd` 即进；`2^k ≥ 1 ≠ 0`）；
* `2^k+1`：**reject**（撞 `endCfg` / `endSt` / `start` / `st _` / 空白）；
* `1 … 2^k-1`：本相位不用的保留槽（`stay` 自环；留给后续换型）。

## 步数口径（同 `SeekTM`）

`step` 先在当前格应用 `δ` 再移动，故：

* 压着 `d d₀` 起跑、`hd` 前还有 `D.length` 个 `d`：
  `D.length + 1` 步落在 `hd` 上（状态仍 `scan`，`readHead_reach`）；
  再 `1` 步进 accept（`readHead_find` / `readHead_run`，共 `D.length + 2`）。
* 读头本来就在 `hd` 上：`1` 步 accept（`readHead_hit0`）。

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace ReadHeadTM

open PvsNP.TapeV2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 0. 字母表与带子小工具 -/

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option V2Sym

/-- 符号列表提升进 `Option`。 -/
def emb (l : List V2Sym) : List Γ := l.map some

/-- `ℕ` 编号列表 → `d` 数据格列表。 -/
def embD (D : List ℕ) : List Γ := D.map (fun n => (some (V2Sym.d n) : Γ))

/-- 反序的 `d` 数据串（右扫时左带累积的形态）。 -/
def embRev (D : List ℕ) : List Γ := (embD D).reverse

/-- 整条带子（左带反序 + 读头格 + 右带）。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem tapeΓ_eq {Q : Type} (q : Q) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeΓ (⟨q, L, a, R⟩ : Cfg Q Γ) = L.reverse ++ a :: R := rfl

@[simp] theorem embD_nil : embD ([] : List ℕ) = [] := rfl
@[simp] theorem embD_cons (n : ℕ) (D : List ℕ) :
    embD (n :: D) = some (V2Sym.d n) :: embD D := rfl
@[simp] theorem embD_append (A B : List ℕ) : embD (A ++ B) = embD A ++ embD B := by
  simp [embD, List.map_append]

@[simp] theorem embRev_nil : embRev ([] : List ℕ) = [] := rfl
@[simp] theorem embRev_reverse (D : List ℕ) : (embRev D).reverse = embD D := by
  simp [embRev]

@[simp] theorem move_right_headD {Q : Type} (M : TM Q Γ) (s : Q) (l : List Γ)
    (a : Γ) (R : List Γ) :
    M.move s l a R Dir.right = ⟨s, a :: l, R.headD M.blank, R.tail⟩ := by
  cases R with
  | nil => rfl
  | cons b r => rfl

/-! ## 1. 状态集 `Fin (2^k + 2)` -/

/-- 状态集：`0` = scan，`2^k` = accept，`2^k+1` = reject。 -/
abbrev Q (k : ℕ) : Type := Fin (2 ^ k + 2)

theorem two_pow_pos (k : ℕ) : 0 < 2 ^ k := pow_pos (by norm_num) k

/-- 起点（右扫相位）。 -/
def startS (k : ℕ) : Q k :=
  ⟨0, Nat.lt_of_lt_of_le (two_pow_pos k) (Nat.le_add_right (2 ^ k) 2)⟩

/-- 接受（读头压在 `hd` 上）。 -/
def acceptS (k : ℕ) : Q k := ⟨2 ^ k, Nat.lt_add_of_pos_right (by norm_num : (0:ℕ) < 2)⟩

/-- 拒绝（撞结构记号 / 空白）。 -/
def rejectS (k : ℕ) : Q k := ⟨2 ^ k + 1, Nat.add_lt_add_left (by norm_num : (1:ℕ) < 2) (2 ^ k)⟩

@[simp] theorem startS_ne_acceptS (k : ℕ) : startS k ≠ acceptS k := by
  intro h
  have hv := congrArg Fin.val h
  simp [startS, acceptS] at hv
  exact (two_pow_pos k).ne' hv.symm

@[simp] theorem startS_ne_rejectS (k : ℕ) : startS k ≠ rejectS k := by
  intro h
  have hv := congrArg Fin.val h
  simp [startS, rejectS] at hv

@[simp] theorem acceptS_ne_rejectS (k : ℕ) : acceptS k ≠ rejectS k := by
  intro h
  have hv := congrArg Fin.val h
  simp [acceptS, rejectS] at hv

/-! ## 2. 转移函数与机器 -/

/-- 转移：扫描相位只右移 `d`；命中 `hd` 进 accept；其余结构记号/空白进 reject。
`accept` / `reject` 是 `stay` 自环（`SeqTM.WF`）；未用的保留槽也是 `stay` 自环。 -/
def δ (k : ℕ) (q : Q k) (a : Γ) : Q k × Γ × Dir :=
  if q = acceptS k then (q, a, Dir.stay)
  else if q = rejectS k then (q, a, Dir.stay)
  else if q = startS k then
    match a with
    | none => (rejectS k, a, Dir.stay)
    | some (V2Sym.hd _) => (acceptS k, a, Dir.stay)
    | some (V2Sym.d _) => (startS k, a, Dir.right)
    | some _ => (rejectS k, a, Dir.stay)
  else (q, a, Dir.stay)

/-- **读头符号机**：右扫到 `hd` 即 accept，带子一字不改。 -/
def readHeadTM (k : ℕ) : TM (Q k) Γ where
  start := startS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun _ => none
  δ := δ k

@[simp] theorem run_one (k : ℕ) (c : Cfg (Q k) Γ) :
    (readHeadTM k).run 1 c = (readHeadTM k).step c := rfl

/-! ## 3. 单步展开 -/

theorem not_halted_start (k : ℕ) (L : List Γ) (a : Γ) (R : List Γ) :
    ¬(readHeadTM k).halted ⟨startS k, L, a, R⟩ := by
  show ¬(startS k = acceptS k ∨ startS k = rejectS k)
  simp

theorem step_hd (k : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, some (V2Sym.hd n), R⟩
      = ⟨acceptS k, L, some (V2Sym.hd n), R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem step_d (k : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, some (V2Sym.d n), R⟩
      = ⟨startS k, some (V2Sym.d n) :: L, R.headD none, R.tail⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem step_none (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, none, R⟩
      = ⟨rejectS k, L, none, R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem step_endCfg (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, some V2Sym.endCfg, R⟩
      = ⟨rejectS k, L, some V2Sym.endCfg, R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem step_endSt (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, some V2Sym.endSt, R⟩
      = ⟨rejectS k, L, some V2Sym.endSt, R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem step_startMark (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, some V2Sym.start, R⟩
      = ⟨rejectS k, L, some V2Sym.start, R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem step_st (k : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).step ⟨startS k, L, some (V2Sym.st n), R⟩
      = ⟨rejectS k, L, some (V2Sym.st n), R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem accept_step (k : ℕ) (a : Γ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).step ⟨acceptS k, L, a, R⟩ = ⟨acceptS k, L, a, R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

theorem reject_step (k : ℕ) (a : Γ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).step ⟨rejectS k, L, a, R⟩ = ⟨rejectS k, L, a, R⟩ := by
  simp [readHeadTM, δ, TM.step, TM.halted]

/-! ## 4. 右扫成段（任意终止符号，结构递归） -/

/-- 扫描相位在 `D` 个 `d` 格上右扫，恰好 `D.length + 1` 步后停在终止符号 `t` 上。
左带按反序累积（`embRev D`），读头格 `some t` 原样不动。 -/
theorem scan_ds (k : ℕ) : ∀ (D : List ℕ) (d₀ : ℕ) (L : List Γ) (t : V2Sym) (R : List Γ),
    (readHeadTM k).run (D.length + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some t :: R⟩
      = ⟨startS k, embRev D ++ some (V2Sym.d d₀) :: L, some t, R⟩
  | [], d₀, L, t, R => by
      simp [readHeadTM, δ, TM.step, TM.halted, TM.run]
  | d₁ :: D, d₀, L, t, R => by
      have hstep : (readHeadTM k).step
          ⟨startS k, L, some (V2Sym.d d₀), embD (d₁ :: D) ++ some t :: R⟩
          = ⟨startS k, some (V2Sym.d d₀) :: L, some (V2Sym.d d₁),
              embD D ++ some t :: R⟩ := by
        simp [readHeadTM, δ, TM.step, TM.halted]
      have hrec := scan_ds k D d₁ (some (V2Sym.d d₀) :: L) t R
      calc (readHeadTM k).run ((d₁ :: D).length + 1)
              ⟨startS k, L, some (V2Sym.d d₀), embD (d₁ :: D) ++ some t :: R⟩
          = (readHeadTM k).run (1 + (D.length + 1))
              ⟨startS k, L, some (V2Sym.d d₀), embD (d₁ :: D) ++ some t :: R⟩ := by
              rw [show (d₁ :: D).length + 1 = 1 + (D.length + 1) from by
                simp only [List.length_cons]; omega]
        _ = (readHeadTM k).run (D.length + 1)
              ((readHeadTM k).step
                ⟨startS k, L, some (V2Sym.d d₀), embD (d₁ :: D) ++ some t :: R⟩) := by
              rw [TM.run_add]; simp
        _ = (readHeadTM k).run (D.length + 1)
              ⟨startS k, some (V2Sym.d d₀) :: L, some (V2Sym.d d₁),
                embD D ++ some t :: R⟩ := by
              rw [hstep]
        _ = ⟨startS k, embRev D ++ some (V2Sym.d d₁) :: some (V2Sym.d d₀) :: L,
              some t, R⟩ := hrec
        _ = ⟨startS k, embRev (d₁ :: D) ++ some (V2Sym.d d₀) :: L, some t, R⟩ := by
              simp [embRev, embD, List.reverse_cons, List.append_assoc]

/-! ## 5. 主定理：扫到 `hd`、接受、带子不变 -/

/-- 「扫到」：`D.length + 1` 步后读头正压在 `hd n` 上，状态仍是 `scan`。 -/
theorem readHead_reach (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).run (D.length + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some (V2Sym.hd n) :: R⟩
      = ⟨startS k, embRev D ++ some (V2Sym.d d₀) :: L, some (V2Sym.hd n), R⟩ :=
  scan_ds k D d₀ L (.hd n) R

/-- **主定理 2**（精确配置）：`D.length + 2` 步后
`state = accept`、读头格 = `some (hd n)`、左右带逐字不变。 -/
theorem readHead_run (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).run ((D.length + 1) + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some (V2Sym.hd n) :: R⟩
      = ⟨acceptS k, embRev D ++ some (V2Sym.d d₀) :: L, some (V2Sym.hd n), R⟩ := by
  rw [TM.run_add, readHead_reach]
  exact step_hd k _ n _

/-- **主定理 1**：再走 `1` 步进 accept（共 `D.length + 2` 步），读头停在 `hd` 上。 -/
theorem readHead_find (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    ((readHeadTM k).run ((D.length + 1) + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some (V2Sym.hd n) :: R⟩).state
      = acceptS k := by
  rw [readHead_run]

/-- 读头格就是 `some (hd n)`——载荷 `n` 原样留在带上，下一相位可就地读。 -/
theorem readHead_head_eq (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    ((readHeadTM k).run ((D.length + 1) + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some (V2Sym.hd n) :: R⟩).head
      = some (V2Sym.hd n) := by
  rw [readHead_run]

/-- **主定理 3**：带子（左带反序 ++ 读头格 ++ 右带）逐字不变。 -/
theorem readHead_tape_eq (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    tapeΓ ((readHeadTM k).run ((D.length + 1) + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some (V2Sym.hd n) :: R⟩)
      = tapeΓ (⟨startS k, L, some (V2Sym.d d₀),
          embD D ++ some (V2Sym.hd n) :: R⟩ : Cfg (Q k) Γ) := by
  rw [readHead_run]
  simp [tapeΓ, embRev, List.reverse_append, List.reverse_cons]

/-- 读头本来就在 `hd` 上：`1` 步 accept（无需扫描）。 -/
theorem readHead_hit0 (k : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).run 1 ⟨startS k, L, some (V2Sym.hd n), R⟩
      = ⟨acceptS k, L, some (V2Sym.hd n), R⟩ :=
  step_hd k L n R

/-! ## 6. 拒绝：撞 `endCfg` / 空白 -/

/-- **主定理 4a**：空白格上单步 reject，带子不动。 -/
theorem readHead_reject_blank (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).run 1 ⟨startS k, L, none, R⟩ = ⟨rejectS k, L, none, R⟩ :=
  step_none k L R

/-- **主定理 4b**：右扫 `D` 个 `d` 后撞 `endCfg` ⇒ 第 `D.length + 2` 步 reject；
左右带逐字不变、读头停在 `endCfg` 上。 -/
theorem readHead_reject_endCfg (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).run ((D.length + 1) + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some V2Sym.endCfg :: R⟩
      = ⟨rejectS k, embRev D ++ some (V2Sym.d d₀) :: L, some V2Sym.endCfg, R⟩ := by
  rw [TM.run_add, scan_ds]
  exact step_endCfg k _ _

/-- 拒绝路径的带子不变（同一条 `endCfg` 带子）。 -/
theorem readHead_reject_tape_eq (k : ℕ) (D : List ℕ) (d₀ : ℕ) (L : List Γ) (R : List Γ) :
    tapeΓ ((readHeadTM k).run ((D.length + 1) + 1)
        ⟨startS k, L, some (V2Sym.d d₀), embD D ++ some V2Sym.endCfg :: R⟩)
      = tapeΓ (⟨startS k, L, some (V2Sym.d d₀),
          embD D ++ some V2Sym.endCfg :: R⟩ : Cfg (Q k) Γ) := by
  rw [readHead_reject_endCfg]
  simp [tapeΓ, embRev, List.reverse_append, List.reverse_cons]

/-- 同理：撞 `endSt` / `start` / `st _` 也是单步 reject。 -/
theorem readHead_reject_endSt (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).run 1 ⟨startS k, L, some V2Sym.endSt, R⟩
      = ⟨rejectS k, L, some V2Sym.endSt, R⟩ :=
  step_endSt k L R

theorem readHead_reject_startMark (k : ℕ) (L : List Γ) (R : List Γ) :
    (readHeadTM k).run 1 ⟨startS k, L, some V2Sym.start, R⟩
      = ⟨rejectS k, L, some V2Sym.start, R⟩ :=
  step_startMark k L R

theorem readHead_reject_st (k : ℕ) (L : List Γ) (n : ℕ) (R : List Γ) :
    (readHeadTM k).run 1 ⟨startS k, L, some (V2Sym.st n), R⟩
      = ⟨rejectS k, L, some (V2Sym.st n), R⟩ :=
  step_st k L n R

/-! ## 7. 良形 -/

/-- **主定理 5**：停机态 `δ` 是 `stay` 自环。 -/
theorem readHead_wf (k : ℕ) : SeqTM.WF (readHeadTM k) := by
  intro q a h
  rcases h with h | h
  · subst h; simp [readHeadTM, δ]
  · subst h; simp [readHeadTM, δ]

/-! ## 8. 小测（k = 3，具体值走主定理实例化） -/

example : (readHeadTM 3).run 1
    (⟨startS 3, [], some (V2Sym.hd 5), []⟩ : Cfg (Q 3) Γ)
    = ⟨acceptS 3, [], some (V2Sym.hd 5), []⟩ :=
  readHead_hit0 3 [] 5 []

example : (readHeadTM 3).run 3
    (⟨startS 3, [], some (V2Sym.d 1),
      [some (V2Sym.d 2), some (V2Sym.hd 7), some V2Sym.endCfg]⟩ : Cfg (Q 3) Γ)
    = ⟨acceptS 3, [some (V2Sym.d 2), some (V2Sym.d 1)],
        some (V2Sym.hd 7), [some V2Sym.endCfg]⟩ :=
  readHead_run 3 [2] 1 [] 7 [some V2Sym.endCfg]

example : ((readHeadTM 3).run 2
    (⟨startS 3, [], some (V2Sym.d 1), [some V2Sym.endCfg]⟩ : Cfg (Q 3) Γ)).state
    = rejectS 3 := by
  have h := readHead_reject_endCfg 3 [] 1 [] []
  simpa using congrArg (fun c : Cfg (Q 3) Γ => c.state) h

example : ((readHeadTM 3).run 1
    (⟨startS 3, [], none, []⟩ : Cfg (Q 3) Γ)).state = rejectS 3 := by
  have h := readHead_reject_blank 3 [] []
  simpa using congrArg (fun c : Cfg (Q 3) Γ => c.state) h

/-! ## 9. 公理表 -/

#print axioms readHead_find
#print axioms readHead_run
#print axioms readHead_tape_eq
#print axioms readHead_head_eq
#print axioms readHead_reject_blank
#print axioms readHead_reject_endCfg
#print axioms readHead_reject_tape_eq
#print axioms readHead_wf

end ReadHeadTM
end PvsNP
