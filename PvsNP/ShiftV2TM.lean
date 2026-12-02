import PvsNP.TapeV2
import PvsNP.SeqTM

/-!
# L5w · 真 TM 版挪头机 `shiftLTM` / `shiftRTM`（建在 V2 布局上）

交接卡：`CARD_L5w_挪头机.md`。依赖 `TapeV2`（布局 v2、`encodeV2` / `decodeV2`、
`shiftLeftCells` / `shiftRightCells` 的纯列表改写）与 `TuringMachine` / `SeqTM`（TM 模型、`SeqTM.WF`）。

## 与卡的差异（必须写清）

1. **文件名**：卡写 `PvsNP/ShiftTM.lean`，但该文件已被 E2 线（命名空间 `ShiftTM`，
   「把墙右边整段右移 W 格」）占用。为不动别人的文件，本线改为 `PvsNP/ShiftV2TM.lean`，
   命名空间 `PvsNP.ShiftV2TM`。
2. **`shiftLTM_run` 的规格口径**：真 TM 停机时读头停在**改写的两格之间**（不可能零成本回到
   带首），所以「带子 = `encodeV2 (shiftLeftCfg c)`」按**带子内容**（`tapeΓ`，即
   `左带反序 ++ 读头格 ++ 右带`）陈述，同时给出 `state = accept`。若需要读头回到带首，
   再串一台「回首页」即可（本文件不做，避免无谓的步数开销）。
3. **`shiftLTM_cells_eq` 的口径**：挪头是**两格互换**，格内符号会变，但**格子数**不变。
   本条证明 `SeqTM.cells`（= `left.length + right.length`，与库内同口径）在挪头前后相等。

## 机器（字母表 `Γ = Option V2Sym`）

左移 `shiftLTM`（状态 6 枚）：`go`（读 `start` 右行）→ `first`（看 `start` 右邻：是 `d` 才继续，
否则 `bad`——这保证「无左邻」时拒绝）→ `scan`（右扫 `d`，遇 `hd h` 就地写 `d h` 并左移）→
`swapL`（左邻 `d x` 改写为 `hd x`，进 `done`）→ `done` / `bad`（停机自环）。

右移 `shiftRTM`（状态 6 枚）：`go` → `scan`（右扫 `d`，遇 `hd` 只右移一格、**不写盘**）→
`peek`（右邻是 `d y` 才写 `hd y` 并左移；否则 `bad`，因此「无右邻」时带子不动）→
`fixH`（回到 `hd h` 写 `d h`，进 `done`）→ `done` / `bad`。

两台的 `δ` 在 `done` / `bad` 上都是 `stay` 自环，故 `SeqTM.WF` 成立。

## 判据

零 `sorry` / 零 `admit` / 零新 `axiom` / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

namespace PvsNP
namespace ShiftV2TM

open PvsNP.SimStepExact
open PvsNP.TapeV2

set_option autoImplicit false

/-- 机器字母表：`none` = 空白。 -/
abbrev Γ : Type := Option V2Sym

/-- 状态集（两台机共用）。 -/
inductive St : Type
  | go | first | scan | swapL | peek | fixH | done | bad
  deriving DecidableEq, Repr

/-- 把符号列表提升进 `Option`。 -/
def emb (l : List V2Sym) : List Γ := l.map some

/-- `ℕ` 编号列表 → 数据格列表。 -/
def embD (D : List ℕ) : List Γ := D.map (fun n => (some (V2Sym.d n) : Γ))

/-- 反序的 `d` 数据串（右扫时累积到左边的形态）。 -/
def embRev (D : List ℕ) : List Γ := (embD D).reverse

/-! ## 1. 转移函数与机器 -/

/-- 左移机。 -/
def δL : St → Γ → St × Γ × Dir
  | .go, a => if a = some V2Sym.start then (.first, a, .right) else (.bad, a, .stay)
  | .first, a => match a with
      | some (.d _) => (.scan, a, .stay)
      | _ => (.bad, a, .stay)
  | .scan, a => match a with
      | some (.d _) => (.scan, a, .right)
      | some (.hd h) => (.swapL, some (.d h), .left)
      | _ => (.bad, a, .stay)
  | .swapL, a => match a with
      | some (.d x) => (.done, some (.hd x), .stay)
      | _ => (.bad, a, .stay)
  | .peek, a => (.bad, a, .stay)
  | .fixH, a => (.bad, a, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- 右移机。 -/
def δR : St → Γ → St × Γ × Dir
  | .go, a => if a = some V2Sym.start then (.scan, a, .right) else (.bad, a, .stay)
  | .first, a => (.bad, a, .stay)
  | .scan, a => match a with
      | some (.d _) => (.scan, a, .right)
      | some (.hd _) => (.peek, a, .right)
      | _ => (.bad, a, .stay)
  | .swapL, a => (.bad, a, .stay)
  | .peek, a => match a with
      | some (.d y) => (.fixH, some (.hd y), .left)
      | _ => (.bad, a, .stay)
  | .fixH, a => match a with
      | some (.hd h) => (.done, some (.d h), .stay)
      | _ => (.bad, a, .stay)
  | .done, a => (.done, a, .stay)
  | .bad, a => (.bad, a, .stay)

/-- 左移机（真 TM）。 -/
def shiftLTM : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δL

/-- 右移机（真 TM）。 -/
def shiftRTM : TM St Γ where
  start := .go
  accept := .done
  reject := .bad
  blank := none
  inp := fun _ => none
  δ := δR

/-! ## 2. 带子与规范起跑位 -/

/-- 从「第一格就是 `l` 的第一枚符号」起跑。 -/
def mkCfg (q : St) (l : List V2Sym) : Cfg St Γ :=
  match l with
  | [] => ⟨q, [], none, []⟩
  | a :: t => ⟨q, [], some a, emb t⟩

/-- 整条带子（左带反序 + 读头格 + 右带）。 -/
def tapeΓ {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

@[simp] theorem mkCfg_cons (q : St) (a : V2Sym) (t : List V2Sym) :
    mkCfg q (a :: t) = ⟨q, [], some a, emb t⟩ := rfl

@[simp] theorem tapeΓ_eq {Q : Type} (q : Q) (L : List Γ) (a : Γ) (R : List Γ) :
    tapeΓ (⟨q, L, a, R⟩ : Cfg Q Γ) = L.reverse ++ a :: R := rfl

theorem tapeΓ_length {Q : Type} (c : Cfg Q Γ) :
    (tapeΓ c).length = c.left.length + 1 + c.right.length := by
  simp [tapeΓ]; omega

/-! ## 3. 小工具 -/

@[simp] theorem run_one (M : TM St Γ) (c : Cfg St Γ) : M.run 1 c = M.step c := rfl

@[simp] theorem emb_nil : emb ([] : List V2Sym) = [] := rfl
@[simp] theorem emb_cons (a : V2Sym) (t : List V2Sym) : emb (a :: t) = some a :: emb t := rfl
@[simp] theorem emb_append (l m : List V2Sym) : emb (l ++ m) = emb l ++ emb m := by
  simp [emb]

@[simp] theorem embD_nil : embD ([] : List ℕ) = [] := rfl
@[simp] theorem embD_cons (n : ℕ) (D : List ℕ) : embD (n :: D) = some (V2Sym.d n) :: embD D := rfl
@[simp] theorem embD_single (n : ℕ) : embD [n] = [some (V2Sym.d n)] := rfl
@[simp] theorem embD_append (A B : List ℕ) : embD (A ++ B) = embD A ++ embD B := by
  simp [embD, List.map_append]

@[simp] theorem embRev_nil : embRev ([] : List ℕ) = [] := rfl
@[simp] theorem embRev_eq (D : List ℕ) : embRev D = (embD D).reverse := rfl
@[simp] theorem embRev_reverse (D : List ℕ) : (embRev D).reverse = embD D := by
  simp [embRev]
@[simp] theorem embRev_append_single (D : List ℕ) (n : ℕ) :
    embRev (D ++ [n]) = some (V2Sym.d n) :: embRev D := by
  simp [embRev, List.reverse_append]

/-- `move` 的四个展开式（`rfl` 即得，simp 用）。 -/
@[simp] theorem move_left_cons {Q : Type} (M : TM Q Γ) (s : Q) (b : Γ) (l : List Γ)
    (a : Γ) (r : List Γ) : M.move s (b :: l) a r Dir.left = ⟨s, l, b, a :: r⟩ := rfl

@[simp] theorem move_left_nil {Q : Type} (M : TM Q Γ) (s : Q) (a : Γ) (r : List Γ) :
    M.move s [] a r Dir.left = ⟨s, [], M.blank, a :: r⟩ := rfl

@[simp] theorem move_right_headD {Q : Type} (M : TM Q Γ) (s : Q) (l : List Γ)
    (a : Γ) (R : List Γ) :
    M.move s l a R Dir.right = ⟨s, a :: l, R.headD M.blank, R.tail⟩ := by
  cases R with
  | nil => rfl
  | cons b r => rfl

/-! ## 4. 单步化简 -/

theorem step_go_L (L : List Γ) (R : List Γ) :
    shiftLTM.step ⟨.go, L, some .start, R⟩
      = ⟨.first, some .start :: L, R.headD none, R.tail⟩ := by
  simp [shiftLTM, δL, TM.step, TM.halted]

theorem step_go_R (L : List Γ) (R : List Γ) :
    shiftRTM.step ⟨.go, L, some .start, R⟩
      = ⟨.scan, some .start :: L, R.headD none, R.tail⟩ := by
  simp [shiftRTM, δR, TM.step, TM.halted]

theorem step_first_d (L : List Γ) (n : ℕ) (R : List Γ) :
    shiftLTM.step ⟨.first, L, some (.d n), R⟩ = ⟨.scan, L, some (.d n), R⟩ := by
  simp [shiftLTM, δL, TM.step, TM.halted]

theorem step_first_hd (L : List Γ) (n : ℕ) (R : List Γ) :
    shiftLTM.step ⟨.first, L, some (.hd n), R⟩ = ⟨.bad, L, some (.hd n), R⟩ := by
  simp [shiftLTM, δL, TM.step, TM.halted]

theorem step_scan_d (L : List Γ) (n : ℕ) (R : List Γ) :
    shiftLTM.step ⟨.scan, L, some (.d n), R⟩
      = ⟨.scan, some (.d n) :: L, R.headD none, R.tail⟩ := by
  simp [shiftLTM, δL, TM.step, TM.halted]

theorem step_scan_hd (b : Γ) (L : List Γ) (h : ℕ) (R : List Γ) :
    shiftLTM.step ⟨.scan, b :: L, some (.hd h), R⟩ = ⟨.swapL, L, b, some (.d h) :: R⟩ := by
  simp [shiftLTM, δL, TM.step, TM.halted]

theorem step_swapL_d (L : List Γ) (x : ℕ) (R : List Γ) :
    shiftLTM.step ⟨.swapL, L, some (.d x), R⟩ = ⟨.done, L, some (.hd x), R⟩ := by
  simp [shiftLTM, δL, TM.step, TM.halted]

theorem step_scanR_d (L : List Γ) (n : ℕ) (R : List Γ) :
    shiftRTM.step ⟨.scan, L, some (.d n), R⟩
      = ⟨.scan, some (.d n) :: L, R.headD none, R.tail⟩ := by
  simp [shiftRTM, δR, TM.step, TM.halted]

theorem step_scanR_hd (L : List Γ) (h : ℕ) (R : List Γ) :
    shiftRTM.step ⟨.scan, L, some (.hd h), R⟩
      = ⟨.peek, some (.hd h) :: L, R.headD none, R.tail⟩ := by
  simp [shiftRTM, δR, TM.step, TM.halted]

theorem step_peek_d (b : Γ) (L : List Γ) (y : ℕ) (R : List Γ) :
    shiftRTM.step ⟨.peek, b :: L, some (.d y), R⟩ = ⟨.fixH, L, b, some (.hd y) :: R⟩ := by
  simp [shiftRTM, δR, TM.step, TM.halted]

theorem step_peek_endCfg (b : Γ) (L : List Γ) (R : List Γ) :
    shiftRTM.step ⟨.peek, b :: L, some .endCfg, R⟩ = ⟨.bad, b :: L, some .endCfg, R⟩ := by
  simp [shiftRTM, δR, TM.step, TM.halted]

theorem step_fixH_hd (L : List Γ) (h : ℕ) (R : List Γ) :
    shiftRTM.step ⟨.fixH, L, some (.hd h), R⟩ = ⟨.done, L, some (.d h), R⟩ := by
  simp [shiftRTM, δR, TM.step, TM.halted]

/-! ## 5. 右扫成段引理（两台各一） -/

/-- 左移机：`scan` 态在 `d` 格上右扫，越过 `D` 后停在 `hd`；左带按反序累积。 -/
theorem scan_ds : ∀ (D : List ℕ) (d₀ : ℕ) (L : List Γ) (h : ℕ) (R : List Γ),
    shiftLTM.run (D.length + 1) ⟨.scan, L, some (.d d₀), embD D ++ some (.hd h) :: R⟩
      = ⟨.scan, embRev D ++ some (.d d₀) :: L, some (.hd h), R⟩
  | [], d₀, L, h, R => by
    simp [shiftLTM, δL, TM.step, TM.halted, TM.run]
  | d₁ :: D, d₀, L, h, R => by
    have hstep : shiftLTM.step ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩
        = ⟨.scan, some (.d d₀) :: L, some (.d d₁), embD D ++ some (.hd h) :: R⟩ := by
      simp [shiftLTM, δL, TM.step, TM.halted]
    have hrec := scan_ds D d₁ (some (.d d₀) :: L) h R
    calc shiftLTM.run ((d₁ :: D).length + 1)
            ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩
        = shiftLTM.run (1 + (D.length + 1))
            ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩ := by
            rw [show (d₁ :: D).length + 1 = 1 + (D.length + 1) from by
              simp only [List.length_cons]; omega]
      _ = shiftLTM.run (D.length + 1)
            (shiftLTM.step ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩) := by
            rw [TM.run_add]; simp
      _ = shiftLTM.run (D.length + 1)
            ⟨.scan, some (.d d₀) :: L, some (.d d₁), embD D ++ some (.hd h) :: R⟩ := by
            rw [hstep]
      _ = ⟨.scan, embRev D ++ some (.d d₁) :: some (.d d₀) :: L, some (.hd h), R⟩ := hrec
      _ = ⟨.scan, embRev (d₁ :: D) ++ some (.d d₀) :: L, some (.hd h), R⟩ := by
            simp [embRev, embD, List.reverse_cons]

/-- 右移机：`scan` 态在 `d` 格上右扫，越过 `D` 后停在 `hd`。 -/
theorem scanR_ds : ∀ (D : List ℕ) (d₀ : ℕ) (L : List Γ) (h : ℕ) (R : List Γ),
    shiftRTM.run (D.length + 1) ⟨.scan, L, some (.d d₀), embD D ++ some (.hd h) :: R⟩
      = ⟨.scan, embRev D ++ some (.d d₀) :: L, some (.hd h), R⟩
  | [], d₀, L, h, R => by
    simp [shiftRTM, δR, TM.step, TM.halted, TM.run]
  | d₁ :: D, d₀, L, h, R => by
    have hstep : shiftRTM.step ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩
        = ⟨.scan, some (.d d₀) :: L, some (.d d₁), embD D ++ some (.hd h) :: R⟩ := by
      simp [shiftRTM, δR, TM.step, TM.halted]
    have hrec := scanR_ds D d₁ (some (.d d₀) :: L) h R
    calc shiftRTM.run ((d₁ :: D).length + 1)
            ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩
        = shiftRTM.run (1 + (D.length + 1))
            ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩ := by
            rw [show (d₁ :: D).length + 1 = 1 + (D.length + 1) from by
              simp only [List.length_cons]; omega]
      _ = shiftRTM.run (D.length + 1)
            (shiftRTM.step ⟨.scan, L, some (.d d₀), embD (d₁ :: D) ++ some (.hd h) :: R⟩) := by
            rw [TM.run_add]; simp
      _ = shiftRTM.run (D.length + 1)
            ⟨.scan, some (.d d₀) :: L, some (.d d₁), embD D ++ some (.hd h) :: R⟩ := by
            rw [hstep]
      _ = ⟨.scan, embRev D ++ some (.d d₁) :: some (.d d₀) :: L, some (.hd h), R⟩ := hrec
      _ = ⟨.scan, embRev (d₁ :: D) ++ some (.d d₀) :: L, some (.hd h), R⟩ := by
            simp [embRev, embD, List.reverse_cons]

/-! ## 6. 核心 run：带子形态是 `start · (d 数据串) · hd x · hd h · 其余` -/

/-- 左移核心：`start · Ds · d x · hd h · E` → `start · Ds · hd x · d h · E`，`Ds.length + 5` 步。 -/
theorem shiftL_core (Ds : List ℕ) (x h : ℕ) (E : List Γ) :
    (shiftLTM.run (Ds.length + 5)
        ⟨.go, [], some .start, embD Ds ++ some (.d x) :: some (.hd h) :: E⟩).state = .done ∧
    tapeΓ (shiftLTM.run (Ds.length + 5)
        ⟨.go, [], some .start, embD Ds ++ some (.d x) :: some (.hd h) :: E⟩)
      = some .start :: (embD Ds ++ some (.hd x) :: some (.d h) :: E) := by
  cases Ds with
  | nil =>
    have h1 : shiftLTM.run 1 ⟨.go, [], some .start, some (.d x) :: some (.hd h) :: E⟩
        = ⟨.first, [some .start], some (.d x), some (.hd h) :: E⟩ := by
      rw [run_one]; exact step_go_L [] (some (.d x) :: some (.hd h) :: E)
    have h2 : shiftLTM.run 1 ⟨.first, [some .start], some (.d x), some (.hd h) :: E⟩
        = ⟨.scan, [some .start], some (.d x), some (.hd h) :: E⟩ := by
      rw [run_one]; exact step_first_d [some .start] x (some (.hd h) :: E)
    have h3 : shiftLTM.run 1 ⟨.scan, [some .start], some (.d x), some (.hd h) :: E⟩
        = ⟨.scan, some (.d x) :: [some .start], some (.hd h), E⟩ := by
      rw [run_one]; exact step_scan_d [some .start] x (some (.hd h) :: E)
    have h4 : shiftLTM.run 1 ⟨.scan, some (.d x) :: [some .start], some (.hd h), E⟩
        = ⟨.swapL, [some .start], some (.d x), some (.d h) :: E⟩ := by
      rw [run_one]; exact step_scan_hd (some (.d x)) [some .start] h E
    have h5 : shiftLTM.run 1 ⟨.swapL, [some .start], some (.d x), some (.d h) :: E⟩
        = ⟨.done, [some .start], some (.hd x), some (.d h) :: E⟩ := by
      rw [run_one]; exact step_swapL_d [some .start] x (some (.d h) :: E)
    have hrun : shiftLTM.run 5 ⟨.go, [], some .start, some (.d x) :: some (.hd h) :: E⟩
        = ⟨.done, [some .start], some (.hd x), some (.d h) :: E⟩ := by
      rw [show (5 : ℕ) = 1 + (1 + (1 + (1 + 1))) from rfl]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, h5]
    have hix : ([] : List ℕ).length + 5 = 5 := rfl
    refine ⟨?_, ?_⟩
    · simp only [embD_nil, List.nil_append]; rw [hix, hrun]
    · simp only [embD_nil, List.nil_append]; rw [hix, hrun]
      simp [tapeΓ]
  | cons d₁ Ds =>
    have h1 : shiftLTM.run 1
        ⟨.go, [], some .start, embD (d₁ :: Ds) ++ some (.d x) :: some (.hd h) :: E⟩
        = ⟨.first, [some .start], some (.d d₁), embD Ds ++ some (.d x) :: some (.hd h) :: E⟩ := by
      rw [run_one]
      simp only [embD_cons, List.cons_append]
      exact step_go_L [] (some (.d d₁) :: (embD Ds ++ some (.d x) :: some (.hd h) :: E))
    have h2 : shiftLTM.run 1
        ⟨.first, [some .start], some (.d d₁), embD Ds ++ some (.d x) :: some (.hd h) :: E⟩
        = ⟨.scan, [some .start], some (.d d₁), embD (Ds ++ [x]) ++ some (.hd h) :: E⟩ := by
      rw [run_one, step_first_d]
      simp [embD_append]
    have h3 : shiftLTM.run ((Ds ++ [x]).length + 1)
        ⟨.scan, [some .start], some (.d d₁), embD (Ds ++ [x]) ++ some (.hd h) :: E⟩
        = ⟨.scan, embRev (Ds ++ [x]) ++ some (.d d₁) :: [some .start], some (.hd h), E⟩ :=
      scan_ds (Ds ++ [x]) d₁ [some .start] h E
    have h4 : shiftLTM.run 1
        ⟨.scan, embRev (Ds ++ [x]) ++ some (.d d₁) :: [some .start], some (.hd h), E⟩
        = ⟨.swapL, embRev Ds ++ some (.d d₁) :: [some .start], some (.d x), some (.d h) :: E⟩ := by
      rw [run_one]
      rw [show embRev (Ds ++ [x]) = some (.d x) :: embRev Ds from by simp]
      simpa using
        step_scan_hd (some (.d x)) (embRev Ds ++ some (.d d₁) :: [some .start]) h E
    have h5 : shiftLTM.run 1
        ⟨.swapL, embRev Ds ++ some (.d d₁) :: [some .start], some (.d x), some (.d h) :: E⟩
        = ⟨.done, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd x), some (.d h) :: E⟩ := by
      rw [run_one]; exact step_swapL_d _ x _
    have hrun : shiftLTM.run ((d₁ :: Ds).length + 5)
        ⟨.go, [], some .start, embD (d₁ :: Ds) ++ some (.d x) :: some (.hd h) :: E⟩
        = ⟨.done, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd x), some (.d h) :: E⟩ := by
      rw [show (d₁ :: Ds).length + 5 = 1 + (1 + ((Ds ++ [x]).length + 1 + (1 + 1))) from by
        simp [List.length_append]; omega]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, h5]
    refine ⟨?_, ?_⟩
    · rw [hrun]
    · rw [hrun, tapeΓ_eq]
      simp [List.reverse_append, embD_cons]

/-- 右移核心：`start · Ds · hd h · d y · E` → `start · Ds · d h · hd y · E`，`Ds.length + 4` 步。 -/
theorem shiftR_core (Ds : List ℕ) (h y : ℕ) (E : List Γ) :
    (shiftRTM.run (Ds.length + 4)
        ⟨.go, [], some .start, embD Ds ++ some (.hd h) :: some (.d y) :: E⟩).state = .done ∧
    tapeΓ (shiftRTM.run (Ds.length + 4)
        ⟨.go, [], some .start, embD Ds ++ some (.hd h) :: some (.d y) :: E⟩)
      = some .start :: (embD Ds ++ some (.d h) :: some (.hd y) :: E) := by
  cases Ds with
  | nil =>
    have h1 : shiftRTM.run 1 ⟨.go, [], some .start, some (.hd h) :: some (.d y) :: E⟩
        = ⟨.scan, [some .start], some (.hd h), some (.d y) :: E⟩ := by
      rw [run_one]; exact step_go_R [] (some (.hd h) :: some (.d y) :: E)
    have h2 : shiftRTM.run 1 ⟨.scan, [some .start], some (.hd h), some (.d y) :: E⟩
        = ⟨.peek, some (.hd h) :: [some .start], some (.d y), E⟩ := by
      rw [run_one]; exact step_scanR_hd [some .start] h (some (.d y) :: E)
    have h3 : shiftRTM.run 1 ⟨.peek, some (.hd h) :: [some .start], some (.d y), E⟩
        = ⟨.fixH, [some .start], some (.hd h), some (.hd y) :: E⟩ := by
      rw [run_one]; exact step_peek_d (some (.hd h)) [some .start] y E
    have h4 : shiftRTM.run 1 ⟨.fixH, [some .start], some (.hd h), some (.hd y) :: E⟩
        = ⟨.done, [some .start], some (.d h), some (.hd y) :: E⟩ := by
      rw [run_one]; exact step_fixH_hd [some .start] h (some (.hd y) :: E)
    have hrun : shiftRTM.run 4 ⟨.go, [], some .start, some (.hd h) :: some (.d y) :: E⟩
        = ⟨.done, [some .start], some (.d h), some (.hd y) :: E⟩ := by
      rw [show (4 : ℕ) = 1 + (1 + (1 + 1)) from rfl]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
    have hix : ([] : List ℕ).length + 4 = 4 := rfl
    refine ⟨?_, ?_⟩
    · simp only [embD_nil, List.nil_append]; rw [hix, hrun]
    · simp only [embD_nil, List.nil_append]; rw [hix, hrun]
      simp [tapeΓ]
  | cons d₁ Ds =>
    have h1 : shiftRTM.run 1
        ⟨.go, [], some .start, embD (d₁ :: Ds) ++ some (.hd h) :: some (.d y) :: E⟩
        = ⟨.scan, [some .start], some (.d d₁), embD Ds ++ some (.hd h) :: some (.d y) :: E⟩ := by
      rw [run_one]
      simp only [embD_cons, List.cons_append]
      exact step_go_R [] (some (.d d₁) :: (embD Ds ++ some (.hd h) :: some (.d y) :: E))
    have h2 : shiftRTM.run ((Ds).length + 1)
        ⟨.scan, [some .start], some (.d d₁), embD Ds ++ some (.hd h) :: some (.d y) :: E⟩
        = ⟨.scan, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd h), some (.d y) :: E⟩ :=
      scanR_ds Ds d₁ [some .start] h (some (.d y) :: E)
    have h3 : shiftRTM.run 1
        ⟨.scan, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd h), some (.d y) :: E⟩
        = ⟨.peek, some (.hd h) :: (embRev Ds ++ some (.d d₁) :: [some .start]), some (.d y), E⟩ := by
      rw [run_one]
      simpa using step_scanR_hd (embRev Ds ++ some (.d d₁) :: [some .start]) h (some (.d y) :: E)
    have h4 : shiftRTM.run 1
        ⟨.peek, some (.hd h) :: (embRev Ds ++ some (.d d₁) :: [some .start]), some (.d y), E⟩
        = ⟨.fixH, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd h), some (.hd y) :: E⟩ := by
      rw [run_one]
      exact step_peek_d (some (.hd h)) (embRev Ds ++ some (.d d₁) :: [some .start]) y E
    have h5 : shiftRTM.run 1
        ⟨.fixH, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd h), some (.hd y) :: E⟩
        = ⟨.done, embRev Ds ++ some (.d d₁) :: [some .start], some (.d h), some (.hd y) :: E⟩ := by
      rw [run_one]; exact step_fixH_hd _ h _
    have hrun : shiftRTM.run ((d₁ :: Ds).length + 4)
        ⟨.go, [], some .start, embD (d₁ :: Ds) ++ some (.hd h) :: some (.d y) :: E⟩
        = ⟨.done, embRev Ds ++ some (.d d₁) :: [some .start], some (.d h), some (.hd y) :: E⟩ := by
      rw [show (d₁ :: Ds).length + 4 = 1 + ((Ds).length + 1 + (1 + (1 + 1))) from by
        simp only [List.length_cons]; omega]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, TM.run_add, h4, h5]
    refine ⟨?_, ?_⟩
    · rw [hrun]
    · rw [hrun, tapeΓ_eq]
      simp [List.reverse_append, embD_cons]

/-! ## 7. `encodeV2` 在 `Γ` 里的形态 -/

theorem emb_encodeV2 (c : XCfg) :
    emb (encodeV2 c) = some V2Sym.start :: (embD c.left.reverse ++ some (.hd c.head)
      :: (emb (c.right.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st c.st), some V2Sym.endSt])) := by
  rw [TapeV2.encodeV2_def]
  simp [emb, embD, List.map_append, List.map_map]

theorem tapeΓ_mkCfg (q : St) (l : List V2Sym) (hl : l ≠ []) :
    tapeΓ (mkCfg q l) = emb l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

/-! ## 8. 主定理：左移 / 右移 -/

/-- **左移**：`encodeV2 ⟨x::A, h, R, s⟩` 起跑，`A.length + 5` 步后进 accept，
带子内容 = `encodeV2 ⟨A, x, h::R, s⟩`（恰是 `shiftLeftCfg` 的语义）。 -/
theorem shiftLTM_run (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    (shiftLTM.run (A.length + 5) (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩))).state = .done ∧
    tapeΓ (shiftLTM.run (A.length + 5) (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)))
      = emb (encodeV2 ⟨A, x, h :: R, s⟩) := by
  have hcore := shiftL_core A.reverse x h
    (emb (R.map V2Sym.d) ++ [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])
  have hcfg : mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)
      = ⟨.go, [], some .start, embD A.reverse ++ some (.d x) :: some (.hd h)
          :: (emb (R.map V2Sym.d) ++ [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])⟩ := by
    rw [TapeV2.encodeV2_def]
    simp [mkCfg, emb, embD, List.map_append, List.reverse_cons]
  have hlen : A.length + 5 = A.reverse.length + 5 := by simp
  refine ⟨?_, ?_⟩
  · rw [hcfg, hlen]; exact hcore.1
  · rw [hcfg, hlen, hcore.2, emb_encodeV2]
    simp

/-- **右移**：`encodeV2 ⟨L, h, y::R, s⟩` 起跑，`L.length + 4` 步后进 accept，
带子内容 = `encodeV2 ⟨h::L, y, R, s⟩`（恰是 `shiftRightCfg` 的语义）。 -/
theorem shiftRTM_run (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    (shiftRTM.run (L.length + 4) (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩))).state = .done ∧
    tapeΓ (shiftRTM.run (L.length + 4) (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)))
      = emb (encodeV2 ⟨h :: L, y, R, s⟩) := by
  have hcore := shiftR_core L.reverse h y
    (emb (R.map V2Sym.d) ++ [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])
  have hcfg : mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)
      = ⟨.go, [], some .start, embD L.reverse ++ some (.hd h) :: some (.d y)
          :: (emb (R.map V2Sym.d) ++ [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])⟩ := by
    rw [TapeV2.encodeV2_def]
    simp [mkCfg, emb, embD, List.map_append]
  have hlen : L.length + 4 = L.reverse.length + 4 := by simp
  refine ⟨?_, ?_⟩
  · rw [hcfg, hlen]; exact hcore.1
  · rw [hcfg, hlen, hcore.2, emb_encodeV2]
    simp

/-- 与 `TapeV2.shiftLeftCells` 对齐：真机器落盘的带子 = 纯列表改写的输出。 -/
theorem shiftLTM_agrees (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    shiftLeftCells (encodeV2 ⟨x :: A, h, R, s⟩) = some (encodeV2 ⟨A, x, h :: R, s⟩) ∧
    tapeΓ (shiftLTM.run (A.length + 5) (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)))
      = emb (encodeV2 ⟨A, x, h :: R, s⟩) :=
  ⟨shiftLeft_cells A x h R s, (shiftLTM_run x A R h s).2⟩

/-- 与 `TapeV2.shiftRightCells` 对齐。 -/
theorem shiftRTM_agrees (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    shiftRightCells (encodeV2 ⟨L, h, y :: R, s⟩) = some (encodeV2 ⟨h :: L, y, R, s⟩) ∧
    tapeΓ (shiftRTM.run (L.length + 4) (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)))
      = emb (encodeV2 ⟨h :: L, y, R, s⟩) :=
  ⟨shiftRight_cells L h y R s, (shiftRTM_run L h y R s).2⟩

/-! ## 9. 步数上界与格子数不变 -/

/-- 左移步数上界：`A.length + 5 ≤ 2 * |encodeV2 c| + 5`。 -/
theorem shiftLTM_steps_le (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    A.length + 5 ≤ 2 * (encodeV2 ⟨x :: A, h, R, s⟩).length + 5 := by
  rw [TapeV2.encodeV2_length]; simp only [List.length_cons]; omega

/-- 右移步数上界：`L.length + 4 ≤ 2 * |encodeV2 c| + 4`。 -/
theorem shiftRTM_steps_le (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    L.length + 4 ≤ 2 * (encodeV2 ⟨L, h, y :: R, s⟩).length + 4 := by
  rw [TapeV2.encodeV2_length]; simp only [List.length_cons]; omega

/-- **格数不变**：挪头是两格互换，`SeqTM.cells` 前后相等（用 `encodeV2_length`）。 -/
theorem shiftLTM_cells_eq (x : ℕ) (A R : List ℕ) (h s : ℕ) :
    SeqTM.cells (shiftLTM.run (A.length + 5) (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)))
      = SeqTM.cells (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)) := by
  have hcell : ∀ c : Cfg St Γ, SeqTM.cells c + 1 = (tapeΓ c).length := by
    intro c; simp [SeqTM.cells, tapeΓ]; omega
  have hr := (shiftLTM_run x A R h s).2
  have ht1 := tapeΓ_mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩) (by rw [TapeV2.encodeV2_def]; simp)
  have hlen : (tapeΓ (shiftLTM.run (A.length + 5)
        (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)))).length
      = (tapeΓ (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩))).length := by
    rw [hr, ht1]
    simp only [emb, List.length_map]
    rw [TapeV2.encodeV2_length, TapeV2.encodeV2_length]
    simp only [List.length_cons]; omega
  have h1 := hcell (shiftLTM.run (A.length + 5) (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩)))
  have h2 := hcell (mkCfg .go (encodeV2 ⟨x :: A, h, R, s⟩))
  omega

/-- **格数不变**（右移版）。 -/
theorem shiftRTM_cells_eq (L : List ℕ) (h y : ℕ) (R : List ℕ) (s : ℕ) :
    SeqTM.cells (shiftRTM.run (L.length + 4) (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)))
      = SeqTM.cells (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)) := by
  have hcell : ∀ c : Cfg St Γ, SeqTM.cells c + 1 = (tapeΓ c).length := by
    intro c; simp [SeqTM.cells, tapeΓ]; omega
  have hr := (shiftRTM_run L h y R s).2
  have ht1 := tapeΓ_mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩) (by rw [TapeV2.encodeV2_def]; simp)
  have hlen : (tapeΓ (shiftRTM.run (L.length + 4)
        (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)))).length
      = (tapeΓ (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩))).length := by
    rw [hr, ht1]
    simp only [emb, List.length_map]
    rw [TapeV2.encodeV2_length, TapeV2.encodeV2_length]
    simp only [List.length_cons]; omega
  have h1 := hcell (shiftRTM.run (L.length + 4) (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩)))
  have h2 := hcell (mkCfg .go (encodeV2 ⟨L, h, y :: R, s⟩))
  omega

/-! ## 10. 良形（`SeqTM.WF`） -/

theorem shiftLTM_wf : SeqTM.WF shiftLTM := by
  intro q a hq
  rcases hq with rfl | rfl <;> rfl

theorem shiftRTM_wf : SeqTM.WF shiftRTM := by
  intro q a hq
  rcases hq with rfl | rfl <;> rfl

/-! ## 11. 边界：无左邻 / 无右邻 ⇒ reject，带子不变 -/

/-- **头在最左**（左带为空）：`shiftLTM` 2 步进 reject，带子逐格不变。 -/
theorem shiftLTM_reject_left (h : ℕ) (R : List ℕ) (s : ℕ) :
    (shiftLTM.run 2 (mkCfg .go (encodeV2 ⟨[], h, R, s⟩))).state = .bad ∧
    tapeΓ (shiftLTM.run 2 (mkCfg .go (encodeV2 ⟨[], h, R, s⟩)))
      = tapeΓ (mkCfg .go (encodeV2 ⟨[], h, R, s⟩)) := by
  have hcfg : mkCfg .go (encodeV2 ⟨[], h, R, s⟩)
      = ⟨.go, [], some .start, some (.hd h) :: (emb (R.map V2Sym.d) ++
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])⟩ := by
    rw [TapeV2.encodeV2_def]
    simp [mkCfg, emb]
  have h1 : shiftLTM.run 1
      ⟨.go, [], some .start, some (.hd h) :: (emb (R.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])⟩
      = ⟨.first, [some .start], some (.hd h), emb (R.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ := by
    rw [run_one]; exact step_go_L [] _
  have h2 : shiftLTM.run 1
      ⟨.first, [some .start], some (.hd h), emb (R.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
      = ⟨.bad, [some .start], some (.hd h), emb (R.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ := by
    rw [run_one]; exact step_first_hd [some .start] h _
  have hrun : shiftLTM.run 2 ⟨.go, [], some .start, some (.hd h) :: (emb (R.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt])⟩
      = ⟨.bad, [some .start], some (.hd h), emb (R.map V2Sym.d) ++
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, TM.run_add, h1, h2]
  refine ⟨?_, ?_⟩
  · rw [hcfg, hrun]
  · rw [hcfg, hrun, tapeΓ_eq, tapeΓ_eq]; simp

/-- **头在最右**（右带为空）：`shiftRTM` 在 `L.length + 3` 步内进 reject，带子逐格不变。 -/
theorem shiftRTM_reject_right (L : List ℕ) (h s : ℕ) :
    (shiftRTM.run (L.length + 3) (mkCfg .go (encodeV2 ⟨L, h, [], s⟩))).state = .bad ∧
    tapeΓ (shiftRTM.run (L.length + 3) (mkCfg .go (encodeV2 ⟨L, h, [], s⟩)))
      = tapeΓ (mkCfg .go (encodeV2 ⟨L, h, [], s⟩)) := by
  have hcfg : mkCfg .go (encodeV2 ⟨L, h, [], s⟩)
      = ⟨.go, [], some .start, embD L.reverse ++ some (.hd h) ::
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ := by
    rw [TapeV2.encodeV2_def]
    simp [mkCfg, emb, embD]
  cases hL : L.reverse with
  | nil =>
    have h1 : shiftRTM.run 1
        ⟨.go, [], some .start, embD ([] : List ℕ) ++ some (.hd h) ::
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.scan, [some .start], some (.hd h),
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ := by
      rw [run_one]; exact step_go_R [] _
    have h2 : shiftRTM.run 1
        ⟨.scan, [some .start], some (.hd h),
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.peek, some (.hd h) :: [some .start], some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩ := by
      rw [run_one]; exact step_scanR_hd [some .start] h _
    have h3 : shiftRTM.run 1
        ⟨.peek, some (.hd h) :: [some .start], some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩
        = ⟨.bad, some (.hd h) :: [some .start], some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩ := by
      rw [run_one]
      exact step_peek_endCfg (some (.hd h)) [some .start] (some (.st s) :: [some V2Sym.endSt])
    have hrun : shiftRTM.run 3
        ⟨.go, [], some .start, embD ([] : List ℕ) ++ some (.hd h) ::
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.bad, some (.hd h) :: [some .start], some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩ := by
      rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, TM.run_add, h1, TM.run_add, h2, h3]
    have hix : L.length + 3 = 3 := by
      have hLn : L = [] := List.reverse_eq_nil_iff.mp hL
      rw [hLn]; rfl
    refine ⟨?_, ?_⟩
    · rw [hcfg, hix, hL, hrun]
    · rw [hcfg, hix, hL, hrun, tapeΓ_eq, tapeΓ_eq]
      simp [List.reverse_cons]
  | cons d₁ Ds =>
    have h1 : shiftRTM.run 1
        ⟨.go, [], some .start, embD (d₁ :: Ds) ++ some (.hd h) ::
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.scan, [some .start], some (.d d₁),
          embD Ds ++ some (.hd h) :: [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ := by
      rw [run_one]
      simp only [embD_cons, List.cons_append]
      exact step_go_R [] _
    have h2 : shiftRTM.run (Ds.length + 1)
        ⟨.scan, [some .start], some (.d d₁),
          embD Ds ++ some (.hd h) :: [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.scan, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd h),
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩ :=
      scanR_ds Ds d₁ [some .start] h _
    have h3 : shiftRTM.run 1
        ⟨.scan, embRev Ds ++ some (.d d₁) :: [some .start], some (.hd h),
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.peek, some (.hd h) :: (embRev Ds ++ some (.d d₁) :: [some .start]), some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩ := by
      rw [run_one]
      simpa using step_scanR_hd (embRev Ds ++ some (.d d₁) :: [some .start]) h
        [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]
    have h4 : shiftRTM.run 1
        ⟨.peek, some (.hd h) :: (embRev Ds ++ some (.d d₁) :: [some .start]), some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩
        = ⟨.bad, some (.hd h) :: (embRev Ds ++ some (.d d₁) :: [some .start]), some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩ := by
      rw [run_one]
      exact step_peek_endCfg (some (.hd h)) (embRev Ds ++ some (.d d₁) :: [some .start])
        (some (.st s) :: [some V2Sym.endSt])
    have hrun : shiftRTM.run ((d₁ :: Ds).length + 3)
        ⟨.go, [], some .start, embD (d₁ :: Ds) ++ some (.hd h) ::
          [some V2Sym.endCfg, some (.st s), some V2Sym.endSt]⟩
        = ⟨.bad, some (.hd h) :: (embRev Ds ++ some (.d d₁) :: [some .start]), some .endCfg,
          some (.st s) :: [some V2Sym.endSt]⟩ := by
      rw [show (d₁ :: Ds).length + 3 = 1 + (Ds.length + 1 + (1 + 1)) from by
        simp only [List.length_cons]; omega]
      rw [TM.run_add, h1, TM.run_add, h2, TM.run_add, h3, h4]
    have hix : L.length + 3 = (d₁ :: Ds).length + 3 := by rw [← hL, List.length_reverse]
    refine ⟨?_, ?_⟩
    · rw [hcfg, hix, hL, hrun]
    · rw [hcfg, hix, hL, hrun, tapeΓ_eq, tapeΓ_eq]
      simp [List.reverse_append, embD_cons, List.reverse_cons]

/-! ## 12. 小测（`decide`，非 `native_decide`） -/

example : (shiftLTM.step ⟨.go, [], some .start, some (.d 3) :: some (.hd 7) :: []⟩).state
    = .first := by decide

example : (shiftLTM.step ⟨.first, [some .start], some (.hd 7), []⟩).state = .bad := by decide

example : (shiftRTM.step ⟨.peek, [some (.hd 7)], some (.d 2), []⟩).state = .fixH := by decide

example : (shiftRTM.step ⟨.peek, [some (.hd 7)], some .endCfg, []⟩).state = .bad := by decide

example : (shiftLTM.step ⟨.bad, [], none, []⟩).state = .bad := by decide

example : (shiftLTM.step ⟨.done, [], none, []⟩).state = .done := by decide

end ShiftV2TM
end PvsNP
