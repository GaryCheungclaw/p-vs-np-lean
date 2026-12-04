import PvsNP.Composite
import PvsNP.SymMap
import PvsNP.CounterSim
import PvsNP.Reindex

/-!
# N53 有限状态布局：标尺机、有限状态搬运、字母表桥

N52（`PvsNP/Composite.lean` §5.3–§5.5）把 `InitLapData s` 的缺口精确到两条：

1. `layM : TM (LayQ k m) (Cell k m)` 的**状态里带 `n`**（`LayQ` 有 `ℕ` 字段），
   有限性装不进 `N : TM (Fin K) (Fin M')`；
2. `ctrM : TM CState CAlpha` 与 `spM : TM (SpQ k m) (Cell k m)` **字母表不同型**，
   `⨾` 在类型层面接不上。

本文件按 N53 任务单的四步做，**每一档都编译自检**、零 sorry / 零 admit / 零新增 axiom：

* **§1 标尺机 `rulerTM`**：把 `n` 从状态搬到带上（把输入 `a^n` 原地写成 `n` 个 unary 标尺
  `m`），证**全称** `ruler_run`：`2n+2` 步后 `⟨done, [], bl, m^n ++ [bl]⟩`，带长 `n+1`，
  状态集 `RQ` 只有 4 个元素（`ruler_card`）并且**与 `n` 无关**——这正是 `layM` 缺的东西。
* **§2 有限状态化**：
  * `layQ_infinite`：`LayQ k m` 是**无限**类型（`pad` 给出 `ℕ ↪ LayQ`），
    所以 `layM` 永远不可能装进 `Fin K` —— 这是 N52 §5.5 诊断的**机器化证明**；
  * `finState_run`：反向的通用工具——**任何**有限状态机都能按 `Fintype.equivFin`
    贴标签搬成 `TM (Fin K) Γ` 而 `run` 一字不差；
  * `padF` + `padF_run`：把"状态里数 `k` 步"换成"带上 `k` 个 unary 垫格"，
    **代价完全相同**（`k` 个垫格 ⇒ `k+1` 步）——这就是"把计数器搬到带上一格都不多花"的样板。
    因此 `layM` 各个 `ℕ` 计数器（`rem/tot/steps`）都可以用**地标行走**在同一代价下替换
    （每个计数器都是"到某个地标的距离"），全称 `layF_run` 的剩余工作见 §2.3/§2.4。
* **§3 字母表桥**：
  * `card_Cell` / `card_CAlpha`：`|Cell k m| = k+m+2`、`|CAlpha| = 4`；
  * `no_injective_of_card_lt`：`k+m+2 > 4` 时**不存在**单射 `Cell k m → CAlpha`。
    这把 N52 说的"独立工程"变成**精确的不可能性**：`k=m=2`（6 个符号）压不进 4 个符号。
    要接 `ctrM` 必须先把 `CAlpha` 扩到 ≥ 6 个符号（或做分块编码，代价是带长 ×k）；
  * 唯一**恰好**可行的情形 `k+m = 2`：给出 `k=m=1` 的双射 `cellCAlphaEquiv`，
    往返 `dec_enc`、带长一格不差 `encCfg_len`、以及 `mapSym` 的 `run` 等式
    `cellToCAlphaTM_run`（`Cfg.mapSym` 就是编码机，`TM.mapSym` 就是编码后的机器）。
* **§4 接线**：`padF.mapSym e ⨾ (spM M one zero).mapSym e ⨾ ctrM` 类型成立（`def composed`），
  其中 `padF` 是真有限状态机、`e : Cell 1 1 → CAlpha` 是真单射。
* **§5 `#eval`**：标尺步数 / 带长 / 状态数、卡片数、桥往返、垫格步数，逐条数字。

零 sorry / 零 admit / 零新增 axiom；只新建本文件；未改任何已有文件。
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace PvsNP

/-! ## §0 两个通用小引理 -/

/-- `run 1 = step`（`run` 的定义展开）。 -/
theorem run_one {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    M.run 1 c = M.step c := rfl

/-- `replicate k a ++ a :: l = a :: (replicate k a ++ l)`。 -/
theorem rep_cons_app {α : Type} (k : ℕ) (a : α) (l : List α) :
    List.replicate k a ++ a :: l = a :: (List.replicate k a ++ l) := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

/-! ## §1 标尺机 `rulerTM`

字母表 3 个符号：`a`（输入）、`m`（标尺 mark）、`bl`（空白）。
状态 4 个：`go`（右行到带尾）、`wr`（左行把 `a` 逐个改写成 `m`）、`done`（接受）、
`bad`（拒绝）。`go` 在空白上转 `wr` 并向左；`wr` 在空白上转 `done`。

**关键点**：`RQ` 与输入长度无关（`ruler_card : card RQ = 4`），计数完全落在带上
（出口带 `m^n ++ [bl]`，带长 `n+1`）。 -/

/-- 标尺机字母表。 -/
inductive RG where
  | a
  | m
  | bl
  deriving DecidableEq, Repr

/-- `RG ≃ Fin 3`（显式，避免 `deriving Fintype` 的 `Finset` 归约噪声）。 -/
def rgEquivFin3 : RG ≃ Fin 3 where
  toFun | .a => 0 | .m => 1 | .bl => 2
  invFun | 0 => .a | 1 => .m | _ => .bl
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance : Fintype RG := Fintype.ofEquiv _ rgEquivFin3.symm

/-- 标尺机状态（固定 4 个，与 `n` 无关）。 -/
inductive RQ where
  | go
  | wr
  | done
  | bad
  deriving DecidableEq, Repr

/-- `RQ ≃ Fin 4`。 -/
def rqEquivFin4 : RQ ≃ Fin 4 where
  toFun | .go => 0 | .wr => 1 | .done => 2 | .bad => 3
  invFun | 0 => .go | 1 => .wr | 2 => .done | _ => .bad
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance : Fintype RQ := Fintype.ofEquiv _ rqEquivFin4.symm

/-- 转移表：右行读 `a` 直走；读 `bl` 转左行；左行把 `a` 改写成 `m`；左行读 `bl` 停。 -/
def rDelta : RQ → RG → RQ × RG × Dir
  | .go, .a => (.go, .a, Dir.right)
  | .go, .bl => (.wr, .bl, Dir.left)
  | .wr, .a => (.wr, .m, Dir.left)
  | .wr, .bl => (.done, .bl, Dir.stay)
  | _, _ => (.bad, .bl, Dir.stay)

/-- **标尺机**。输入 `Bool` 全部映射到 `a`（标尺只数长度；`inp` 是否单射与本机无关）。 -/
def rulerTM : TM RQ RG where
  start := .go
  accept := .done
  reject := .bad
  blank := .bl
  inp := fun _ => .a
  δ := rDelta

/-- 状态数 4：状态集与 `n` 无关。 -/
theorem ruler_card : Fintype.card RQ = 4 := by
  rw [Fintype.card_congr rqEquivFin4]
  simp

/-- `go` 相：从格 0（头在 `a`）右行，读完 `k` 个 `a` 后头落在空白上，左栈累计 `k+1` 个 `a`。 -/
theorem ruler_go (k : ℕ) (l : List RG) :
    rulerTM.run (k + 1) ⟨RQ.go, l, RG.a, List.replicate k RG.a⟩
      = ⟨RQ.go, List.replicate (k + 1) RG.a ++ l, RG.bl, []⟩ := by
  induction k generalizing l with
  | zero =>
    simp [TM.run, TM.step, TM.halted, rulerTM, rDelta, TM.move]
  | succ k ih =>
    have hstep : rulerTM.step ⟨RQ.go, l, RG.a, List.replicate (k + 1) RG.a⟩
        = ⟨RQ.go, RG.a :: l, RG.a, List.replicate k RG.a⟩ := by
      simp [TM.step, TM.halted, rulerTM, rDelta, TM.move, List.replicate_succ]
    rw [TM.run, hstep, ih (RG.a :: l)]
    simp [List.replicate_succ, rep_cons_app]

/-- `wr` 相：头在 `a`、左栈恰有 `k` 个 `a`；左行把 `k` 个 `a` 全改写成 `m`。 -/
theorem ruler_wr (k : ℕ) (r : List RG) :
    rulerTM.run k ⟨RQ.wr, List.replicate k RG.a, RG.a, r⟩
      = ⟨RQ.wr, [], RG.a, List.replicate k RG.m ++ r⟩ := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hstep : rulerTM.step ⟨RQ.wr, List.replicate (k + 1) RG.a, RG.a, r⟩
        = ⟨RQ.wr, List.replicate k RG.a, RG.a, RG.m :: r⟩ := by
      simp [TM.step, TM.halted, rulerTM, rDelta, TM.move, List.replicate_succ]
    rw [TM.run, hstep, ih (RG.m :: r)]
    simp [List.replicate_succ, rep_cons_app]

/-- **全称 `ruler_run`**：`n` 个 `a` 的输入，`2n+2` 步后变成 `m^n ++ [bl]`，头在空白。 -/
theorem ruler_run (n : ℕ) :
    rulerTM.run (2 * n + 2) (rulerTM.init (List.replicate n true))
      = ⟨RQ.done, [], RG.bl, List.replicate n RG.m ++ [RG.bl]⟩ := by
  cases n with
  | zero =>
    have h : rulerTM.run 2 ⟨RQ.go, [], RG.bl, []⟩ = ⟨RQ.done, [], RG.bl, [RG.bl]⟩ := by
      decide
    simpa [TM.init, rulerTM] using h
  | succ k =>
    have hinit : rulerTM.init (List.replicate (k + 1) true)
        = ⟨RQ.go, [], RG.a, List.replicate k RG.a⟩ := by
      simp [TM.init, rulerTM, List.replicate_succ, List.map_replicate]
    rw [hinit]
    -- go 相：(k+1) 步
    rw [show 2 * (k + 1) + 2 = (k + 1) + (1 + k + 2) by ring, TM.run_add, ruler_go k []]
    -- 1 步转 wr
    have hstep1 : rulerTM.step
        ⟨RQ.go, List.replicate (k + 1) RG.a ++ [], RG.bl, []⟩
        = ⟨RQ.wr, List.replicate k RG.a, RG.a, [RG.bl]⟩ := by
      simp [TM.step, TM.halted, rulerTM, rDelta, TM.move, List.replicate_succ]
    rw [show 1 + k + 2 = 1 + (k + 2) by ring, TM.run_add, run_one, hstep1]
    -- wr 相：k 步
    rw [TM.run_add, ruler_wr k [RG.bl]]
    -- 收尾 2 步
    have hstep2 : rulerTM.step ⟨RQ.wr, [], RG.a, List.replicate k RG.m ++ [RG.bl]⟩
        = ⟨RQ.wr, [], RG.bl, RG.m :: (List.replicate k RG.m ++ [RG.bl])⟩ := by
      simp [TM.step, TM.halted, rulerTM, rDelta, TM.move]
    have hstep3 : rulerTM.step ⟨RQ.wr, [], RG.bl, RG.m :: (List.replicate k RG.m ++ [RG.bl])⟩
        = ⟨RQ.done, [], RG.bl, RG.m :: (List.replicate k RG.m ++ [RG.bl])⟩ := by
      simp [TM.step, TM.halted, rulerTM, rDelta, TM.move]
    rw [show (2 : ℕ) = 1 + 1 by rfl, TM.run_add]
    simp only [run_one, hstep2, hstep3]
    simp [List.replicate_succ]

/-- 出口带长：`n+1`（`n` 个标尺格 + 1 个空白格）。 -/
theorem ruler_tape_len (n : ℕ) : (List.replicate n RG.m ++ [RG.bl]).length = n + 1 := by
  simp

/-- **标尺完成时机器已停机**（接受态）。 -/
theorem ruler_halted (n : ℕ) :
    rulerTM.halted (rulerTM.run (2 * n + 2) (rulerTM.init (List.replicate n true))) := by
  rw [ruler_run n]
  exact Or.inl rfl

/-! ## §2 有限状态化

### 2.1 `layM` 不是有限状态机（机器化）

`LayQ k m` 的 `pad` 构造子带一个 `ℕ`，于是 `n ↦ pad n done` 是单射 `ℕ → LayQ`。 -/

/-- **`LayQ` 无限**：`pad` 给出单射 `ℕ ↪ LayQ k m`。 -/
theorem layQ_infinite (k m : ℕ) : Infinite (LayQ k m) :=
  Infinite.of_injective (fun n : ℕ => LayQ.pad n (.done : LayQ k m))
    (by
      intro a b h
      exact (LayQ.pad.inj h).1)

/-- 因此 `LayQ` 上**不可能**有 `Fintype` 实例：`Fintype` 与 `Infinite` 不相容。 -/
theorem layQ_no_fintype (k m : ℕ) (F : Fintype (LayQ k m)) : False := by
  haveI : Infinite (LayQ k m) := layQ_infinite k m
  haveI : Fintype (LayQ k m) := F
  exact Infinite.false (α := LayQ k m) inferInstance

/-- **反向工具**：任何有限状态机都能贴标签搬成 `TM (Fin K) Γ`，`run` 一字不差。 -/
theorem finState_run {Q Γ : Type} [Fintype Q] [DecidableEq Q] (M : TM Q Γ)
    (t : ℕ) (c : Cfg Q Γ) :
    (M.reindex (Fintype.equivFin Q)).run t (c.reindex (Fintype.equivFin Q))
      = (M.run t c).reindex (Fintype.equivFin Q) :=
  TM.reindex_run (Fintype.equivFin Q) M t c

/-! ### 2.2 垫步有限化 `padF`：状态计数器 → 带上 unary 计数器，代价**一模一样**

`layM` 的 `pad s next` 是"原地 `stay` `s` 步"。有限版本把 `s` 写成带上的 `s` 个
`Cell.sep` 垫格（尾随一个 `blank` 作终止符），头右行读掉垫格再 1 步进 `done`：
`s+1` 步。**一个计数器搬到带上不多花一步**。 -/

/-- 垫步机状态。 -/
inductive PadQ where
  | go
  | done
  | bad
  deriving DecidableEq, Repr

/-- `PadQ ≃ Fin 3`。 -/
def padEquivFin3 : PadQ ≃ Fin 3 where
  toFun | .go => 0 | .done => 1 | .bad => 2
  invFun | 0 => .go | 1 => .done | _ => .bad
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

instance : Fintype PadQ := Fintype.ofEquiv _ padEquivFin3.symm

/-- 垫步机转移：踩 `sep` 右行；踩 `blank` 停。 -/
def padDelta : PadQ → Cell 1 1 → PadQ × Cell 1 1 × Dir
  | .go, .sep => (.go, .sep, Dir.right)
  | .go, .blank => (.done, .blank, Dir.stay)
  | _, _ => (.bad, .blank, Dir.stay)

/-- **垫步机**（有限状态，字母表 `Cell 1 1`，与 `spM` 同型）。 -/
def padF : TM PadQ (Cell 1 1) where
  start := .go
  accept := .done
  reject := .bad
  blank := .blank
  inp := fun _ => .sep
  δ := padDelta

/-- 空垫步：1 步（`layM.pad 0 next` 的 `stay 0` + `next`）。 -/
theorem padF_run_zero (l : List (Cell 1 1)) :
    padF.run 1 ⟨PadQ.go, l, Cell.blank, []⟩ = ⟨PadQ.done, l, Cell.blank, []⟩ := by
  simp [TM.run, TM.step, TM.halted, padF, padDelta, TM.move]

/-- **`padF_run`**：`p+1` 个垫格 ⇒ `p+2` 步（`p+1` 个 `stay` + 1 步 `next`）。 -/
theorem padF_run (p : ℕ) (l : List (Cell 1 1)) :
    padF.run (p + 2) ⟨PadQ.go, l, Cell.sep, List.replicate p Cell.sep ++ [Cell.blank]⟩
      = ⟨PadQ.done, List.replicate (p + 1) Cell.sep ++ l, Cell.blank, []⟩ := by
  induction p generalizing l with
  | zero =>
    simp [TM.run, TM.step, TM.halted, padF, padDelta, TM.move]
  | succ p ih =>
    have hstep : padF.step
        ⟨PadQ.go, l, Cell.sep, List.replicate (p + 1) Cell.sep ++ [Cell.blank]⟩
        = ⟨PadQ.go, Cell.sep :: l, Cell.sep, List.replicate p Cell.sep ++ [Cell.blank]⟩ := by
      simp [TM.step, TM.halted, padF, padDelta, TM.move, List.replicate_succ]
    rw [TM.run, hstep, ih (Cell.sep :: l)]
    simp [List.replicate_succ, rep_cons_app]

/-- **`layM` 的 `pad` 相位本身就是有限可替换的**：`layM` 的 `.pad s next` 状态
`run (s+1)` 步后恰好落到 `next`，带子一格不动 —— 与 `padF_run` 的 `s+1` 步**同价**，
所以 §2.2 的替换在 `layM` 里是逐字可用的（不是只对玩具机）。 -/
theorem layM_pad_run {k m : ℕ} (n : ℕ) (st0 : Fin k) (zero one : Fin m)
    (d : Bool → Fin m) (s : ℕ) (next : LayQ k m)
    (l : List (Cell k m)) (a : Cell k m) (r : List (Cell k m)) :
    (layM n st0 zero one d).run (s + 1) ⟨LayQ.pad s next, l, a, r⟩
      = ⟨next, l, a, r⟩ := by
  induction s with
  | zero =>
    simp [TM.run, TM.step, TM.halted, TM.move, layM, layDelta]
  | succ s ih =>
    have hstep : (layM n st0 zero one d).step ⟨LayQ.pad (s + 1) next, l, a, r⟩
        = ⟨LayQ.pad s next, l, a, r⟩ := by
      simp [TM.step, TM.halted, TM.move, layM, layDelta]
    rw [TM.run, hstep]
    exact ih

/-! ### 2.3 地标观察（设计依据，写下来免得下一轮重新想）

`layM` 的每一个 `ℕ` 计数器都是**到某个地标的距离**，不是自由计数：

| 状态 | 计数器 | 地标 |
|---|---|---|
| `go rem j n` | 右行 `rem` 格 | 目标格 = 已摊区右端的标记格 + 2 |
| `back steps next` | 左行 `steps` 格 | 格 0 的 `Cell.st` |
| `sh c steps next` | 右行 `steps` 格 | 右端界 `Cell.sep` |
| `insR rem tot` | 右行 `rem` 格 | 带尾 `blank` |
| `pad s` | `stay s` | §2.2 已给出**等代价**替换（`s` 个垫格 = `s+1` 步） |

所以 `layF` 可以**保持 `laySteps` 一字不差**（不是只能拿数量级），只要把每个计数状态
换成"走到地标"。本文件只做了 `pad`（§2.2）；其余四个行走相的等代价替换是**纯机械**的
（`go`/`back`/`sh`/`insR` 与 §1 的 `ruler_go`/`ruler_wr` 同构），
但每个相都要一条"带形不变"的引理，合计约 20 条、每条 15–40 行。
本文件 4 小时预算内**不宣称** `layF_run` 全称；§2.4 把缺的引理列成精确清单。 -/

/-- §2.4 **剩余缺口清单**（只是文字记录，不声称已证）。 -/
def layF_Gaps : List String :=
  [ "go_walk：从标记格右行 2 格到下一个未摊格（带形 = 已摊区 ++ 未摊区）",
    "sh_carry：把当前格符号右移一格、进位扫到 sep（带形 = 数据段 ++ [sep]）",
    "back_home：左行到 Cell.st 停（带形 = st :: sep :: 已摊区）",
    "ins_left：在格 0 插入 st/sep 的右移进位（带形 = st :: sep :: 输入）",
    "phase_stitch：pad → insR → go → mk/sh/push → back 的 n 轮拼接（对齐 laySteps 的四段和）" ]

/-! ## §3 字母表桥 `Cell 1 1 ↔ CAlpha`

先证**不可能性**的精确形状，再给出唯一可行的双射。 -/

/-- `Cell k m` 与 `(Fin k ⊕ Fin m) ⊕ Fin 2` 的双射（`sep`↦0、`blank`↦1）。 -/
def cellEquivSum (k m : ℕ) : Cell k m ≃ (Fin k ⊕ Fin m) ⊕ Fin 2 where
  toFun
    | .st q => .inl (.inl q)
    | .sy a => .inl (.inr a)
    | .sep => .inr 0
    | .blank => .inr 1
  invFun
    | .inl (.inl q) => .st q
    | .inl (.inr a) => .sy a
    | .inr 0 => .sep
    | .inr 1 => .blank
  left_inv := by
    intro x
    cases x with
    | st q => rfl
    | sy a => rfl
    | sep => rfl
    | blank => rfl
  right_inv := by
    intro x
    rcases x with (q | a) | i
    · rfl
    · rfl
    · fin_cases i <;> rfl

/-- `CAlpha` 与 `Fin 4` 的双射。 -/
def cAlphaEquivFin4 : Ctr.CAlpha ≃ Fin 4 where
  toFun
    | .b0 => 0
    | .b1 => 1
    | .sep => 2
    | .mark => 3
  invFun
    | 0 => .b0
    | 1 => .b1
    | 2 => .sep
    | _ => .mark
  left_inv := by
    intro x
    cases x <;> rfl
  right_inv := by
    intro x
    fin_cases x <;> rfl

/-- `Cell k m` 是有限类型（基数 `k+m+2`；`Cell` 原文件只 derive 了 `DecidableEq`）。 -/
instance instFintypeCell (k m : ℕ) : Fintype (Cell k m) :=
  Fintype.ofEquiv _ (cellEquivSum k m).symm

/-- `CAlpha` 是有限类型（4 个符号）。 -/
instance instFintypeCAlpha : Fintype Ctr.CAlpha :=
  Fintype.ofEquiv _ cAlphaEquivFin4.symm

/-- `Cell k m` 的基数：`k + m + 2`。 -/
theorem card_Cell (k m : ℕ) : Fintype.card (Cell k m) = k + m + 2 := by
  rw [Fintype.card_congr (cellEquivSum k m)]
  simp [Fintype.card_sum, Nat.add_assoc]

/-- `CAlpha` 的基数：4。 -/
theorem card_CAlpha : Fintype.card Ctr.CAlpha = 4 := by
  rw [Fintype.card_congr cAlphaEquivFin4]
  simp

/-- 基数不等式 ⇒ 无单射（鸽笼）。 -/
theorem no_injective_of_card_lt {α β : Type} [Fintype α] [Fintype β]
    (h : Fintype.card β < Fintype.card α) :
    ¬ ∃ f : α → β, Function.Injective f := by
  rintro ⟨f, hf⟩
  exact absurd (Fintype.card_le_of_injective f hf) (Nat.not_le.mpr h)

/-- **`k = m = 2` 时桥不存在**：`6` 个符号压不进 `4` 个符号。 -/
theorem no_bridge_cell22 :
    ¬ ∃ f : Cell 2 2 → Ctr.CAlpha, Function.Injective f := by
  apply no_injective_of_card_lt
  rw [card_Cell, card_CAlpha]
  norm_num

/-- **`k = m = 1` 恰好可行**（`1+1+2 = 4`）：`Cell 1 1` 只有 4 个元素。 -/
theorem card_Cell11 : Fintype.card (Cell 1 1) = 4 := by
  rw [card_Cell]

/-! ### 3.1 `k = m = 1` 的显式双射与往返 -/

/-- 编码：`st ↦ mark`、`sy ↦ b1`、`sep ↦ sep`、`blank ↦ b0`。 -/
def c11ToCAlpha : Cell 1 1 → Ctr.CAlpha
  | .st _ => .mark
  | .sy _ => .b1
  | .sep => .sep
  | .blank => .b0

/-- 解码（编码的逆）。 -/
def cAlphaToC11 : Ctr.CAlpha → Cell 1 1
  | .mark => .st 0
  | .b1 => .sy 0
  | .sep => .sep
  | .b0 => .blank

/-- `cAlphaToC11 ∘ c11ToCAlpha = id`。 -/
theorem c11_left_inv (c : Cell 1 1) : cAlphaToC11 (c11ToCAlpha c) = c := by
  cases c with
  | st q => exact congrArg Cell.st (Subsingleton.elim (0 : Fin 1) q)
  | sy a => exact congrArg Cell.sy (Subsingleton.elim (0 : Fin 1) a)
  | sep => rfl
  | blank => rfl

/-- `c11ToCAlpha ∘ cAlphaToC11 = id`。 -/
theorem c11_right_inv (c : Ctr.CAlpha) : c11ToCAlpha (cAlphaToC11 c) = c := by
  cases c <;> rfl

/-- **双射** `Cell 1 1 ≃ CAlpha`。 -/
def cellCAlphaEquiv : Cell 1 1 ≃ Ctr.CAlpha where
  toFun := c11ToCAlpha
  invFun := cAlphaToC11
  left_inv := c11_left_inv
  right_inv := c11_right_inv

/-- 编码单射。 -/
theorem c11ToCAlpha_injective : Function.Injective c11ToCAlpha :=
  cellCAlphaEquiv.injective

/-- 解码单射。 -/
theorem cAlphaToC11_injective : Function.Injective cAlphaToC11 := by
  intro a b h
  rw [← c11_right_inv a, ← c11_right_inv b, h]

/-! ### 3.2 配置级编码：`Cfg.mapSym` 就是编解码机

`TM` 的带字母表是机器类型的一部分——**没有**哪台机器能"把 `Γ` 换成 `Γ'`"（δ 的
返回类型里就是 `Γ`）。所以字母表桥的正确形态是 `Cfg.mapSym`（配置级编码）+
`TM.mapSym`（机器级 transport）：`Cell 1 1 → CAlpha` 过 `mapSym` 之后，
`run` 的每一步都同步、**带长一格不差**（`mapSym_space`、`encCfg_len`）。 -/

/-- `Cell k m` 非空（`mapSym` 的 `[Nonempty Γ]` 参数用）。 -/
instance instNonemptyCell (k m : ℕ) : Nonempty (Cell k m) := ⟨.sep⟩

/-- `CAlpha` 非空。 -/
instance instNonemptyCAlpha : Nonempty Ctr.CAlpha := ⟨.b0⟩

/-- 编码机（配置级）：逐格过 `c11ToCAlpha`。 -/
def encCfg {Q : Type} (c : Cfg Q (Cell 1 1)) : Cfg Q Ctr.CAlpha := c.mapSym c11ToCAlpha

/-- 解码机（配置级）：逐格过 `cAlphaToC11`。 -/
def decCfg {Q : Type} (c : Cfg Q Ctr.CAlpha) : Cfg Q (Cell 1 1) := c.mapSym cAlphaToC11

/-- 配置级编码的 `mapSym` 复合律。 -/
theorem Cfg.mapSym_comp {Q : Type} {Γ₁ Γ₂ Γ₃ : Type} (e : Γ₁ → Γ₂) (e' : Γ₂ → Γ₃)
    (c : Cfg Q Γ₁) :
    (c.mapSym e).mapSym e' = c.mapSym (fun x => e' (e x)) := by
  simp [Cfg.mapSym, List.map_map, Function.comp_def]

/-- `mapSym` 用 `id` 不动。 -/
theorem Cfg.mapSym_id {Q Γ : Type} (c : Cfg Q Γ) : c.mapSym id = c := by
  simp [Cfg.mapSym]

/-- **往返**：解码 ∘ 编码 = 原配置。 -/
theorem dec_enc {Q : Type} (c : Cfg Q (Cell 1 1)) : decCfg (encCfg c) = c := by
  unfold decCfg encCfg
  rw [Cfg.mapSym_comp]
  have h : (fun x => cAlphaToC11 (c11ToCAlpha x)) = id := funext c11_left_inv
  rw [h, Cfg.mapSym_id]

/-- **带长一格不差**：编码前后 `left/right` 长度、`space` 全相同。 -/
theorem encCfg_len {Q : Type} (c : Cfg Q (Cell 1 1)) :
    (encCfg c).left.length = c.left.length ∧
    (encCfg c).right.length = c.right.length ∧
    (encCfg c).space = c.space := by
  refine ⟨?_, ?_, ?_⟩
  · simp [encCfg, Cfg.mapSym]
  · simp [encCfg, Cfg.mapSym]
  · simp [Cfg.space, encCfg, Cfg.mapSym]

/-- **机器级桥**：把 `Cell 1 1` 上的机器搬到 `CAlpha` 上（δ 先解码再编码）。 -/
noncomputable def cellToCAlphaTM {Q : Type} [DecidableEq Q] (M : TM Q (Cell 1 1)) : TM Q Ctr.CAlpha :=
  M.mapSym c11ToCAlpha

/-- **机器级桥（反向）**：`CAlpha` 上的机器搬回 `Cell 1 1`。 -/
noncomputable def cAlphaToCellTM {Q : Type} [DecidableEq Q] (M : TM Q Ctr.CAlpha) : TM Q (Cell 1 1) :=
  M.mapSym cAlphaToC11

/-- **`run` 等式**：桥上的轨迹 = 原轨迹的逐格编码（`mapSym_run` 的直接实例）。 -/
theorem cellToCAlphaTM_run {Q : Type} [DecidableEq Q] (M : TM Q (Cell 1 1))
    (t : ℕ) (c : Cfg Q (Cell 1 1)) :
    (cellToCAlphaTM M).run t (encCfg c) = encCfg (M.run t c) :=
  @mapSym_run Q _ (Cell 1 1) Ctr.CAlpha _ _ c11ToCAlpha c11ToCAlpha_injective M t c

/-- 反向 `run` 等式。 -/
theorem cAlphaToCellTM_run {Q : Type} [DecidableEq Q] (M : TM Q Ctr.CAlpha)
    (t : ℕ) (c : Cfg Q Ctr.CAlpha) :
    (cAlphaToCellTM M).run t (decCfg c) = decCfg (M.run t c) :=
  @mapSym_run Q _ Ctr.CAlpha (Cell 1 1) _ _ cAlphaToC11 cAlphaToC11_injective M t c

/-- `init` 与配置级编码对齐。 -/
theorem init_eq_encInit {Q : Type} [DecidableEq Q] (M : TM Q (Cell 1 1)) (x : List Bool) :
    (cellToCAlphaTM M).init x = encCfg (M.init x) := by
  unfold cellToCAlphaTM encCfg
  exact @mapSym_init Q _ (Cell 1 1) Ctr.CAlpha _ _ c11ToCAlpha M x

/-- **从初始格局起的整条 `run` 等式**：编码后的机器在 `encCfg (M.init x)` 上跑 `t` 步
= 原机器从 `M.init x` 跑 `t` 步的逐格编码。 -/
theorem cellToCAlphaTM_init_run {Q : Type} [DecidableEq Q] (M : TM Q (Cell 1 1))
    (x : List Bool) (t : ℕ) :
    (cellToCAlphaTM M).run t ((cellToCAlphaTM M).init x) = encCfg (M.run t (M.init x)) := by
  rw [init_eq_encInit]
  exact cellToCAlphaTM_run M t (M.init x)

/-- **桥不改判定结果**：`mapSym` 后的机器与原机器在同样的空间/步数上限下接受性相同。 -/
theorem cellToCAlphaTM_accepts {Q : Type} [Fintype Q] [DecidableEq Q] (M : TM Q (Cell 1 1))
    (x : List Bool) (S t : ℕ) :
    (cellToCAlphaTM M).acceptsInSpaceBound x S t = M.acceptsInSpaceBound x S t :=
  @mapSym_acceptsInSpaceBound Q _ (Cell 1 1) Ctr.CAlpha _ _ c11ToCAlpha
    c11ToCAlpha_injective M x S t

/-! ## §4 接线：`padF ⨾ spM.mapSym ⨾ ctrM` 类型成立

`padF.mapSym e : TM PadQ CAlpha`、`(spM M one zero).mapSym e : TM (SpQ 1 1) CAlpha`、
`ctrM : TM CState CAlpha`。`TM.seq` 要求两侧 `Γ` 相同 —— `mapSym` 把前两台搬到 `CAlpha`
之后三条就是同一条带字母表，类型成立。

注意：这里 `k = m = 1` 只是因为**桥的尺寸**恰好塞满（§3 的 `card_Cell11 = 4`）；
`k = m = 2` 的机器要接 `ctrM`，必须先把 `CAlpha` 加宽（`no_bridge_cell22`）。 -/

/-- **复合本体的类型**（`⨾` 的语义见 `TM.seq`；此处能构造出来即类型成立）。 -/
noncomputable def composed (M : TM (Fin 1) (Fin 1)) (one zero : Fin 1) :
    TM (PadQ ⊕ (SpQ 1 1 ⊕ Ctr.CState)) Ctr.CAlpha :=
  TM.seq (padF.mapSym c11ToCAlpha)
    (TM.seq ((spM M one zero).mapSym c11ToCAlpha) Ctr.ctrM)

/-- 复合机器的 `blank` 逐字读出来（确认不是空真构造）：桥把 `Cell.blank` 送到 `b0`。 -/
theorem composed_blank (M : TM (Fin 1) (Fin 1)) (one zero : Fin 1) :
    (composed M one zero).blank = Ctr.CAlpha.b0 := rfl

/-- 复合机器的接受态（在 `ctrM` 那半边）。 -/
theorem composed_accept (M : TM (Fin 1) (Fin 1)) (one zero : Fin 1) :
    (composed M one zero).accept = Sum.inr (Sum.inr Ctr.CState.ok) := rfl

/-- 复合机器的拒绝态（`ctrM` 的 `under`）—— 三个字母表已经对上。 -/
theorem composed_reject (M : TM (Fin 1) (Fin 1)) (one zero : Fin 1) :
    (composed M one zero).reject = Sum.inr (Sum.inr Ctr.CState.under) := rfl

/-! ## §5 数字自检（`#eval`） -/

/-- 标尺机步数的闭式（与 `ruler_run` 对齐）。 -/
def rulerSteps (n : ℕ) : ℕ := 2 * n + 2

-- 步数 / 带长 / 状态数
#eval (rulerSteps 0, rulerSteps 3, rulerSteps 5)
#eval ((rulerTM.run (rulerSteps 3) (rulerTM.init (List.replicate 3 true))).state,
       (rulerTM.run (rulerSteps 3) (rulerTM.init (List.replicate 3 true))).left.length,
       (rulerTM.run (rulerSteps 3) (rulerTM.init (List.replicate 3 true))).right)
#eval (Fintype.card RQ, Fintype.card PadQ)

-- 卡片数 / 桥
#eval (Fintype.card (Cell 1 1), Fintype.card (Cell 2 2), Fintype.card Ctr.CAlpha)
#eval (c11ToCAlpha (Cell.sep), cAlphaToC11 Ctr.CAlpha.mark)
#eval (encCfg (⟨PadQ.go, [Cell.sep, Cell.blank], Cell.st 0, [Cell.sy 0]⟩
        : Cfg PadQ (Cell 1 1))).head

-- 垫步机的步数 / 带长（4 个垫格 ⇒ 5 步）
#eval ((padF.run 5 ⟨PadQ.go, [], Cell.sep, List.replicate 3 Cell.sep ++ [Cell.blank]⟩).state,
       (padF.run 5 ⟨PadQ.go, [], Cell.sep, List.replicate 3 Cell.sep ++ [Cell.blank]⟩).left.length)
-- 0 个垫格 ⇒ 1 步
#eval ((padF.run 1 ⟨PadQ.go, [], Cell.blank, []⟩).state)

-- 复合机器：类型成立的自检
#check @composed
#check @composed_blank
#check @composed_accept
#check @composed_reject

end PvsNP

/-! ## §6 公理账（`#print axioms`） -/

#print axioms PvsNP.ruler_go
#print axioms PvsNP.ruler_wr
#print axioms PvsNP.ruler_run
#print axioms PvsNP.padF_run
#print axioms PvsNP.layM_pad_run
#print axioms PvsNP.card_Cell
#print axioms PvsNP.card_CAlpha
#print axioms PvsNP.no_bridge_cell22
#print axioms PvsNP.dec_enc
#print axioms PvsNP.encCfg_len
#print axioms PvsNP.cellToCAlphaTM_run
#print axioms PvsNP.composed_reject
#print axioms PvsNP.layQ_no_fintype
#print axioms PvsNP.finState_run
#print axioms PvsNP.cellToCAlphaTM_init_run
#print axioms PvsNP.cellToCAlphaTM_accepts
