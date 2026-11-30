import PvsNP.MulVarBlockSim4
import PvsNP.MulVarBlockSim4Wire

/-!
# L231 · `Fin 4` 层整机 `run`：5′ 单步相走通并接到 6′ 带形路由

新文件（不改任何已存在 `.lean`），namespace `PvsNP.BlockSim4Run`。

## 交什么

L196 在 `Option Bool` 格上把 5′ 单步相证成「`11` 步回到同形状（入口=出口）」。
本卡把这套结构**逐字搬到 `Fin 4` 的 `blockSim4`** 上，并把出口接到 L228 的
6′ 带形路由（`routeStepWrite_block_nil`）：

| 名字 | 内容 |
|---|---|
| `bs4_stepPhaseIn` / `bs4_stepPhaseOut` | 单步相入口/出口格局（`= bz M e c`，同一函数，命名区分「跑前/跑后」） |
| `bs4_stepPhaseIn_*` / `bs4_stepPhaseOut_*` | 形状逐字段（左/头/右/相位/`q`），`rfl` 级 |
| `bs4_stepPhase_run` | **一步**：`11` 个块机步把入口送到 `M.step c` 的同形状出口 |
| `bs4_stepPhase_run_ph` | 相位循环不变量：`r0 → (11 步) → r0` |
| `bs4_stepPhase_many` | **n 步**：`11 * n` 个块机步送到 `M.run n c` 的同形状出口 |
| `bs4_loop_inv` | 循环不变量包：形状复原 ∧ 相位 `r0` ∧ `q = (M.run n c).state` |
| `bandOf` / `bandOf_bz` | 整带格列表（左倒序 ++ 头 :: 右）及其 `bz` 展开 |
| `f4_step_to_write_run` | **整条**：`11` 步「5′ 入口 → 6′ 入口」等式 + 形状 + 6′ 带形路由存在 |
| `f4_many_to_write_run` | `11 * n` 步版（沿途不停机、安全） |

## 诚实边界

* 单步相**只做「内部」模拟**：入口需 `¬ M.halted c` 且 `Safe M c`（目标块存在，
  靠 L222 `padCfgLR` 的整块补白**先**把带补到足够长，块边界 `%4` 对齐不破）。
  这与 L196 的 `bz_step_pad`（补白账）是不同的账本：L222 的 `padCfgLR` 一次加满一整块，
  故本卡只给**不缩补白**的形状复原；补白单调性见 L222 的格数账。
* `f4_step_to_write_run` 的 6′ 路由部分用 L228 `routeStepWrite_block_nil`（无条件）给出
  「存在一串 `Fin 4` 源格，其 `blockCode` 像恰为 `wmL :: pack t ++ [wmR]`」；
  带**内容** `pack t` 跟着实际被模拟配置走，此处将它参数化（`t` 任意）。
* 本卡不声称 6′ 写回机本身的 `run`；只给「5′ 跑完落在 6′ 入口形状 + 该形状的 6′ 带可路由」。

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`；不改任何已存在 `.lean`。
-/

namespace PvsNP
namespace BlockSim4Run

open PvsNP.TM
open PvsNP.BlockSim4
open PvsNP.BlockSim4Wire

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-! ## §1 单步相入口/出口（`Fin 4` 层，无补白账） -/

/-- **单步相入口格局**：被模拟配置 `c` 的块编码带，块首、相位 `r0`、暂存清空。 -/
def bs4_stepPhaseIn (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    Cfg (BState Q Γ) (Fin 4) :=
  bz M e c

/-- **单步相出口格局**：与入口**同一表达式**（出口即下一次入口，这就是循环的形状）。 -/
def bs4_stepPhaseOut (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    Cfg (BState Q Γ) (Fin 4) :=
  bz M e c

/-- 出口 = 入口（同一函数，只是命名区分「跑之前 / 跑之后」）。 -/
theorem bs4_stepPhaseOut_eq_in (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    bs4_stepPhaseOut M e c = bs4_stepPhaseIn M e c := rfl

@[simp] theorem bs4_stepPhaseIn_state (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseIn M e c).state = st0 M c := rfl

@[simp] theorem bs4_stepPhaseIn_ph (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseIn M e c).state.ph = Ph.r0 := rfl

@[simp] theorem bs4_stepPhaseIn_q (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseIn M e c).state.q = c.state := rfl

@[simp] theorem bs4_stepPhaseIn_left (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseIn M e c).left = encLeft4 e c.left := rfl

@[simp] theorem bs4_stepPhaseIn_head (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseIn M e c).head = (e c.head).c0 := rfl

@[simp] theorem bs4_stepPhaseIn_right (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseIn M e c).right
      = (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3 :: encList4 e c.right := rfl

@[simp] theorem bs4_stepPhaseOut_ph (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseOut M e c).state.ph = Ph.r0 := rfl

@[simp] theorem bs4_stepPhaseOut_q (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseOut M e c).state.q = c.state := rfl

@[simp] theorem bs4_stepPhaseOut_left (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseOut M e c).left = encLeft4 e c.left := rfl

@[simp] theorem bs4_stepPhaseOut_head (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseOut M e c).head = (e c.head).c0 := rfl

@[simp] theorem bs4_stepPhaseOut_right (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    (bs4_stepPhaseOut M e c).right
      = (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3 :: encList4 e c.right := rfl

/-! ## §2 一步：`11` 个块机步回到同形状（`bs4_stepPhase_run`） -/

/-- **`bs4_stepPhase_run`**：单步相跑**恰好 `11` 步**，从入口 `bs4_stepPhaseIn M e c`
（`c` 未停机、目标块存在 ⇒ `Safe`）回到**同形状**出口 `bs4_stepPhaseOut M e (M.step c)`。
底层就是 L222 `bz_step`（`11` 个块机步 = `M` 一步）。 -/
theorem bs4_stepPhase_run (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ)
    (hdec : ∀ g, dec (e g) = g)
    (q : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (hc : ¬ M.halted ⟨q, l, a, r⟩)
    (hsL : (M.δ q a).2.2 = Dir.left → l ≠ [])
    (hsR : (M.δ q a).2.2 = Dir.right → r ≠ []) :
    (blockSim4 M e dec).run 11 (bs4_stepPhaseIn M e ⟨q, l, a, r⟩)
      = bs4_stepPhaseOut M e (M.step ⟨q, l, a, r⟩) := by
  simpa [bs4_stepPhaseIn, bs4_stepPhaseOut] using
    bz_step M e dec hdec q l a r hc hsL hsR

/-- 相位循环不变量：`r0 → (11 步) → r0`（⇒ 出口可当下一轮入口）。 -/
theorem bs4_stepPhase_run_ph (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ)
    (hdec : ∀ g, dec (e g) = g)
    (q : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (hc : ¬ M.halted ⟨q, l, a, r⟩)
    (hsL : (M.δ q a).2.2 = Dir.left → l ≠ [])
    (hsR : (M.δ q a).2.2 = Dir.right → r ≠ []) :
    ((blockSim4 M e dec).run 11 (bs4_stepPhaseIn M e ⟨q, l, a, r⟩)).state.ph = Ph.r0 := by
  rw [bs4_stepPhase_run M e dec hdec q l a r hc hsL hsR]
  exact bs4_stepPhaseOut_ph M e _

/-! ## §3 `n` 步：`11 * n` 个块机步（`bs4_stepPhase_many`） -/

/-- **`bs4_stepPhase_many`**：`11 * n` 个块机步把入口送到 `M.run n c` 的同形状出口
（沿途不停机且安全）。底层是 L222 `blockSim4_run`。 -/
theorem bs4_stepPhase_many (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ)
    (hdec : ∀ g, dec (e g) = g) (n : ℕ) (c : Cfg Q Γ)
    (hstep : ∀ k, k < n → ¬ M.halted (M.run k c) ∧ Safe M (M.run k c)) :
    (blockSim4 M e dec).run (11 * n) (bs4_stepPhaseIn M e c)
      = bs4_stepPhaseOut M e (M.run n c) := by
  simpa [bs4_stepPhaseIn, bs4_stepPhaseOut] using
    blockSim4_run M e dec hdec n c hstep

/-- **循环不变量包**：形状复原 ∧ 相位回 `r0` ∧ `q = (M.run n c).state`。 -/
theorem bs4_loop_inv (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ)
    (hdec : ∀ g, dec (e g) = g) (n : ℕ) (c : Cfg Q Γ)
    (hstep : ∀ k, k < n → ¬ M.halted (M.run k c) ∧ Safe M (M.run k c)) :
    (blockSim4 M e dec).run (11 * n) (bs4_stepPhaseIn M e c)
        = bs4_stepPhaseOut M e (M.run n c)
      ∧ ((blockSim4 M e dec).run (11 * n) (bs4_stepPhaseIn M e c)).state.ph = Ph.r0
      ∧ ((blockSim4 M e dec).run (11 * n) (bs4_stepPhaseIn M e c)).state.q
          = (M.run n c).state := by
  have hrun := bs4_stepPhase_many M e dec hdec n c hstep
  refine ⟨hrun, ?_, ?_⟩
  · rw [hrun]; exact bs4_stepPhaseOut_ph M e (M.run n c)
  · rw [hrun]; exact bs4_stepPhaseOut_q M e (M.run n c)

/-! ## §4 带形：整带格列表与 `bz` 展开 -/

/-- 配置的**整带格列表**：左带倒序（最远→最近）++ 头格 :: 右带（最近→最远）。 -/
def bandOf {Q Γ : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- `bz` 配置的整带展开（左倒序 ++ 当前块四格 ++ 右块）。 -/
theorem bandOf_bz (M : TM Q Γ) (e : Γ → Blk4f) (c : Cfg Q Γ) :
    bandOf (bz M e c)
      = (encLeft4 e c.left).reverse
        ++ (e c.head).c0 :: (e c.head).c1 :: (e c.head).c2 :: (e c.head).c3
            :: encList4 e c.right := rfl

/-! ## §5 整条：`11` 步「5′ 入口 → 6′ 入口」+ 6′ 带形路由

`routeStepWrite_block_nil`（L228，无条件）给出：存在一串 `Fin 4` 源格，其逐格 `blockCode`
像恰为 6′ 真带 `wmL :: pack t ++ [wmR]`。把它与 `bs4_stepPhase_run` 复合 ⇒
「从 5′ 入口跑 `11` 步落在 6′ 入口形状上，且该形状的 6′ 带可路由」。 -/

/-- **`f4_step_to_write_run`**：**一步**的整条等式。

跑 `11` 步后：

1. **形状复原**：落到 `bs4_stepPhaseOut M e (M.step c)`（块编码带、块首、相位 `r0`）；
2. **状态推进**：`q = (M.step c).state`（被模拟机真的走一步）；
3. **带形展开**：出口整带逐字为「左块倒序 ++ 新头块四格 ++ 右块」；
4. **6′ 带可路由**：存在 `Fin 4` 源格串，其 `blockCode` 像恰为 `wmL :: pack t ++ [wmR]`
   （L228 `routeStepWrite_block_nil`，无任何前提）。 -/
theorem f4_step_to_write_run {m B : ℕ} (B2 : 2 ≤ B)
    (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ) (hdec : ∀ g, dec (e g) = g)
    (t : List InterpBSeg2c.G10) (q : Q) (l : List Γ) (a : Γ) (r : List Γ)
    (hc : ¬ M.halted ⟨q, l, a, r⟩)
    (hsL : (M.δ q a).2.2 = Dir.left → l ≠ [])
    (hsR : (M.δ q a).2.2 = Dir.right → r ≠ []) :
    (∃ l6 : List (Fin 4),
        l6.map (blockCode (m := m) (B := B) B2)
          = InterpBMachineWrite.wmL (m := m) (B := B) B2
              :: InterpBSeg2c.pack (m := m) (B := B) t
                ++ [InterpBMachineWrite.wmR (m := m) (B := B) B2])
      ∧ (blockSim4 M e dec).run 11 (bs4_stepPhaseIn M e ⟨q, l, a, r⟩)
          = bs4_stepPhaseOut M e (M.step ⟨q, l, a, r⟩)
      ∧ (bs4_stepPhaseOut M e (M.step ⟨q, l, a, r⟩)).state.ph = Ph.r0
      ∧ (bs4_stepPhaseOut M e (M.step ⟨q, l, a, r⟩)).state.q
          = (M.step ⟨q, l, a, r⟩).state
      ∧ bandOf (bs4_stepPhaseOut M e (M.step ⟨q, l, a, r⟩))
          = (encLeft4 e (M.step ⟨q, l, a, r⟩).left).reverse
            ++ (e (M.step ⟨q, l, a, r⟩).head).c0
              :: ((e (M.step ⟨q, l, a, r⟩).head).c1
                  :: (e (M.step ⟨q, l, a, r⟩).head).c2
                    :: (e (M.step ⟨q, l, a, r⟩).head).c3
                      :: encList4 e (M.step ⟨q, l, a, r⟩).right) := by
  refine ⟨routeStepWrite_block_nil (m := m) (B := B) B2 t, ?_, ?_, ?_, ?_⟩
  · exact bs4_stepPhase_run M e dec hdec q l a r hc hsL hsR
  · exact bs4_stepPhaseOut_ph M e _
  · exact bs4_stepPhaseOut_q M e _
  · rw [bs4_stepPhaseOut_eq_in, bs4_stepPhaseIn]
    exact bandOf_bz M e _

/-- **`f4_many_to_write_run`**：`11 * n` 步版（沿途不停机且安全）——
形状复原到 `M.run n c` 的出口，`q` 一致、相位 `r0`，且 6′ 带形路由仍存在。 -/
theorem f4_many_to_write_run {m B : ℕ} (B2 : 2 ≤ B)
    (M : TM Q Γ) (e : Γ → Blk4f) (dec : Blk4f → Γ) (hdec : ∀ g, dec (e g) = g)
    (t : List InterpBSeg2c.G10) (n : ℕ) (c : Cfg Q Γ)
    (hstep : ∀ k, k < n → ¬ M.halted (M.run k c) ∧ Safe M (M.run k c)) :
    (∃ l6 : List (Fin 4),
        l6.map (blockCode (m := m) (B := B) B2)
          = InterpBMachineWrite.wmL (m := m) (B := B) B2
              :: InterpBSeg2c.pack (m := m) (B := B) t
                ++ [InterpBMachineWrite.wmR (m := m) (B := B) B2])
      ∧ (blockSim4 M e dec).run (11 * n) (bs4_stepPhaseIn M e c)
          = bs4_stepPhaseOut M e (M.run n c)
      ∧ (bs4_stepPhaseOut M e (M.run n c)).state.ph = Ph.r0
      ∧ (bs4_stepPhaseOut M e (M.run n c)).state.q = (M.run n c).state := by
  refine ⟨routeStepWrite_block_nil (m := m) (B := B) B2 t, ?_, ?_, ?_⟩
  · exact bs4_stepPhase_many M e dec hdec n c hstep
  · exact bs4_stepPhaseOut_ph M e _
  · exact bs4_stepPhaseOut_q M e _

/-- 步数口径：单步相每模拟**一步**恰 `11` 个块机步，`n` 步共 `11 * n`（常数 `κ = 11`）。 -/
theorem bs4_stepPhase_steps_const (n : ℕ) : ∃ κ : ℕ, κ = 11 ∧ 11 * n = κ * n :=
  ⟨11, rfl, rfl⟩

end BlockSim4Run
end PvsNP

#print axioms PvsNP.BlockSim4Run.bs4_stepPhase_run
#print axioms PvsNP.BlockSim4Run.bs4_stepPhase_many
#print axioms PvsNP.BlockSim4Run.bs4_loop_inv
#print axioms PvsNP.BlockSim4Run.f4_step_to_write_run
#print axioms PvsNP.BlockSim4Run.f4_many_to_write_run
