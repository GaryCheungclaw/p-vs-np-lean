import PvsNP.CollapseInlineDecode

/-!
# L269 · 解码段抬成真 TM：第一相（一元前缀扫描）**带步数闭式**

`NOTES_L266_DECODE.md` §4 的第一件事：把 `decodeQuery`（`List Bool → Option …`）的**机器侧**
做出来。本文件交付**第一相**：一台**有限状态**扫描机 `unaryScanTM : TM (Fin 3) (Fin 4)`，
从串头一路右扫 `1` 直到读到终止符 `0`，并给出**精确步数闭式** `n + 1`（`n` = 前缀 `1` 的个数）。

## 交付

| 定理 | 内容 |
|---|---|
| `step_scan_one_cons` / `step_scan_one_nil` | 单步语义：在 `1` 上右移（右端空则补 blank） |
| `step_scan_zero` | 单步语义：在 `0` 上 → `accept`、原地不动 |
| `step_scan_blank` | 单步语义：空带上 → `reject`（无终止符） |
| **`run_ones`** | 核心不变式：`m` 个 `1` 之后接 `0` ⇒ 恰 `m+1` 步到 `0`，左带 = 读过的 `1` |
| **`unaryScanTM_run`** | 主定理：`run (n+1) (init (1ⁿ 0 r)) = ⟨accept, 1ⁿ, 0, r⟩`（`n+1` 步精确） |
| **`unaryScanTM_run_accept`** | 同上再走一步即 `accept`（`n+2` 步，供串联） |
| **`run_ones_nil`** | 无终止符骨架：`m` 个 `1` 后直接空 ⇒ `m+1` 步到空白 |
| **`unaryScanTM_run_reject`** | 输入 `1ⁿ`（无 `0`）⇒ 恰 `n+1` 步 `reject`（判定完整） |
| `unaryScanTM_notHalted` | 扫描相（`state = 0`）**未完成前不停机** |
| `unaryScanTM_accept_ne_reject` / `_start_ne_accept` / `_start_ne_reject` | 状态区分（`Station.safe` 喂料） |

## 为什么**只到第一相**，而且**不给** `c·|w|+c` 的整解码步界（诚实标注）

`decodeQuery` 要读 `unary |z|` 再**恰取 `|z|` 位**。这要求把「一元计的数 `n`」与「随后的 `n` 位」
**对上**——本质是 `1ⁿ 0 x`（`aⁿbⁿ` 型）的匹配问题。经典结果：**单带**确定性 TM 判定 `{aⁿbⁿ}`
至少 `Ω(n²/log n)` 步（单带 TM 的跨带搬移下界）。所以「整解码单带 `c·|w|+c` 步」是**假命题**，
不能写。可行路线只有：
1. **双带 / 标记式单带**，得到 `O(|w|²)` 步界（本工程的 `TM` 是单带，见 `TuringMachine.lean`）；
2. 或改编码：把 `|z|` 的**一元计数**换成**与 `z` 交错**的写法（逐步配对，一遍完成）。

本文件正好给出路线 2 的机器零件：`unaryScanTM` 是「一遍读一元前缀」的**已证**有限状态机，
带精确步数；后续相（取 `|z|` 位 / 读 `unary S`）可复用同一 `run_ones` 归纳骨架。

## 红线

零 `sorry` / 零 `admit`；公理只 `propext / Classical.choice / Quot.sound`；不改任何已存在 `.lean`。
-/

namespace PvsNP
open CodeBits

namespace DecodeTM

/-! ## 1. 字母表与状态 -/

/-- 输入位 `false` 的带符号（`= 0`）。 -/
def b0 : Fin 4 := 0
/-- 输入位 `true` 的带符号（`= 1`）。 -/
def b1 : Fin 4 := 1
/-- 空白符（`= 2`）；`3` 留作标记用。 -/
def bblank : Fin 4 := 2

/-- 输入嵌入。 -/
def bIn : Bool → Fin 4 := fun b => if b then b1 else b0

/-- **状态**：`0` 扫描、`1` 接受（读到终止符 `0`）、`2` 拒绝（无终止符）。 -/
def sScan : Fin 3 := 0
def sAcc : Fin 3 := 1
def sRej : Fin 3 := 2

/-- 转移函数（在 `ℕ` 上判等，编译期可归约）。 -/
def deltaA (q : Fin 3) (a : Fin 4) : Fin 3 × Fin 4 × Dir :=
  if (q : ℕ) = 0 then
    if (a : ℕ) = 1 then (sScan, b1, Dir.right)
    else if (a : ℕ) = 0 then (sAcc, b0, Dir.stay)
    else (sRej, bblank, Dir.stay)
  else (q, a, Dir.stay)

/-- **第一相机器**：一元前缀扫描器。 -/
def unaryScanTM : TM (Fin 3) (Fin 4) where
  start := sScan
  accept := sAcc
  reject := sRej
  blank := bblank
  inp := bIn
  δ := deltaA

/-! ## 2. 单步语义（逐相） -/

/-- 扫描相在 `1` 上右移；右侧非空。 -/
theorem step_scan_one_cons (l r : List (Fin 4)) (a : Fin 4) :
    unaryScanTM.step ⟨sScan, l, b1, a :: r⟩ = ⟨sScan, b1 :: l, a, r⟩ := by
  simp [TM.step, TM.halted, unaryScanTM, deltaA, TM.move, sScan, sAcc, sRej, b0, b1, bblank]

/-- 扫描相在 `1` 上右移；右侧空 ⇒ 补 blank。 -/
theorem step_scan_one_nil (l : List (Fin 4)) :
    unaryScanTM.step ⟨sScan, l, b1, []⟩ = ⟨sScan, b1 :: l, bblank, []⟩ := by
  simp [TM.step, TM.halted, unaryScanTM, deltaA, TM.move, sScan, sAcc, sRej, b0, b1, bblank]

/-- 扫描相读到终止符 `0` ⇒ `accept`，原地停。 -/
theorem step_scan_zero (l r : List (Fin 4)) :
    unaryScanTM.step ⟨sScan, l, b0, r⟩ = ⟨sAcc, l, b0, r⟩ := by
  simp [TM.step, TM.halted, unaryScanTM, deltaA, TM.move, sScan, sAcc, sRej, b0, b1, bblank]

/-- 扫描相读到空白 ⇒ `reject`（无终止符）。 -/
theorem step_scan_blank (l r : List (Fin 4)) :
    unaryScanTM.step ⟨sScan, l, bblank, r⟩ = ⟨sRej, l, bblank, r⟩ := by
  simp [TM.step, TM.halted, unaryScanTM, deltaA, TM.move, sScan, sAcc, sRej, b0, b1, bblank]

/-! ## 3. 核心不变式：读 `m` 个 `1` 恰 `m+1` 步到 `0` -/

/-- **核心引理**：当前格是 `1`、其后还有 `m` 个 `1`、再后是 `0`；
则 `m+1` 步后头落在 `0` 上，读过的 `1` 全进左带（`k` 是原有左带长度）。 -/
theorem run_ones : ∀ (m : ℕ) (k : ℕ) (rest : List (Fin 4)),
    unaryScanTM.run (m + 1) ⟨sScan, List.replicate k b1, b1, List.replicate m b1 ++ b0 :: rest⟩
      = ⟨sScan, List.replicate (k + m + 1) b1, b0, rest⟩
  | 0, k, rest => by
    show unaryScanTM.run 1 ⟨sScan, List.replicate k b1, b1, b0 :: rest⟩
      = ⟨sScan, List.replicate (k + 0 + 1) b1, b0, rest⟩
    show unaryScanTM.step ⟨sScan, List.replicate k b1, b1, b0 :: rest⟩ = _
    rw [step_scan_one_cons]
    rw [show k + 0 + 1 = k + 1 by omega, List.replicate_succ]
  | m + 1, k, rest => by
    have hstep : unaryScanTM.step ⟨sScan, List.replicate k b1, b1, List.replicate (m + 1) b1 ++ b0 :: rest⟩
        = ⟨sScan, List.replicate (k + 1) b1, b1, List.replicate m b1 ++ b0 :: rest⟩ := by
      have hr : List.replicate (m + 1) b1 ++ b0 :: rest = b1 :: (List.replicate m b1 ++ b0 :: rest) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hr, step_scan_one_cons, ← List.replicate_succ]
    show unaryScanTM.run (m + 1)
        ⟨sScan, List.replicate (k + 1) b1, b1, List.replicate m b1 ++ b0 :: rest⟩
      = ⟨sScan, List.replicate (k + (m + 1) + 1) b1, b0, rest⟩
    rw [run_ones m (k + 1) rest]
    rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega]

/-! ## 3b. 无终止符：`1ᵐ` 读到空白 ⇒ `reject`（同一骨架） -/

/-- **核心引理（无终止符）**：当前格是 `1`、其后还有 `m` 个 `1`、再无其它；
则 `m+1` 步后头落在空白上（右端已尽），状态仍 `scan`。 -/
theorem run_ones_nil : ∀ (m : ℕ) (k : ℕ),
    unaryScanTM.run (m + 1) ⟨sScan, List.replicate k b1, b1, List.replicate m b1⟩
      = ⟨sScan, List.replicate (k + m + 1) b1, bblank, []⟩
  | 0, k => by
    show unaryScanTM.step ⟨sScan, List.replicate k b1, b1, []⟩ = _
    rw [step_scan_one_nil]
    rw [show k + 0 + 1 = k + 1 by omega, List.replicate_succ]
  | m + 1, k => by
    have hstep : unaryScanTM.step ⟨sScan, List.replicate k b1, b1, List.replicate (m + 1) b1⟩
        = ⟨sScan, List.replicate (k + 1) b1, b1, List.replicate m b1⟩ := by
      have hr : List.replicate (m + 1) b1 = b1 :: List.replicate m b1 := List.replicate_succ ..
      rw [hr, step_scan_one_cons, ← List.replicate_succ]
    show unaryScanTM.run (m + 1)
        ⟨sScan, List.replicate (k + 1) b1, b1, List.replicate m b1⟩
      = ⟨sScan, List.replicate (k + (m + 1) + 1) b1, bblank, []⟩
    rw [run_ones_nil m (k + 1)]
    rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega]

/-- **无终止符拒绝**：输入 `1ⁿ`（后面没有 `0`），恰 `n+1` 步抵达 `reject`。 -/
theorem unaryScanTM_run_reject (n : ℕ) :
    unaryScanTM.run (n + 1) (unaryScanTM.init (List.replicate n true))
      = ⟨sRej, List.replicate n b1, bblank, []⟩ := by
  cases n with
  | zero =>
    have hin : unaryScanTM.init ([] : List Bool) = ⟨sScan, [], bblank, []⟩ := rfl
    show unaryScanTM.run 1 (unaryScanTM.init ([] : List Bool)) = _
    rw [hin]
    show unaryScanTM.step ⟨sScan, [], bblank, []⟩ = _
    rw [step_scan_blank]
    rfl
  | succ n =>
    have hx : List.replicate (n + 1) true = true :: List.replicate n true := List.replicate_succ ..
    have hinit : unaryScanTM.init (List.replicate (n + 1) true)
        = ⟨sScan, List.replicate 0 b1, b1, List.replicate n b1⟩ := by
      rw [hx]
      show (⟨sScan, [], b1, List.map bIn (List.replicate n true)⟩ : Cfg (Fin 3) (Fin 4)) = _
      simp [List.map_replicate, bIn, b1]
    show unaryScanTM.run (n + 1 + 1) (unaryScanTM.init (List.replicate (n + 1) true)) = _
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, TM.run_add, hinit]
    show unaryScanTM.run 1 (unaryScanTM.run (n + 1)
        ⟨sScan, List.replicate 0 b1, b1, List.replicate n b1⟩) = _
    rw [run_ones_nil n 0]
    show unaryScanTM.step ⟨sScan, List.replicate (0 + n + 1) b1, bblank, []⟩ = _
    rw [step_scan_blank, Nat.zero_add]

/-! ## 4. 主定理：`n+1` 步精确解码一元前缀 -/

/-- **主定理（扫描到位）**：输入 `1ⁿ 0 r`，恰 `n+1` 步后头落在 `0` 上（`accept`），左带 `1ⁿ`。 -/
theorem unaryScanTM_run (n : ℕ) (r : List Bool) :
    unaryScanTM.run (n + 1) (unaryScanTM.init (List.replicate n true ++ false :: r))
      = ⟨sAcc, List.replicate n b1, b0, r.map bIn⟩ := by
  cases n with
  | zero =>
    have hin : unaryScanTM.init (false :: r) = ⟨sScan, [], b0, r.map bIn⟩ := rfl
    show unaryScanTM.run 1 (unaryScanTM.init (false :: r))
      = ⟨sAcc, List.replicate 0 b1, b0, r.map bIn⟩
    rw [hin]
    show unaryScanTM.step ⟨sScan, [], b0, r.map bIn⟩ = _
    rw [step_scan_zero]
    rfl
  | succ n =>
    have hx : List.replicate (n + 1) true ++ false :: r
        = true :: (List.replicate n true ++ false :: r) := by
      rw [List.replicate_succ, List.cons_append]
    have hmap : (List.replicate n true ++ false :: r).map bIn
        = List.replicate n b1 ++ b0 :: r.map bIn := by
      simp [List.map_append, List.map_replicate, bIn, b0, b1]
    show unaryScanTM.run (n + 1 + 1)
      (unaryScanTM.init (List.replicate (n + 1) true ++ false :: r))
      = ⟨sAcc, List.replicate (n + 1) b1, b0, r.map bIn⟩
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, TM.run_add]
    have hinit : unaryScanTM.init (List.replicate (n + 1) true ++ false :: r)
        = ⟨sScan, List.replicate 0 b1, b1, List.replicate n b1 ++ b0 :: r.map bIn⟩ := by
      rw [hx]
      show (⟨sScan, [], b1,
        List.map bIn (List.replicate n true ++ false :: r)⟩ : Cfg (Fin 3) (Fin 4)) = _
      rw [hmap]
      rfl
    rw [hinit, run_ones n 0 (r.map bIn)]
    show unaryScanTM.run 1 ⟨sScan, List.replicate (0 + n + 1) b1, b0, r.map bIn⟩ = _
    rw [Nat.zero_add]
    show unaryScanTM.step ⟨sScan, List.replicate (n + 1) b1, b0, r.map bIn⟩ = _
    rw [step_scan_zero]

/-- **再走一步即 `accept`（供串联）**：`n+2` 步后停在 `accept`，配置如上。 -/
theorem unaryScanTM_run_accept (n : ℕ) (r : List Bool) :
    unaryScanTM.run (n + 2) (unaryScanTM.init (List.replicate n true ++ false :: r))
      = ⟨sAcc, List.replicate n b1, b0, r.map bIn⟩ := by
  rw [show n + 2 = (n + 1) + 1 from rfl, TM.run_add, unaryScanTM_run]
  rfl

/-! ## 5. 不停机 / 状态区分（`Station.safe` 喂料） -/

/-- 扫描相不停机（未完成前 `state = 0` 既非 `accept` 也非 `reject`）。 -/
theorem unaryScanTM_notHalted (l : List (Fin 4)) (a : Fin 4) (r : List (Fin 4)) :
    ¬ unaryScanTM.halted ⟨sScan, l, a, r⟩ := by
  simp [TM.halted, unaryScanTM, sScan, sAcc, sRej]

theorem unaryScanTM_accept_ne_reject : (unaryScanTM.accept : Fin 3) ≠ unaryScanTM.reject := by
  simp [unaryScanTM, sAcc, sRej]

theorem unaryScanTM_start_ne_accept : (unaryScanTM.start : Fin 3) ≠ unaryScanTM.accept := by
  simp [unaryScanTM, sScan, sAcc]

theorem unaryScanTM_start_ne_reject : (unaryScanTM.start : Fin 3) ≠ unaryScanTM.reject := by
  simp [unaryScanTM, sScan, sRej]

/-- `init` 的起点不停机（`Station.safe` 的 `j = 0`）。 -/
theorem unaryScanTM_init_notHalted (x : List Bool) : ¬ unaryScanTM.halted (unaryScanTM.init x) := by
  match x with
  | [] => simp [TM.init, unaryScanTM, TM.halted, sScan, sAcc, sRej]
  | b :: bs => simp [TM.init, unaryScanTM, TM.halted, sScan, sAcc, sRej]

end DecodeTM

end PvsNP

#print axioms PvsNP.DecodeTM.run_ones_nil
#print axioms PvsNP.DecodeTM.unaryScanTM_run_reject
#print axioms PvsNP.DecodeTM.step_scan_one_cons
#print axioms PvsNP.DecodeTM.run_ones
#print axioms PvsNP.DecodeTM.unaryScanTM_run
#print axioms PvsNP.DecodeTM.unaryScanTM_run_accept
#print axioms PvsNP.DecodeTM.unaryScanTM_notHalted
