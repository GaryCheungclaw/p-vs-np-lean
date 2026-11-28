import PvsNP.ShiftTMRun
import PvsNP.StepAcc

/-!
# E3 `setupTM`：摊开机（标准输入 → 定宽块编码）

从**标准输入**出发（`setupTM.init x` 的形态：读头在第一格，右边一格一个 `inpB b`），
造出可以直接喂给 `stepAccTM` 的编码带子，状态停在 `Sum.inr (Sum.inl (StR.entry M.start v₀))`
（即 `StA` 的入口态；外层 `Sum.inr` 只是控制态与 `StA` 的分隔，见文末说明）。

## 输出（物理左→右）

```
hs | hz  ho^(q₀+1)  hz^(P−q₀)  hs |  格  格 | 头格 格 … 格 | hm
   ↑ 读头停在这堵外墙，左边全空白（`left = []`）
```

即 `T_out = hz :: (ho^(q₀+1) ++ (hz^(P−q₀) ++ (hs :: (cellP ++ cellP ++
headcell W v₀ ++ cellsOf W restVals ++ hm :: []))))`，其中

* `P = 2k+1`，`q₀ = M.start.val`、`v₀ = (M.inp x₀).val`、`restVals = (x.tail).map (·.val ∘ M.inp)`；
* 「格」= `cell W v = hz :: ho^(v+1) :: hz^(W−v−2)`，左边距两格填 `M.blank.val`，
  头格 = `headcell W v = hhd :: ho^(v+1) :: hz^(W−v−2)`。

## 分相（每相单独一条规格，见 `SetupTMRun`）

① `goL`/`mkWall`：向左挪一格，写下**内墙** `hs`；
② `rk (m+1)`/`mkTrail`：右行 `m+1` 格到输入末尾，写下**尾墙** `hs`
   （`shiftRTM` 要求「墙 + `S` + 尾墙」的形状）；
③ 左行回内墙；
④ **左边距**：以内墙为墙跑两次 `shiftRTM W`（各插 `W` 格空白），再写 `cell W blank`；
⑤ 右行 `2W+1` 格到第一个待摊开的符号；
⑥ **摊开**（左→右）：读一格输入，把它改写成临时墙 `hs`（值记在状态里），
   以它为墙跑 `shiftRTM (W−1)`（右移 `W−1` 格、插 `W−1` 格空白），
   再把「首符号 + 格体」写进这 `W` 格……读头正好落到下一个待摊开的符号上，直接进下一轮；
⑦ 收尾：尾墙改写成 `hm`；左行回到内墙；
⑧ 前缀：向左逐格写 `hz^(P−q₀)`、`ho^(q₀+1)`、`hz`、`hx`（外墙上放记号 `hx`）；
⑨ 右挪一格到 `hx` 上，改写成 `hs`，交棒给 `StA`。

## 三个必须说清的点

* **输入长度必须是机器参数**（`setupTM M dflt W m`，`m = x.length`）：`inpB false = hz = blank`，
  带子上「写过的 `false`」和「没写过的空白」不可区分，所以「输入在哪结束」在带子上不可判定；
  本文件把 `m` 作为参数（与 `stepAccTM M dflt W n'` 同一个做法，不是弱化：机器本来就只按长度工作）。
* **摊开用的是 `shiftRTM`**（`W−1` 格版；左边距用 `W` 格版）。`shiftRTM_run` 的前提
  `hs ∉ S` 在这里成立：被右移的段只含 `ho/hz`（未摊开的输入）或 `cell`/`headcell` 的
  `hz/ho/hhd`，**墙上那一个 `hs` 在段外**，段里没有第二个 `hs`（`S` 里头的 `hs` 只能是尾墙，
  而尾墙按定义不在 `S` 里）。
* **交棒态在外层 `Sum.inr`**：`StA = StR ⊕ Fin 2`，本机状态是 `StCtx ⊕ StA`。终点
  `Sum.inr (Sum.inl (StR.entry M.start ⟨v₀,_⟩))` 就是 `StA` 里的 `Sum.inl (StR.entry …)`
  （外层只是把「本机控制态」与「下一台机器的状态」分开，`SetupTMRun.handoff` 把这个投影写死）。

零 sorry、零 admit。
-/

namespace PvsNP
namespace SetupTM

open PvsNP.HeadTM3
open PvsNP.ApplyTM
open PvsNP.ShiftTM
open PvsNP.RoundDyn
open PvsNP.StepAcc

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable {k K : ℕ}

/-! ## 1. 状态 -/

/-- 控制态。`sh s next`：正在模拟 `shiftRTM W` 的状态 `s`，跑完（`halt`）进 `next`。 -/
inductive StCtx (k K : ℕ) : Type where
  /-- 向左挪一格（离开输入首格）。 -/
  | goL
  /-- 写内墙 `hs`。 -/
  | mkWall
  /-- 右行 `c` 格。 -/
  | rk (c : ℕ) (next : StCtx k K)
  /-- 左行 `c` 格。 -/
  | lk (c : ℕ) (next : StCtx k K)
  /-- 写尾墙 `hs`。 -/
  | mkTrail
  /-- 左边距：还要插 `j` 格。 -/
  | mg (j : ℕ)
  /-- 模拟 `shiftRTM w`（`w` = 位移宽度；左边距用 `W`、摊开用 `W-1`）。 -/
  | sh (w : ℕ) (s : StSh) (next : StCtx k K)
  /-- 右挪一格，再写 `pat`。 -/
  | bR (pat : List ΓH) (next : StCtx k K)
  /-- 就地写 `pat`（右行）。 -/
  | wr (pat : List ΓH) (next : StCtx k K)
  /-- 头格还没摊开，还剩 `n` 格（含头格自己）。 -/
  | exH (n : ℕ)
  /-- 普通格：`v₀` 是头格的值，还剩 `n` 格。 -/
  | ex (v₀ n : ℕ)
  /-- 写 `hm` 哨兵。 -/
  | hmw (v₀ : ℕ)
  /-- 左行找内墙。 -/
  | home (v₀ : ℕ)
  /-- 左行写前缀。 -/
  | pw (pat : List ΓH) (v₀ : ℕ)
  /-- 右挪一格到外墙上。 -/
  | fin (v₀ : ℕ)
  /-- 死态（`accept = reject`，全程不可达）。 -/
  | dead
  deriving DecidableEq

/-- 整机状态：控制态 ⊕ `StA`（交接后由 `stepAccTM` 接手）。 -/
abbrev StS (k K : ℕ) : Type := StCtx k K ⊕ StA k K

/-! ## 2. 输入符号 → 值 -/

/-- 输入符号 `inpB b` 里记的值：`(M.inp b).val`。 -/
def vOf (M : TM (Fin k) (Fin K)) (g : ΓH) : ℕ :=
  if g = ho then (M.inp true).val else (M.inp false).val

theorem vOf_inpB (M : TM (Fin k) (Fin K)) (b : Bool) :
    vOf M (inpB b) = (M.inp b).val := by
  cases b with
  | true => simp [vOf, inpB]
  | false => simp [vOf, inpB]

theorem vOf_eq {M : TM (Fin k) (Fin K)} {g : ΓH} {b : Bool} (h : g = inpB b) :
    vOf M g = (M.inp b).val := by
  subst h; exact vOf_inpB M b

/-! ## 3. 两个常量串 -/

/-- 左边距格（值 `M.blank.val`）。 -/
def cellP (M : TM (Fin k) (Fin K)) (W : ℕ) : List ΓH := cell W M.blank.val

/-- 状态段前缀（**物理左→右**）：外壁 `hs`、`hz`、`ho^(q₀+1)`、`hz^(P−q₀)`。
长度 `2k+4`；与 `EncTape` 的开头 `hz :: ho^(q+1) ++ hz^n'` 逐项对应（`n' = P−q₀`）。 -/
def preP (M : TM (Fin k) (Fin K)) : List ΓH :=
  hs :: (hz :: (List.replicate (M.start.val + 1) ho ++
    List.replicate (2 * k + 1 - M.start.val) hz))

theorem preP_length (M : TM (Fin k) (Fin K)) :
    (preP M).length = 2 * k + 4 := by
  have hq := M.start.isLt
  simp [preP]
  omega

/-- `preP` 的尾巴（去掉外壁）：`hz, ho^(q₀+1), hz^(P−q₀)`。 -/
theorem preP_tail (M : TM (Fin k) (Fin K)) :
    preP M = hs :: (hz :: (List.replicate (M.start.val + 1) ho ++
      List.replicate (2 * k + 1 - M.start.val) hz)) := rfl

/-! ## 4. 转移表 -/

/-- 转移表（`m` = 输入长度）。 -/
def sδ (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    StS k K → ΓH → StS k K × ΓH × Dir
  | Sum.inl .goL, g => (Sum.inl .mkWall, g, Dir.left)
  | Sum.inl .mkWall, g =>
      (Sum.inl (.lk (2 * k + 4) (.wr (preP M) (.rk (m + 1) .mkTrail))), hs, Dir.stay)
  | Sum.inl (.rk 0 next), g => (Sum.inl next, g, Dir.stay)
  | Sum.inl (.rk (c + 1) next), g => (Sum.inl (.rk c next), g, Dir.right)
  | Sum.inl .mkTrail, g => (Sum.inl (.lk (m + 1) (.mg 2)), hs, Dir.stay)
  | Sum.inl (.lk 0 next), g => (Sum.inl next, g, Dir.stay)
  | Sum.inl (.lk (c + 1) next), g => (Sum.inl (.lk c next), g, Dir.left)
  | Sum.inl (.mg (j + 1)), g =>
      (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j)))), g, Dir.stay)
  | Sum.inl (.mg 0), g => (Sum.inl (.rk (2 * W + 1) (.exH m)), g, Dir.stay)
  | Sum.inl (.sh _ .halt next), g => (Sum.inl next, g, Dir.stay)
  | Sum.inl (.sh w s next), g =>
      let r := shδ w s g
      (Sum.inl (.sh w r.1 next), r.2.1, r.2.2)
  | Sum.inl (.bR pat next), g => (Sum.inl (.wr pat next), g, Dir.right)
  | Sum.inl (.wr [] next), g => (Sum.inl next, g, Dir.stay)
  | Sum.inl (.wr [x] next), g => (Sum.inl next, x, Dir.right)
  | Sum.inl (.wr (x :: y :: xs) next), g => (Sum.inl (.wr (y :: xs) next), x, Dir.right)
  | Sum.inl (.exH (n + 1)), g =>
      (Sum.inl (.sh (W - 1) .go (.wr (hhd :: cbody W (vOf M g)) (.ex (vOf M g) n))), hs, Dir.stay)
  | Sum.inl (.exH 0), g =>
      (Sum.inl (.wr (headcell W (M.blank.val)) (.hmw (M.blank.val))), g, Dir.stay)
  | Sum.inl (.ex v₀ (n + 1)), g =>
      (Sum.inl (.sh (W - 1) .go (.wr (hz :: cbody W (vOf M g)) (.ex v₀ n))), hs, Dir.stay)
  | Sum.inl (.ex v₀ 0), g => (Sum.inl (.hmw v₀), hm, Dir.stay)
  | Sum.inl (.hmw v₀), g => (Sum.inl (.home v₀), hm, Dir.stay)
  | Sum.inl (.home v₀), g =>
      (if g = hs then (Sum.inl (.lk (2 * k + 4) (.fin v₀)), hs, Dir.stay)
        else (Sum.inl (.home v₀), g, Dir.left))
  | Sum.inl (.pw [] v₀), g => (Sum.inl (.fin v₀), g, Dir.right)
  | Sum.inl (.pw [x] v₀), g => (Sum.inl (.fin v₀), x, Dir.stay)
  | Sum.inl (.pw (x :: y :: xs) v₀), g => (Sum.inl (.pw (y :: xs) v₀), x, Dir.left)
  | Sum.inl (.fin v₀), g =>
      (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt v₀))), hs, Dir.stay)
  | Sum.inl .dead, g => (Sum.inl .dead, g, Dir.stay)
  | Sum.inr s, g => (Sum.inr s, g, Dir.stay)

/-- **摊开机**：读入 `M` 的输入 `x`（一格一个 `inpB b`），造出定宽块编码。 -/
def setupTM (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) : TM (StS k K) ΓH where
  start := Sum.inl .goL
  accept := Sum.inl .dead
  reject := Sum.inl .dead
  blank := hz
  inp := inpB
  δ := sδ M dflt W m

theorem setupTM_blank (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    (setupTM M dflt W m).blank = hz := rfl

/-! ## 5. 转移表逐条 -/

theorem dGoL (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl .goL) g = (Sum.inl .mkWall, g, Dir.left) := rfl

theorem dMkWall (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl .mkWall) g
      = (Sum.inl (.lk (2 * k + 4) (.wr (preP M) (.rk (m + 1) .mkTrail))), hs, Dir.stay) := rfl

theorem dRkZero (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.rk 0 next)) g = (Sum.inl next, g, Dir.stay) := rfl

theorem dRkSucc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (c : ℕ) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.rk (c + 1) next)) g
      = (Sum.inl (.rk c next), g, Dir.right) := rfl

theorem dRk (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (c : ℕ) (hc : 1 ≤ c) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.rk c next)) g
      = (Sum.inl (.rk (c - 1) next), g, Dir.right) := by
  cases c with
  | zero => omega
  | succ c' => simpa using dRkSucc M dflt W m c' next g

theorem dMkTrail (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl .mkTrail) g
      = (Sum.inl (.lk (m + 1) (.mg 2)), hs, Dir.stay) := rfl

theorem dLkZero (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.lk 0 next)) g = (Sum.inl next, g, Dir.stay) := rfl

theorem dLkSucc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (c : ℕ) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.lk (c + 1) next)) g
      = (Sum.inl (.lk c next), g, Dir.left) := rfl

theorem dLk (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (c : ℕ) (hc : 1 ≤ c) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.lk c next)) g
      = (Sum.inl (.lk (c - 1) next), g, Dir.left) := by
  cases c with
  | zero => omega
  | succ c' => simpa using dLkSucc M dflt W m c' next g

theorem dMg (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (j : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.mg (j + 1))) g
      = (Sum.inl (.sh W .go (.bR (cellP M W) (.lk (W + 1) (.mg j)))),
          g, Dir.stay) := rfl

theorem dMgZero (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.mg 0)) g
      = (Sum.inl (.rk (2 * W + 1) (.exH m)), g, Dir.stay) := rfl

theorem dShHalt (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.sh w .halt next)) g = (Sum.inl next, g, Dir.stay) := rfl

theorem dB (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (pat : List ΓH) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.bR pat next)) g
      = (Sum.inl (.wr pat next), g, Dir.right) := rfl

theorem dWrNil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.wr [] next)) g = (Sum.inl next, g, Dir.stay) := rfl

theorem dWrOne (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (x : ΓH) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.wr [x] next)) g = (Sum.inl next, x, Dir.right) := rfl

theorem dWrCons (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (x y : ΓH) (xs : List ΓH) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.wr (x :: y :: xs) next)) g
      = (Sum.inl (.wr (y :: xs) next), x, Dir.right) := rfl

theorem dExHSucc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (n : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.exH (n + 1))) g
      = (Sum.inl (.sh (W - 1) .go (.wr (hhd :: cbody W (vOf M g)) (.ex (vOf M g) n))),
          hs, Dir.stay) := rfl

theorem dExHZero (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.exH 0)) g
      = (Sum.inl (.wr (headcell W (M.blank.val)) (.hmw (M.blank.val))), g, Dir.stay) := rfl

theorem dExSucc (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ n : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.ex v₀ (n + 1))) g
      = (Sum.inl (.sh (W - 1) .go (.wr (hz :: cbody W (vOf M g)) (.ex v₀ n))), hs, Dir.stay) := rfl

theorem dExZero (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.ex v₀ 0)) g = (Sum.inl (.hmw v₀), hm, Dir.stay) := rfl

theorem dHmw (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.hmw v₀)) g = (Sum.inl (.home v₀), hm, Dir.stay) := rfl

theorem dHomeWall (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) (v₀ : ℕ) :
    (setupTM M dflt W m).δ (Sum.inl (.home v₀)) hs
      = (Sum.inl (.lk (2 * k + 4) (.fin v₀)), hs, Dir.stay) := by
  simp [setupTM, sδ]

theorem dHomeOther (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ : ℕ) (g : ΓH) (h : g ≠ hs) :
    (setupTM M dflt W m).δ (Sum.inl (.home v₀)) g
      = (Sum.inl (.home v₀), g, Dir.left) := by
  simp only [setupTM, sδ, ite_eq_right (show ¬ (g = hs) from h)]

theorem dPwNil (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.pw [] v₀)) g = (Sum.inl (.fin v₀), g, Dir.right) := rfl

theorem dPwOne (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (x : ΓH) (v₀ : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.pw [x] v₀)) g = (Sum.inl (.fin v₀), x, Dir.stay) := rfl

theorem dPwCons (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (x y : ΓH) (xs : List ΓH) (v₀ : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.pw (x :: y :: xs) v₀)) g
      = (Sum.inl (.pw (y :: xs) v₀), x, Dir.left) := rfl

theorem dFin (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ)
    (v₀ : ℕ) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.fin v₀)) g
      = (Sum.inr (Sum.inl (StR.entry M.start (finOf dflt v₀))), hs, Dir.stay) := rfl

/-! ## 6. 模拟 `shiftRTM`：一步对齐 -/

/-- 模拟态不是 `halt` 时，本机一步就是 `shiftRTM W` 的一步。 -/
theorem dShOther (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m w : ℕ)
    (s : StSh) (h : s ≠ StSh.halt) (next : StCtx k K) (g : ΓH) :
    (setupTM M dflt W m).δ (Sum.inl (.sh w s next)) g
      = (Sum.inl (.sh w (shδ w s g).1 next), (shδ w s g).2.1, (shδ w s g).2.2) := by
  match s, h with
  | .go, _ => rfl
  | .seek, _ => rfl
  | .procH, _ => rfl
  | .proc, _ => rfl
  | .carr c kk, _ => rfl
  | .ret kk, _ => rfl

/-! ## 7. 安全用的小件 -/

theorem accept_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    (setupTM M dflt W m).accept = Sum.inl .dead := rfl

theorem reject_eq (M : TM (Fin k) (Fin K)) (dflt : Fin K) (W m : ℕ) :
    (setupTM M dflt W m).reject = Sum.inl .dead := rfl

/-- 非 `dead` 的控制态都不是 `accept`/`reject`。 -/
theorem ctx_ne_dead {k K : ℕ} (q : StCtx k K) (hq : q ≠ StCtx.dead) :
    (Sum.inl q : StS k K) ≠ Sum.inl .dead := by
  intro h
  exact hq (Sum.inl.inj h)

end SetupTM
end PvsNP
