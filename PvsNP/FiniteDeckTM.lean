import PvsNP.InlineCertCompiler

/-!
# S2-N117 · 有限状态铺带机（**前九段一元**，第一段交付）

交接卡：`CARD_S2-N117_有限状态铺带机.md`。目标是把 `InlineCertCompiler.decodeQueryCert`
的函数级解码落成**一台** `TM (Fin k) (Fin m)`（`k`/`m` 是具体小数），不做仿真。
本文件交**前九段（九个一元头）的铺带相**；表段（`3k·m` 项，计数放带上）**未做**，
缺口逐条写在文末 §9。

## 机器

`deckTM : TM (Fin 11) (Fin 4)`：

* 状态 `0..8` = 「已读过 `i` 段，正在扫第 `i+1` 段」——**段索引在状态里**（11 个状态，
  不是无界计数器）；
* 状态 `9 = accept`、`10 = reject`；
* 字母表 `Fin 4`：`0`、`1`（输入位）、`2`（blank）、`3`（fail 标记）；
* 行为：右扫；读到 `1` 原地右移；读到段终止符 `0` 就进入下一段状态并右移；
  在段索引 `< 9` 时读到 blank ⇒ 写 fail 标记 `3` 并进 `reject`；
  第 9 段终止符读完 ⇒ `accept` 停。

**铺带语义**：左带（最近格在前）恰好是已消费前缀的**逐符号镜像**，所以九段一元
（`encNats [k,m,d,st,ac,rj,bl,i0,i1]`）原封不动地「铺」在左带上——它正是
`InlineCertCompiler.encodeCert c` 的**前九个一元段**（`encodeCert_deck`）。

## 交付（全部证明，零 `sorry`）

| 定理 | 内容 |
|---|---|
| `run_segS` | 一段 `1ᵐ 0` 恰 `m+1` 步（状态 `q ≤ 8` ⇒ `sNext q`） |
| `run_nats_sym` | 九段整体：恰 `|encNats ns|` 步，左带 = 九段镜像，状态 = `sPlus q |ns|` |
| `deckTM_run_of_readNats` | `readNats 9 w = some (ns,r)` ⇒ 停在 `accept`，左带 = 九段镜像 |
| `deckTM_run_fail` | `readNats 9 w = none` ⇒ 恰 `|w|+1` 步后 `reject`，头上 fail 标记 |
| `deckTM_spec` | 主接口：`∃ t ≤ 2·(|w|+1)²`，停机且（成功 ⇒ 左带铺出九段 / 失败 ⇒ fail 标记） |
| `encodeCert_deck` | 九段铺带 = `encodeCert c` 的前缀（与真编码**逐字对齐**） |

## 步数：为什么主接口写**二次界**

本相本身是**线性**的（`|encNats ns|` 步，`deckTM_run_of_readNats` 精确给出）。
但**整台解码器不可能线性**：单带判定 `{1ⁿ0z}` 匹配有 `Ω(n²/log n)` 下界
（`CollapseInlineDecodeTM.lean` 头注）。本相只是前缀扫描，整机界的二次项由表段
（每项回扫带尾计数器）贡献；主接口 `deckTM_spec` 因此只登记 `≤ 2·(|w|+1)²`，
**不**声称整机线性。

零 `sorry` / 零 `admit` / 零新 `axiom`；公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PvsNP
namespace FiniteDeck

open PvsNP.TapeDecoder
open PvsNP.InlineCertCompiler

/-! ## 1. 字母表、状态、转移 -/

/-- 输入位 `false` 的带符号。 -/
def b0 : Fin 4 := 0
/-- 输入位 `true` 的带符号。 -/
def b1 : Fin 4 := 1
/-- 空白。 -/
def bbl : Fin 4 := 2
/-- fail 标记。 -/
def bmk : Fin 4 := 3

/-- 输入嵌入。 -/
def bIn : Bool → Fin 4
  | true => b1
  | false => b0

/-- 接受状态（第 9 段读完）。 -/
def sAcc : Fin 11 := 9
/-- 拒绝状态（不足 9 段就撞到空白）。 -/
def sRej : Fin 11 := 10

/-- 段索引 +1 的下一状态（`q` 还在扫地，`q.val < 9`）。 -/
def sNext (q : Fin 11) (h : (q : ℕ) < 9) : Fin 11 := ⟨(q : ℕ) + 1, by omega⟩

@[simp] theorem sNext_val (q : Fin 11) (hq : (q : ℕ) < 9) :
    ((sNext q hq : Fin 11) : ℕ) = (q : ℕ) + 1 := rfl

/-- 转移：扫 `1` 右移；遇段终止符 `0` 进入下一段；撞空白写 fail 标记并拒绝。 -/
def delta (q : Fin 11) (a : Fin 4) : Fin 11 × Fin 4 × Dir :=
  if h : (q : ℕ) < 9 then
    (if (a : ℕ) = 1 then (q, b1, Dir.right)
     else if (a : ℕ) = 0 then (sNext q h, b0, Dir.right)
     else (sRej, bmk, Dir.stay))
  else (q, a, Dir.stay)

/-- **铺带机（前九段）**：11 个状态、4 个符号，与输入完全无关。 -/
def deckTM : TM (Fin 11) (Fin 4) where
  start := ⟨0, by omega⟩
  accept := sAcc
  reject := sRej
  blank := bbl
  inp := bIn
  δ := delta

/-- 状态 `< 9` 时不在接受态。 -/
theorem ne_acc {q : Fin 11} (h : (q : ℕ) < 9) : q ≠ sAcc := by
  intro hh; rw [hh] at h; simp [sAcc] at h

/-- 状态 `< 9` 时不在拒绝态。 -/
theorem ne_rej {q : Fin 11} (h : (q : ℕ) < 9) : q ≠ sRej := by
  intro hh; rw [hh] at h; simp [sRej] at h

/-! ## 2. 单步语义 -/

/-- 在 `1` 上右移（右端非空）。 -/
theorem step_one (q : Fin 11) (hq : (q : ℕ) < 9)
    (L : List (Fin 4)) (a : Fin 4) (R : List (Fin 4)) :
    deckTM.step ⟨q, L, b1, a :: R⟩ = ⟨q, b1 :: L, a, R⟩ := by
  simp [TM.step, TM.halted, deckTM, delta, TM.move, b0, b1, bbl, bmk, hq,
    ne_acc hq, ne_rej hq]

/-- 在 `1` 上右移（右端已尽 ⇒ 补 blank）。 -/
theorem step_one_nil (q : Fin 11) (hq : (q : ℕ) < 9) (L : List (Fin 4)) :
    deckTM.step ⟨q, L, b1, []⟩ = ⟨q, b1 :: L, bbl, []⟩ := by
  simp [TM.step, TM.halted, deckTM, delta, TM.move, b0, b1, bbl, bmk, hq,
    ne_acc hq, ne_rej hq]

/-- 读到段终止符 `0`：进下一段状态并右移（右端非空）。 -/
theorem step_zero (q : Fin 11) (hq : (q : ℕ) < 9)
    (L : List (Fin 4)) (a : Fin 4) (R : List (Fin 4)) :
    deckTM.step ⟨q, L, b0, a :: R⟩ = ⟨sNext q hq, b0 :: L, a, R⟩ := by
  simp [TM.step, TM.halted, deckTM, delta, TM.move, b0, b1, bbl, bmk, hq, sNext,
    ne_acc hq, ne_rej hq]

/-- 读到段终止符 `0`（右端已尽 ⇒ 头落到空白）。 -/
theorem step_zero_nil (q : Fin 11) (hq : (q : ℕ) < 9) (L : List (Fin 4)) :
    deckTM.step ⟨q, L, b0, []⟩ = ⟨sNext q hq, b0 :: L, bbl, []⟩ := by
  simp [TM.step, TM.halted, deckTM, delta, TM.move, b0, b1, bbl, bmk, hq, sNext,
    ne_acc hq, ne_rej hq]

/-- 撞空白：原地写 fail 标记，进拒绝态。 -/
theorem step_blank (q : Fin 11) (hq : (q : ℕ) < 9)
    (L : List (Fin 4)) (R : List (Fin 4)) :
    deckTM.step ⟨q, L, bbl, R⟩ = ⟨sRej, L, bmk, R⟩ := by
  simp [TM.step, TM.halted, deckTM, delta, TM.move, b0, b1, bbl, bmk, hq,
    ne_acc hq, ne_rej hq]

/-! ## 3. 段内扫描（精确步数） -/

/-- `1ᵐ` 左拼一个 `1`（把「右带里 m 个 1」换成「左带里 m+1 个 1」）。 -/
theorem replicate_cons_append (m : ℕ) (a : Fin 4) (L : List (Fin 4)) :
    List.replicate m a ++ a :: L = a :: (List.replicate m a ++ L) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, ih]

/-- 左带再长一个 `1`。 -/
theorem cons_replicate_append (n : ℕ) (L : List (Fin 4)) :
    b1 :: (List.replicate n b1 ++ L) = List.replicate (n + 1) b1 ++ L := by
  rw [List.replicate_succ, List.cons_append]

/-- 核心：头在 `1` 上、其后 `m` 个 `1`、再一个 `0` ⇒ `m+1` 步走到 `0` 上。 -/
theorem run_ones_scan : ∀ (m : ℕ) (q : Fin 11) (hq : (q : ℕ) < 9)
    (L : List (Fin 4)) (a : Fin 4) (R : List (Fin 4)),
    deckTM.run (m + 1) ⟨q, L, b1, List.replicate m b1 ++ b0 :: a :: R⟩
      = ⟨q, List.replicate (m + 1) b1 ++ L, b0, a :: R⟩
  | 0, q, hq, L, a, R => by
    show deckTM.step ⟨q, L, b1, b0 :: a :: R⟩ = _
    rw [step_one q hq L b0 (a :: R)]
    simp
  | m + 1, q, hq, L, a, R => by
    show deckTM.run (m + 1)
      (deckTM.step ⟨q, L, b1, List.replicate (m + 1) b1 ++ b0 :: a :: R⟩) = _
    rw [show deckTM.step ⟨q, L, b1, List.replicate (m + 1) b1 ++ b0 :: a :: R⟩
          = ⟨q, b1 :: L, b1, List.replicate m b1 ++ b0 :: a :: R⟩ by
        rw [show List.replicate (m + 1) b1 ++ b0 :: a :: R
              = b1 :: (List.replicate m b1 ++ b0 :: a :: R) by
            rw [List.replicate_succ, List.cons_append]]
        exact step_one q hq L b1 (List.replicate m b1 ++ b0 :: a :: R)]
    rw [run_ones_scan m q hq (b1 :: L) a R]
    rw [replicate_cons_append, cons_replicate_append (m + 1) L]

/-- 核心（段后即空）：头在 `1` 上、其后 `m` 个 `1`、再无 ⇒ `m+1` 步走到 `0`。 -/
theorem run_ones_scan_nil : ∀ (m : ℕ) (q : Fin 11) (hq : (q : ℕ) < 9)
    (L : List (Fin 4)),
    deckTM.run (m + 1) ⟨q, L, b1, List.replicate m b1 ++ [b0]⟩
      = ⟨q, List.replicate (m + 1) b1 ++ L, b0, []⟩
  | 0, q, hq, L => by
    show deckTM.step ⟨q, L, b1, [b0]⟩ = _
    rw [step_one q hq L b0 []]
    simp
  | m + 1, q, hq, L => by
    show deckTM.run (m + 1)
      (deckTM.step ⟨q, L, b1, List.replicate (m + 1) b1 ++ [b0]⟩) = _
    rw [show deckTM.step ⟨q, L, b1, List.replicate (m + 1) b1 ++ [b0]⟩
          = ⟨q, b1 :: L, b1, List.replicate m b1 ++ [b0]⟩ by
        rw [show List.replicate (m + 1) b1 ++ [b0]
              = b1 :: (List.replicate m b1 ++ [b0]) by
            rw [List.replicate_succ, List.cons_append]]
        exact step_one q hq L b1 (List.replicate m b1 ++ [b0])]
    rw [run_ones_scan_nil m q hq (b1 :: L)]
    rw [replicate_cons_append, cons_replicate_append (m + 1) L]

/-- 一段 `m+1` 个 `1` + 终止符 `0` 恰 `m+2` 步（段后还有符号 `a`）。 -/
theorem run_seg_succ (m : ℕ) (q : Fin 11) (hq : (q : ℕ) < 9)
    (L : List (Fin 4)) (a : Fin 4) (R : List (Fin 4)) :
    deckTM.run (m + 2) ⟨q, L, b1, List.replicate m b1 ++ b0 :: a :: R⟩
      = ⟨sNext q hq, b0 :: (List.replicate (m + 1) b1 ++ L), a, R⟩ := by
  have h1 : deckTM.run (m + 2) ⟨q, L, b1, List.replicate m b1 ++ b0 :: a :: R⟩
      = deckTM.run 1 (deckTM.run (m + 1) ⟨q, L, b1, List.replicate m b1 ++ b0 :: a :: R⟩) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, TM.run_add]
  rw [h1, run_ones_scan m q hq L a R]
  show deckTM.step ⟨q, List.replicate (m + 1) b1 ++ L, b0, a :: R⟩ = _
  rw [step_zero q hq (List.replicate (m + 1) b1 ++ L) a R]

/-- 一段（段后即空）：头落到空白。 -/
theorem run_seg_succ_nil (m : ℕ) (q : Fin 11) (hq : (q : ℕ) < 9) (L : List (Fin 4)) :
    deckTM.run (m + 2) ⟨q, L, b1, List.replicate m b1 ++ [b0]⟩
      = ⟨sNext q hq, b0 :: (List.replicate (m + 1) b1 ++ L), bbl, []⟩ := by
  have h1 : deckTM.run (m + 2) ⟨q, L, b1, List.replicate m b1 ++ [b0]⟩
      = deckTM.run 1 (deckTM.run (m + 1) ⟨q, L, b1, List.replicate m b1 ++ [b0]⟩) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, TM.run_add]
  rw [h1, run_ones_scan_nil m q hq L]
  show deckTM.step ⟨q, List.replicate (m + 1) b1 ++ L, b0, []⟩ = _
  rw [step_zero_nil q hq (List.replicate (m + 1) b1 ++ L)]

/-! ## 4. 符号侧配置：`startCfgT` -/

/-- 带侧的「位上符号」（空 ⇒ 空白）。 -/
def hdS : List (Fin 4) → Fin 4
  | [] => bbl
  | a :: _ => a

/-- 带侧的「其余带子」。 -/
def tlS : List (Fin 4) → List (Fin 4)
  | [] => []
  | _ :: t => t

/-- 「状态 `q`、头在带子 `X` 首位」的配置。 -/
def startCfgT (q : Fin 11) (L : List (Fin 4)) (X : List (Fin 4)) : Cfg (Fin 11) (Fin 4) :=
  ⟨q, L, hdS X, tlS X⟩

theorem startCfgT_nil (q : Fin 11) (L : List (Fin 4)) :
    startCfgT q L [] = ⟨q, L, bbl, []⟩ := rfl

theorem startCfgT_cons (q : Fin 11) (L : List (Fin 4)) (a : Fin 4) (t : List (Fin 4)) :
    startCfgT q L (a :: t) = ⟨q, L, a, t⟩ := rfl

/-- 一位 `1` 的转移（任意后继带子）。 -/
theorem step_sym_true (q : Fin 11) (hq : (q : ℕ) < 9) (L : List (Fin 4)) (X : List (Fin 4)) :
    deckTM.step (startCfgT q L (b1 :: X)) = startCfgT q (b1 :: L) X := by
  cases X with
  | nil => rw [startCfgT_cons, startCfgT_nil]; exact step_one_nil q hq L
  | cons a R => rw [startCfgT_cons, startCfgT_cons]; exact step_one q hq L a R

/-- 一位 `0` 的转移：段索引 +1。 -/
theorem step_sym_false (q : Fin 11) (hq : (q : ℕ) < 9) (L : List (Fin 4)) (X : List (Fin 4)) :
    deckTM.step (startCfgT q L (b0 :: X)) = startCfgT (sNext q hq) (b0 :: L) X := by
  cases X with
  | nil => rw [startCfgT_cons, startCfgT_nil]; exact step_zero_nil q hq L
  | cons a R => rw [startCfgT_cons, startCfgT_cons]; exact step_zero q hq L a R

/-- **一段（符号侧）**：`1ᵐ 0` 恰 `m+1` 步，状态 `q → sNext q`。 -/
theorem run_segS (m : ℕ) (q : Fin 11) (hq : (q : ℕ) < 9) (L : List (Fin 4))
    (X : List (Fin 4)) :
    deckTM.run (m + 1) (startCfgT q L (List.replicate m b1 ++ b0 :: X))
      = startCfgT (sNext q hq) (b0 :: (List.replicate m b1 ++ L)) X := by
  cases m with
  | zero =>
    rw [show List.replicate 0 b1 ++ b0 :: X = b0 :: X from rfl]
    cases X with
    | nil => rw [startCfgT_nil]; exact step_zero_nil q hq L
    | cons a R => rw [startCfgT_cons]; exact step_zero q hq L a R
  | succ k =>
    rw [show List.replicate (k + 1) b1 ++ b0 :: X
          = b1 :: (List.replicate k b1 ++ b0 :: X) by
        rw [List.replicate_succ, List.cons_append]]
    rw [show startCfgT q L (b1 :: (List.replicate k b1 ++ b0 :: X))
          = ⟨q, L, b1, List.replicate k b1 ++ b0 :: X⟩ from rfl]
    cases X with
    | nil =>
      rw [show List.replicate k b1 ++ b0 :: ([] : List (Fin 4))
            = List.replicate k b1 ++ [b0] from rfl]
      rw [run_seg_succ_nil k q hq L, startCfgT_nil]
    | cons a R =>
      rw [run_seg_succ k q hq L a R, startCfgT_cons]

/-! ## 5. 九段整体（`readNats 9` 对齐） -/

/-- 位串映射到带符号。 -/
def sEnc (ns : List ℕ) : List (Fin 4) := (encNats ns).map bIn

/-- `encNats` 的 cons 形（`encNat x = 1ˣ 0`）。 -/
theorem encNats_cons (x : ℕ) (xs : List ℕ) :
    encNats (x :: xs) = List.replicate x true ++ false :: encNats xs := by
  show List.replicate x true ++ [false] ++ encNats xs
      = List.replicate x true ++ false :: encNats xs
  rw [List.append_assoc, List.singleton_append]

theorem sEnc_cons (x : ℕ) (xs : List ℕ) :
    sEnc (x :: xs) = List.replicate x b1 ++ b0 :: sEnc xs := by
  simp [sEnc, encNats_cons, List.map_append, bIn]

/-- 位侧的「位上符号」（空 ⇒ 空白）。 -/
def hdSym : List Bool → Fin 4
  | [] => bbl
  | b :: _ => bIn b

/-- 位侧的「其余带子」。 -/
def tlSym : List Bool → List (Fin 4)
  | [] => []
  | _ :: t => t.map bIn

theorem hdS_map_bIn : ∀ (r : List Bool), hdS (r.map bIn) = hdSym r
  | [] => rfl
  | _ :: _ => rfl

theorem tlS_map_bIn : ∀ (r : List Bool), tlS (r.map bIn) = tlSym r
  | [] => rfl
  | _ :: _ => rfl

/-- 状态值平移（`q.val + k ≤ 9`）。 -/
def sPlus (q : Fin 11) (k : ℕ) (h : (q : ℕ) + k ≤ 9) : Fin 11 :=
  ⟨(q : ℕ) + k, by omega⟩

theorem sPlus_zero (q : Fin 11) (h : (q : ℕ) + 0 ≤ 9) : sPlus q 0 h = q :=
  Fin.ext (by simp [sPlus])

theorem sPlus_one (q : Fin 11) (hq : (q : ℕ) < 9) :
    sPlus q 1 (by omega) = sNext q hq :=
  Fin.ext rfl

/-- **九段铺带主引理**（从状态 `q` 起）：`q.val + |ns| ≤ 9` 时，机器恰跑 `Σ(nᵢ+1)` 步，
停在状态 `sPlus q |ns|`，左带 = 已铺九段编码的镜像接上原左带。 -/
theorem run_nats_sym (ns : List ℕ) (T : List (Fin 4)) (q : Fin 11)
    (hq : (q : ℕ) + ns.length ≤ 9) (L : List (Fin 4)) :
    deckTM.run ((ns.map (fun n => n + 1)).sum) (startCfgT q L (sEnc ns ++ T))
      = startCfgT (sPlus q ns.length hq) ((sEnc ns).reverse ++ L) T := by
  induction ns generalizing q L with
  | nil =>
    show deckTM.run 0 (startCfgT q L (sEnc [] ++ T))
      = startCfgT (sPlus q 0 hq) ((sEnc []).reverse ++ L) T
    rw [sPlus_zero]
    show startCfgT q L ([] ++ T) = startCfgT q ([] ++ L) T
    simp [sEnc]
  | cons x xs ih =>
    rw [List.length_cons] at hq
    rw [sEnc_cons, List.append_assoc, List.cons_append]
    rw [List.map_cons, List.sum_cons]
    rw [TM.run_add]
    rw [run_segS x q (by omega) L (sEnc xs ++ T)]
    rw [ih (sNext q (by omega)) (by simp only [sNext_val]; omega)
      (b0 :: (List.replicate x b1 ++ L))]
    have hleft : (sEnc xs).reverse ++ (b0 :: (List.replicate x b1 ++ L))
        = (sEnc (x :: xs)).reverse ++ L := by
      rw [sEnc_cons]
      simp [List.reverse_append, List.reverse_replicate]
    rw [hleft]
    have hstate : sPlus (sNext q (by omega)) xs.length (by simp only [sNext_val]; omega)
        = sPlus q (List.length (x :: xs)) hq := by
      apply Fin.ext
      simp [sPlus, sNext, List.length_cons]
      omega
    rw [hstate, sEnc_cons]

/-- `encNats` 的长度 = 各段 `(n+1)` 之和。 -/
theorem length_encNats : ∀ (ns : List ℕ),
    (encNats ns).length = (ns.map (fun n => n + 1)).sum
  | [] => rfl
  | x :: xs => by
    rw [encNats_cons, List.length_append, List.length_replicate, List.length_cons,
      List.map_cons, List.sum_cons, length_encNats xs]
    omega

/-! ## 6. 失败相：不足九段 -/

/-- 串里的段终止符个数（`false` 的个数）。 -/
def zeros : List Bool → ℕ
  | [] => 0
  | false :: t => zeros t + 1
  | true :: t => zeros t

theorem zeros_replicate_true (n : ℕ) : zeros (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ]; simp [zeros, ih]

/-- `encNat n` 恰贡献一个 `0`。 -/
theorem zeros_encNat (n : ℕ) (r : List Bool) :
    zeros (TapeDecoder.encNat n ++ r) = zeros r + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show TapeDecoder.encNat (n + 1) ++ r = true :: (TapeDecoder.encNat n ++ r) by
      simp [TapeDecoder.encNat, List.replicate_succ, List.cons_append]]
    simp only [zeros]
    exact ih

/-- **失败相运行**：段数不够 ⇒ `|w|+1` 步扫到空白、写 fail 标记。 -/
theorem run_fail_mapped : ∀ (w : List Bool) (q : Fin 11), (q : ℕ) < 9 →
    ∀ (L : List (Fin 4)), zeros w + (q : ℕ) < 9 →
    deckTM.run (w.length + 1) (startCfgT q L (w.map bIn))
      = ⟨sRej, (w.map bIn).reverse ++ L, bmk, []⟩
  | [], q, hq, L, _ => by
    show deckTM.step ⟨q, L, bbl, []⟩ = _
    rw [step_blank q hq L []]
    simp
  | true :: t, q, hq, L, hz => by
    show deckTM.run (t.length + 1) (deckTM.step (startCfgT q L ((true :: t).map bIn))) = _
    rw [show (true :: t).map bIn = b1 :: t.map bIn from rfl]
    rw [step_sym_true q hq L (t.map bIn)]
    rw [run_fail_mapped t q hq (b1 :: L) (by have h := hz; simp only [zeros] at h; omega)]
    simp [List.reverse_cons, List.append_assoc]
  | false :: t, q, hq, L, hz => by
    show deckTM.run (t.length + 1) (deckTM.step (startCfgT q L ((false :: t).map bIn))) = _
    rw [show (false :: t).map bIn = b0 :: t.map bIn from rfl]
    rw [step_sym_false q hq L (t.map bIn)]
    rw [run_fail_mapped t (sNext q hq)
      (by have h := hz; simp only [zeros] at h
          show ((sNext q hq : Fin 11) : ℕ) < 9
          rw [sNext_val]; omega)
      (b0 :: L)
      (by have h := hz; simp only [zeros] at h
          show zeros t + ((sNext q hq : Fin 11) : ℕ) < 9
          rw [sNext_val]; omega)]
    simp [List.reverse_cons, List.append_assoc]

/-- **失败判据**：`readNats 9` 失败 ⇔ 段终止符不足 9 个。 -/
theorem readNats_none_zeros : ∀ (k : ℕ) (w : List Bool), readNats k w = none → zeros w < k
  | 0, _, h => by simp [readNats] at h
  | k + 1, w, h => by
    rw [readNats] at h
    cases hb : readNat w with
    | none =>
      have hall := readNat_none_all_true w hb
      rw [eq_replicate_of_all_true w hall, zeros_replicate_true]
      exact Nat.succ_pos k
    | some p =>
      obtain ⟨n, r⟩ := p
      rw [hb] at h
      simp only [Option.bind_some] at h
      cases hr : readNats k r with
      | none =>
        rw [hr] at h
        have hz := readNats_none_zeros k r hr
        have hsplit := (readNat_eq_some_iff w n r).mp hb
        rw [hsplit, zeros_encNat]
        omega
      | some q => rw [hr] at h; simp at h

/-! ## 7. 主定理 -/

theorem init_eq_startCfgT (w : List Bool) :
    deckTM.init w = startCfgT (⟨0, by omega⟩ : Fin 11) [] (w.map bIn) := by
  cases w <;> rfl

/-- **成功相**：`readNats 9 w = some (ns,r)` ⇒ 恰 `|encNats ns|` 步后 `accept`，
左带铺出九段一元（镜像）。 -/
theorem deckTM_run_of_readNats (w : List Bool) (ns : List ℕ) (r : List Bool)
    (h : readNats 9 w = some (ns, r)) :
    deckTM.run (encNats ns).length (deckTM.init w)
      = ⟨sAcc, ((encNats ns).map bIn).reverse, hdSym r, tlSym r⟩ := by
  obtain ⟨hlen, hw⟩ := (readNats_eq_some_iff 9 w ns r).mp h
  have hsum := length_encNats ns
  have hrun := run_nats_sym ns (r.map bIn) (⟨0, by omega⟩ : Fin 11)
    (by simp only [Fin.val_zero, Nat.zero_add]; omega) []
  have hstate : sPlus (⟨0, by omega⟩ : Fin 11) ns.length
      (by simp only [Fin.val_zero, Nat.zero_add]; omega) = sAcc := by
    apply Fin.ext
    simp [sPlus, sAcc]
    omega
  rw [hstate] at hrun
  rw [init_eq_startCfgT, hsum, hw]
  rw [show (encNats ns ++ r).map bIn = sEnc ns ++ r.map bIn by
    simp [sEnc, List.map_append]]
  rw [hrun]
  simp [sEnc, startCfgT, hdS_map_bIn, tlS_map_bIn]

/-- **失败相（整串）**：`readNats 9 w = none` ⇒ 恰 `|w|+1` 步后 `reject`，头上 fail 标记。 -/
theorem deckTM_run_fail (w : List Bool) (h : readNats 9 w = none) :
    deckTM.run (w.length + 1) (deckTM.init w)
      = ⟨sRej, (w.map bIn).reverse, bmk, []⟩ := by
  have hz := readNats_none_zeros 9 w h
  rw [init_eq_startCfgT]
  simpa using run_fail_mapped w (⟨0, by omega⟩ : Fin 11) (by simp) []
    (by simpa using hz)

/-- 线性 ≤ 二次（登记整机所需的界形状）。 -/
theorem le_two_mul_sq (n : ℕ) (h : 1 ≤ n) : n ≤ 2 * n ^ 2 := by
  nlinarith [Nat.zero_le n]

/-- **主接口**：`deckTM` 在 `≤ 2·(|w|+1)²` 步内停机；成功则左带铺出九段一元，
失败则写 fail 标记。与 `decodeQueryCert` 的**前九段**逐字对齐（见 `encodeCert_deck`）。 -/
theorem deckTM_spec (w : List Bool) :
    ∃ t, t ≤ 2 * (w.length + 1) ^ 2 ∧ deckTM.haltsWithin w t ∧
      ((∃ ns r, readNats 9 w = some (ns, r) ∧
          (deckTM.run t (deckTM.init w)).state = deckTM.accept ∧
          (deckTM.run t (deckTM.init w)).left = ((encNats ns).map bIn).reverse) ∨
       (readNats 9 w = none ∧
          (deckTM.run t (deckTM.init w)).state = deckTM.reject ∧
          (deckTM.run t (deckTM.init w)).head = bmk)) := by
  by_cases hs : ∃ ns r, readNats 9 w = some (ns, r)
  · obtain ⟨ns, r, h⟩ := hs
    have hw := ((readNats_eq_some_iff 9 w ns r).mp h).2
    have hle : (encNats ns).length ≤ w.length := by
      rw [hw, List.length_append]; exact Nat.le_add_right _ _
    have hbound : (encNats ns).length ≤ 2 * (w.length + 1) ^ 2 := by
      have := le_two_mul_sq (w.length + 1) (Nat.succ_le_succ (Nat.zero_le _))
      nlinarith
    refine ⟨(encNats ns).length, hbound, ?_, Or.inl ⟨ns, r, h, ?_, ?_⟩⟩
    · unfold TM.haltsWithin
      rw [deckTM_run_of_readNats w ns r h]
      exact Or.inl rfl
    · rw [deckTM_run_of_readNats w ns r h]
      rfl
    · rw [deckTM_run_of_readNats w ns r h]
  · have hn : readNats 9 w = none := by
      cases hh : readNats 9 w with
      | none => rfl
      | some p => exact absurd ⟨p.1, p.2, hh⟩ hs
    have hbound : w.length + 1 ≤ 2 * (w.length + 1) ^ 2 := by
      have := le_two_mul_sq (w.length + 1) (Nat.succ_le_succ (Nat.zero_le _))
      nlinarith
    refine ⟨w.length + 1, hbound, ?_, Or.inr ⟨hn, ?_, ?_⟩⟩
    · unfold TM.haltsWithin
      rw [deckTM_run_fail w hn]
      exact Or.inr rfl
    · rw [deckTM_run_fail w hn]
      rfl
    · rw [deckTM_run_fail w hn]

/-! ## 8. 与真编码对齐：九段铺带 = `encodeCert c` 的前缀 -/

/-- **对齐定理**：`encodeCert c` 恰是「九个头的一元编码」接「表的编码」。 -/
theorem encodeCert_deck (c : Cert) :
    encodeCert c =
      encNats [c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1] ++ CodeBits.encNats c.flat := by
  simp [encodeCert, TapeDecoder.encNats, TapeDecoder.encNat, CodeBits.unary,
    CodeBits_encNats_eq, List.append_assoc]

/-- **在真编码上的铺带**：对任何证书 `c`，机器在 `encodeCert c` 上前九段铺带后
左带 = 九个头的镜像，停在 9 号状态（`accept`），余下带子是表段编码。 -/
theorem deckTM_run_encodeCert (c : Cert) :
    deckTM.run (encNats [c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1]).length
        (deckTM.init (encodeCert c)) =
      ⟨sAcc,
        ((encNats [c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1]).map bIn).reverse,
        hdSym (CodeBits.encNats c.flat), tlSym (CodeBits.encNats c.flat)⟩ := by
  rw [encodeCert_deck]
  have hread : readNats 9 (encNats [c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1]
      ++ CodeBits.encNats c.flat)
      = some ([c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1], CodeBits.encNats c.flat) := by
    simpa using readNats_encNats
      ([c.k, c.m, c.d, c.st, c.ac, c.rj, c.bl, c.if0, c.if1] : List ℕ)
      (CodeBits.encNats c.flat)
  exact deckTM_run_of_readNats _ _ _ hread

/-! ## 9. 未完成（诚实清单）

1. **表段未做**：卡要求「表段 `3k·m` 项的计数器**放带上**」。本文件只做到前九段一元；
   表段需要「读 `3k·m` 段 + 与 `k,m`（已在带上的一元数）做乘法比较」，未实现。
2. **`deckTM_spec` 只覆盖前九段**：成功分支的带子内容 = 九段一元（= `encodeCert c` 的前缀，
   `encodeCert_deck`），不是 `decodeQueryCert w` 的完整编码（缺表段 + `z,S` 三段）。
   完整桥（含 `decodeCert` 的 `WF` 检查：`st<k` 等一元比较）未做。
3. **步数**：本相线性是**真命题**（`deckTM_run_of_readNats` 精确）；整机界按卡要求
   只登记二次形状 `deckTM_spec`，其真实二次项来自表段回扫（未做，见卡 §2 引用
   `CollapseInlineDecodeTM.lean` 的 `Ω(n²/log n)` 下界说明）。
-/

end FiniteDeck
end PvsNP

#print axioms PvsNP.FiniteDeck.run_nats_sym
#print axioms PvsNP.FiniteDeck.deckTM_run_of_readNats
#print axioms PvsNP.FiniteDeck.deckTM_run_fail
#print axioms PvsNP.FiniteDeck.deckTM_spec
#print axioms PvsNP.FiniteDeck.encodeCert_deck
#print axioms PvsNP.FiniteDeck.deckTM_run_encodeCert
