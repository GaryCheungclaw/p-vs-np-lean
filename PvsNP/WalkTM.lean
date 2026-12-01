import PvsNP.StateMoveTM
import PvsNP.Seq

/-!
# S2-N99 · 两台「走路」机：回带首 `rewindM (n)` 与走到标记 `walkToMarkM`

前置 `PvsNP/StateMoveTM.lean`（`moveM` / `setStateM`）· `PvsNP/Seq.lean`（`TM.seq`）。
每台机器配四样：**精确**运行等式（步数写出具体表达式）、中途不停机、格数不涨、
摊平带子逐字不变。零 `sorry` / `admit` / 新 `axiom`。

| 段 | 机器 | 承重形状（精确，不是界） |
|---|---|---|
| §1 | `rewindM (n) : TM (Qrw n) Sym` | `run n ⟨0, P ++ [c], a, r⟩ = ⟨n, [], c, P.reverse ++ a :: r⟩`（`|P| + 1 = n`）|
| §2 | `walkToMarkM : TM Qwk Sym` | `run (|mid|+2) ⟨go, pre, a, mid ++ mark :: rest⟩ = ⟨done, mid.reverse ++ a :: pre, mark, rest⟩` |

## 0. 与交接卡的两处正面偏离（自检逼出来的，不是偷懒）

**① `rewindM` 带步数参数 `n`（状态集 `Fin (n+1)`），不是「零参数、对任意 `pre` 停机」。**
卡里那条对**任意** `pre` 要求停在 `left = []`，按字面是**假的**：`halted` 只看状态、`δ` 只看
`(状态, 读符号)`，与「头在第几格」无关（§6a `halt_tape_indep`，一行机检），故「读 `s` 且在最左格
就停」的机器在任何读到 `s` 的位置都会停。两条路：(a) **数步**——`rewindM n` 恰走 `n` 步停在
第 `0` 格且状态 `= accept`（本文选这条，与 `setStateM (width)` 同款、能直接 `seq`；代价是调用方
要知道「往左还有几格」，解释器里正是 `|left|` / `width`）；(b) 哨兵（`interpBase.toLeft` 的
`Sym.sep` 那类）——停在哨兵那格、且要求沿途无哨兵，§6b 给了它的反例。

**② `walkToMarkM` 停「第一次读到 `Sym.mark`」**，卡里这条成立：`mark` 在布局里唯一（`parseTape`
撞到第一个 `mark` 就收尾），故「第一次」判定得了又精确；前提只是「`mid` 里没有 `mark`」——
`mid` 是「入口到标记之间那段带子」，布局里就是 `data` / `tick`。

把两条 `_run` 等式两边用 `tapeOf` 摊开即见带子逐字相同、只有头动了——都只搬头不写格（不单列定理）。
-/

namespace PvsNP
namespace WalkTM

open PvsNP.UniversalSpaceSim
open PvsNP.TapeLayout
open PvsNP.InterpStep
open PvsNP.FixedStateBlock

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false

/-! ## 1. 回带首机 `rewindM (n)`

控制是计数器 `Fin (n+1)`：`⟨k⟩` = 已往左走了 `k` 步，`⟨n⟩` = 停机态（`= accept`）。
`δ` 不看读符号：`k < n` 就写回原符号、左移、`k+1`；`k = n` 原地停。故从不改带子内容、
只把读头搬到第 `0` 格——前提是入口真的在第 `n` 格。 -/

/-- 回带首机的状态集：走 `n` 步的计数器。 -/
abbrev Qrw (n : ℕ) := Fin (n + 1)

/-- 回带首机：从第 `n` 格往左走 `n` 步，停在带首（`left = []`）。 -/
def rewindM (n : ℕ) : TM (Qrw n) Sym where
  start := ⟨0, by omega⟩
  accept := ⟨n, by omega⟩
  reject := ⟨n, by omega⟩
  blank := Sym.data 0
  inp b := Sym.data (if b then 1 else 0)
  δ s a :=
    if _hs : s.val < n then (⟨s.val + 1, by omega⟩, a, Dir.left)
    else (⟨n, by omega⟩, a, Dir.stay)

/-! ### 1a 单步：计数器 `< n` 时写回原符号、左移一格 -/

theorem rewindM_step (n : ℕ) (s s' : Qrw n) (hss : s'.val = s.val + 1)
    (hs : s.val < n) (l : List Sym) (b a : Sym) (r : List Sym) :
    (rewindM n).step ⟨s, b :: l, a, r⟩ = ⟨s', l, b, a :: r⟩ := by
  have hne : ¬ (rewindM n).halted ⟨s, b :: l, a, r⟩ := by
    intro h
    have hval : s.val = n := h.elim (fun h => Fin.ext_iff.mp h) (fun h => Fin.ext_iff.mp h)
    omega
  have hdelta : (rewindM n).δ s a = (s', a, Dir.left) := by
    simp only [rewindM]
    rw [dif_pos hs]
    exact Prod.ext (Fin.ext (by simpa using hss.symm)) rfl
  rw [TM.step, if_neg hne, hdelta]
  simp [TM.move]

/-! ### 1b 承重：恰 `n` 步回到带首（精确等式，`|P| + 1 = n`）

入口 `⟨s, P ++ [c], a, r⟩`：物理带子 `c :: P.reverse ++ a :: r`，头在 `c` 那格（`P` 是
它左边 `|P|` 格）。走 `|P| + 1` 步头到带首，带子逐字不动。 -/

theorem rewindM_walk (n : ℕ) (P : List Sym) (c a : Sym) (r : List Sym) (s m : ℕ)
    (hPm : P.length = m) (hs : s + m + 1 ≤ n) :
    (rewindM n).run (m + 1) ⟨⟨s, by omega⟩, P ++ [c], a, r⟩
      = ⟨⟨s + m + 1, by omega⟩, [], c, P.reverse ++ a :: r⟩ := by
  induction P generalizing a r s m with
  | nil =>
      simp only [List.length_nil] at hPm; subst hPm
      simp [TM.run, TM.step, TM.halted, rewindM, TM.move, show s < n from by omega,
        show s ≠ n from by omega]
  | cons d ds ih =>
      rw [List.length_cons] at hPm
      have hm : m = ds.length + 1 := by omega
      subst hm
      have hstep : (rewindM n).run 1 ⟨⟨s, by omega⟩, (d :: ds) ++ [c], a, r⟩
          = ⟨⟨s + 1, by omega⟩, ds ++ [c], d, a :: r⟩ := by
        rw [List.cons_append]
        simp [TM.run, TM.step, TM.halted, rewindM, TM.move, show s < n from by omega,
          show s ≠ n from by omega]
      have hrec : (rewindM n).run (ds.length + 1) ⟨⟨s + 1, by omega⟩, ds ++ [c], d, a :: r⟩
          = ⟨⟨s + 1 + ds.length + 1, by omega⟩, [], c, ds.reverse ++ d :: a :: r⟩ :=
        ih d (a :: r) (s + 1) ds.length rfl (by omega)
      rw [show ds.length + 1 + 1 = 1 + (ds.length + 1) from by omega, TM.run_add, hstep, hrec,
        Cfg.mk.injEq]
      refine ⟨Fin.ext (by dsimp; omega), rfl, rfl, ?_⟩
      simp [List.reverse_cons, List.append_assoc]

/-- **§1 承重（回带首）**：`|P| + 1 = n`，`run n` 正好落在 `⟨accept, [], c, P.reverse ++ a :: r⟩`。 -/
theorem rewindM_run (n : ℕ) (P : List Sym) (c a : Sym) (r : List Sym)
    (hlen : P.length + 1 = n) :
    (rewindM n).run n ⟨⟨0, by omega⟩, P ++ [c], a, r⟩
      = ⟨⟨n, by omega⟩, [], c, P.reverse ++ a :: r⟩ := by
  subst hlen
  simpa using rewindM_walk (P.length + 1) P c a r 0 P.length rfl (by omega)

/-! ### 1c 中途不停机 · 格数不涨 · 带子不动 -/

theorem rewindM_step_val (n : ℕ) (s : Qrw n) (l : List Sym) (a : Sym) (r : List Sym)
    (hc : s.val < n) :
    ((rewindM n).step ⟨s, l, a, r⟩).state.val = s.val + 1 := by
  have hne : ¬ (rewindM n).halted ⟨s, l, a, r⟩ := by
    intro h
    have hval : s.val = n := h.elim (fun h => Fin.ext_iff.mp h) (fun h => Fin.ext_iff.mp h)
    omega
  have hdelta : (rewindM n).δ s a = (⟨s.val + 1, by omega⟩, a, Dir.left) := by
    simp only [rewindM]
    rw [dif_pos hc]
  rw [TM.step, if_neg hne, hdelta]
  cases l <;> simp [TM.move]

/-- 计时器：`t ≤ n` 步后计数器恰是 `⟨t⟩`（δ 不看读符号，故只需追踪状态）。 -/
theorem rewindM_val (n : ℕ) (P : List Sym) (c a : Sym) (r : List Sym) :
    ∀ t ≤ n, ((rewindM n).run t ⟨⟨0, by omega⟩, P ++ [c], a, r⟩).state.val = t := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [TM.run_succ]
      have h1 : ((rewindM n).run t ⟨⟨0, by omega⟩, P ++ [c], a, r⟩).state.val = t := ih (by omega)
      rw [rewindM_step_val n _ _ _ _ (by omega)]
      omega

/-- **§1 承重（不停机）**：`n` 步之内（不含第 `n` 步）都进不了 `accept` / `reject`。 -/
theorem rewindM_noHalt (n : ℕ) (P : List Sym) (c a : Sym) (r : List Sym)
    (hlen : P.length + 1 = n) :
    ∀ t < n, ¬ (rewindM n).halted ((rewindM n).run t ⟨⟨0, by omega⟩, P ++ [c], a, r⟩) := by
  intro t ht h
  have hv := rewindM_val n P c a r t (by omega)
  have hval : ((rewindM n).run t ⟨⟨0, by omega⟩, P ++ [c], a, r⟩).state.val = n :=
    h.elim (fun h => Fin.ext_iff.mp h) (fun h => Fin.ext_iff.mp h)
  omega

/-- **§1 承重（格数不涨）**：入口与出口 `zLen` 相等（涨 `0`）。 -/
theorem rewindM_space (n : ℕ) (P : List Sym) (c a : Sym) (r : List Sym)
    (hlen : P.length + 1 = n) :
    zLen ((rewindM n).run n ⟨⟨0, by omega⟩, P ++ [c], a, r⟩)
      = zLen (⟨⟨0, by omega⟩, P ++ [c], a, r⟩ : Cfg (Qrw n) Sym) := by
  rw [rewindM_run n P c a r hlen]
  simp only [zLen_mk, List.length_reverse, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## 2. 走到标记机 `walkToMarkM`

两状态 `go` / `done`：`go` 里读 `mark` 就原地停（`= accept = reject`），否则写回、右移。 -/

/-- 走到标记机的控制：`go` 右行，`done` 停机。 -/
inductive Qwk where
  | go : Qwk
  | done : Qwk
  deriving DecidableEq, Repr

/-- 走到标记机：从当前格一路右行，第一次读到 `Sym.mark` 就停在那格上。 -/
def walkToMarkM : TM Qwk Sym where
  start := Qwk.go
  accept := Qwk.done
  reject := Qwk.done
  blank := Sym.data 0
  inp b := Sym.data (if b then 1 else 0)
  δ s a :=
    match s with
    | Qwk.go => if a = Sym.mark then (Qwk.done, a, Dir.stay) else (Qwk.go, a, Dir.right)
    | Qwk.done => (Qwk.done, a, Dir.stay)

theorem walkToMarkM_step_cons (pre : List Sym) (a b : Sym) (r : List Sym)
    (ha : a ≠ Sym.mark) :
    (walkToMarkM).step ⟨Qwk.go, pre, a, b :: r⟩ = ⟨Qwk.go, a :: pre, b, r⟩ := by
  simp [TM.step, TM.halted, walkToMarkM, TM.move, ha]

theorem walkToMarkM_step_mark (pre : List Sym) (r : List Sym) :
    (walkToMarkM).step ⟨Qwk.go, pre, Sym.mark, r⟩ = ⟨Qwk.done, pre, Sym.mark, r⟩ := by
  simp [TM.step, TM.halted, walkToMarkM, TM.move]

/-- 分段形式（`c` 任意——机器不看它）：`|M₁| + 1` 步跨过 `M₁`，停在 `c` 上。 -/
theorem walkToMarkM_prefix (M₁ M₂ : List Sym) (c a : Sym) (pre : List Sym)
    (ha : a ≠ Sym.mark) (hM₁ : ∀ x ∈ M₁, x ≠ Sym.mark) :
    (walkToMarkM).run (M₁.length + 1) ⟨Qwk.go, pre, a, M₁ ++ c :: M₂⟩
      = ⟨Qwk.go, M₁.reverse ++ a :: pre, c, M₂⟩ := by
  induction M₁ generalizing pre a with
  | nil =>
      show (walkToMarkM).run 1 ⟨Qwk.go, pre, a, c :: M₂⟩ = ⟨Qwk.go, a :: pre, c, M₂⟩
      exact walkToMarkM_step_cons pre a c M₂ ha
  | cons d ds ih =>
      have hd : d ≠ Sym.mark := hM₁ d (List.mem_cons_self ..)
      have hds : ∀ x ∈ ds, x ≠ Sym.mark := fun x hx => hM₁ x (List.mem_cons_of_mem d hx)
      have hrec := ih (pre := a :: pre) (a := d) hd hds
      rw [List.length_cons]
      show (walkToMarkM).run (ds.length + 1)
          ((walkToMarkM).step ⟨Qwk.go, pre, a, d :: (ds ++ c :: M₂)⟩)
        = ⟨Qwk.go, (d :: ds).reverse ++ a :: pre, c, M₂⟩
      rw [walkToMarkM_step_cons pre a d (ds ++ c :: M₂) ha, hrec, Cfg.mk.injEq]
      simp [List.reverse_cons, List.append_assoc]

/-- **§2 承重（到标记）**：`|mid| + 1` 步后头正好落在 `mark` 上、状态 `go`。 -/
theorem walkToMarkM_arrive (pre : List Sym) (a : Sym) (mid rest : List Sym)
    (ha : a ≠ Sym.mark) (hmid : ∀ x ∈ mid, x ≠ Sym.mark) :
    (walkToMarkM).run (mid.length + 1) ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩
      = ⟨Qwk.go, mid.reverse ++ a :: pre, Sym.mark, rest⟩ :=
  walkToMarkM_prefix mid rest Sym.mark a pre ha hmid

/-- **§2 承重（精确运行等式）**：`|mid| + 2` 步、停机态、头在 `mark` 上。
前提两条：`hmid`（`mid` 里没有 `mark`）与 `ha`（头格本身不是 `mark`）。 -/
theorem walkToMarkM_run (pre : List Sym) (a : Sym) (mid rest : List Sym)
    (ha : a ≠ Sym.mark) (hmid : ∀ x ∈ mid, x ≠ Sym.mark) :
    (walkToMarkM).run (mid.length + 2) ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩
      = ⟨Qwk.done, mid.reverse ++ a :: pre, Sym.mark, rest⟩ := by
  have h1 : (walkToMarkM).run (mid.length + 2)
      ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩
      = (walkToMarkM).run 1 ((walkToMarkM).run (mid.length + 1)
          ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩) := by
    rw [show mid.length + 2 = (mid.length + 1) + 1 from rfl, TM.run_add]
  rw [h1, walkToMarkM_arrive pre a mid rest ha hmid]
  exact walkToMarkM_step_mark _ _

/-- **§2 承重（格数不涨）**。 -/
theorem walkToMarkM_space (pre : List Sym) (a : Sym) (mid rest : List Sym)
    (ha : a ≠ Sym.mark) (hmid : ∀ x ∈ mid, x ≠ Sym.mark) :
    zLen ((walkToMarkM).run (mid.length + 2) ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩)
      = zLen (⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩ : Cfg Qwk Sym) := by
  rw [walkToMarkM_run pre a mid rest ha hmid]
  simp only [zLen_mk, List.length_reverse, List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## 3. 每步至多变一格的「头位置 Lipschitz 界」（下界与上界，两边夹用）

`left` 的长度就是头的位置；`move` 只让它涨/落一格，故 `run t` 内 `|Δ| ≤ t`：上界用于
「停过机 ⇒ 头走不了多远」（§2 不停机），下界用于「走这么远至少这么多步」（§4）。 -/

theorem leftLen_step_lip {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (c : Cfg Q Γ) :
    (M.step c).left.length ≤ c.left.length + 1 ∧ c.left.length ≤ (M.step c).left.length + 1 := by
  obtain ⟨q, l, a, r⟩ := c
  by_cases h : M.halted ⟨q, l, a, r⟩
  · simp [TM.step, h]
  · rw [TM.step, if_neg h]
    obtain ⟨q', a', d⟩ := M.δ q a
    cases d with
    | stay => simp [TM.move]
    | left => cases l with
      | nil => simp [TM.move]
      | cons b l' => simp [TM.move]; omega
    | right => cases r with
      | nil => simp [TM.move]; omega
      | cons b r' => simp [TM.move]; omega

theorem leftLen_run_lip {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (M.run t c).left.length ≤ c.left.length + t ∧ c.left.length ≤ (M.run t c).left.length + t := by
  induction t generalizing c with
  | zero => exact ⟨by simp [TM.run], by simp [TM.run]⟩
  | succ t ih =>
      rw [TM.run_succ]
      obtain ⟨h1a, h1b⟩ := leftLen_step_lip M (M.run t c)
      obtain ⟨h2a, h2b⟩ := ih c
      exact ⟨by omega, by omega⟩

/-- **§2 承重（不停机）**：`|mid| + 2` 步之内每一步都进不了 `accept` / `reject`。论证：进
`done` 的唯一转移是 `δ(go, mark)`；若 `t` 步内停了则 `run` 从此不动，「出口左带长
`|mid|+1+|pre|`」撞上「每步至多涨一格」得 `t ≥ |mid|+1`，而第 `|mid|+1` 步状态是 `go`。 -/
theorem walkToMarkM_noHalt (pre : List Sym) (a : Sym) (mid rest : List Sym)
    (ha : a ≠ Sym.mark) (hmid : ∀ x ∈ mid, x ≠ Sym.mark) :
    ∀ t < mid.length + 2, ¬ (walkToMarkM).halted
      ((walkToMarkM).run t ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩) := by
  intro t ht hhalt
  have hfin := walkToMarkM_run pre a mid rest ha hmid
  have hfix : (walkToMarkM).run (mid.length + 2) ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩
      = (walkToMarkM).run t ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩ := by
    rw [show mid.length + 2 = t + (mid.length + 2 - t) from by omega, TM.run_add]
    exact TM.run_of_halted _ hhalt _
  have harr := walkToMarkM_arrive pre a mid rest ha hmid
  have hlen2 : ((walkToMarkM).run t ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩).left.length
      = mid.length + 1 + pre.length := by
    rw [← hfix, hfin]; simp; omega
  have hbound : ((walkToMarkM).run t ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩).left.length
      ≤ pre.length + t := by
    simpa using (leftLen_run_lip walkToMarkM t
      (⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩ : Cfg Qwk Sym)).1
  rw [hlen2] at hbound
  have ht' : t = mid.length + 1 := by omega
  rw [ht'] at hfix
  rw [harr] at hfix
  rw [hfin] at hfix
  have : Qwk.done = Qwk.go := congrArg (fun c : Cfg Qwk Sym => c.state) hfix
  exact Qwk.noConfusion this

/-! ## 4. 不是只证到上界：步数下界（与上面的精确值夹成等号） -/

/-- 回带首至少要 `|P| + 1` 步（实际恰 `|P| + 1`：`rewindM_run`）。 -/
theorem rewindM_run_ge (n : ℕ) (P : List Sym) (c a : Sym) (r : List Sym)
    (q : Qrw n) (x : Sym) (rr : List Sym) (t : ℕ)
    (h : (rewindM n).run t ⟨⟨0, by omega⟩, P ++ [c], a, r⟩ = ⟨q, [], x, rr⟩) :
    P.length + 1 ≤ t := by
  have h1 := (leftLen_run_lip (rewindM n) t ⟨⟨0, by omega⟩, P ++ [c], a, r⟩).2
  rw [h] at h1
  simpa using h1

/-- 到标记至少要 `|mid| + 1` 步（实际恰 `|mid| + 1` 到标记、`+2` 停机）。 -/
theorem walkToMarkM_run_ge (pre : List Sym) (a : Sym) (mid rest : List Sym)
    (q : Qwk) (x : Sym) (rr : List Sym) (t : ℕ)
    (h : (walkToMarkM).run t ⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩
        = ⟨q, mid.reverse ++ a :: pre, x, rr⟩) :
    mid.length + 1 ≤ t := by
  have h1 := (leftLen_run_lip (walkToMarkM) t
    (⟨Qwk.go, pre, a, mid ++ Sym.mark :: rest⟩ : Cfg Qwk Sym)).1
  rw [h] at h1
  simp at h1
  omega

/-! ## 5. 接口：出口形状直接对上 `setStateM` / `moveM` 的入口

- `setStateM_run` 入口 `⟨⟨0, _⟩, [], w, r⟩`（左带空、头在最左格）= `rewindM_run` 的出口
  `⟨⟨n, _⟩, [], c, P.reverse ++ a :: r⟩`，取 `w := c`、`r := P.reverse ++ a :: r`；且
  `⟨n⟩ = accept`，`TM.seq` 交接也成立。
- `moveM_right_run` 入口 `⟨Qmv.idle, pre.reverse, Sym.mark, c :: suf⟩`（头在 `mark` 上、
  左带是已走过部分的反序）= `walkToMarkM` 出口（入口左带取 `L₀.reverse` 时出口左带
  `mid.reverse ++ a :: L₀.reverse = (L₀ ++ a :: mid).reverse`，又是反序）。 -/

/-- 出口左带 `= (已走过部分).reverse`：`walkToMarkM` 的出口直接摆成 `moveM` 的入口形状。 -/
theorem walkToMarkM_exit_moveM_entry (L₀ mid rest : List Sym) (a : Sym)
    (ha : a ≠ Sym.mark) (hmid : ∀ x ∈ mid, x ≠ Sym.mark) :
    (walkToMarkM).run (mid.length + 2) ⟨Qwk.go, L₀.reverse, a, mid ++ Sym.mark :: rest⟩
      = ⟨Qwk.done, (L₀ ++ a :: mid).reverse, Sym.mark, rest⟩ := by
  rw [walkToMarkM_run L₀.reverse a mid rest ha hmid]
  simp only [List.reverse_append, List.reverse_cons, List.singleton_append, List.append_assoc]

/-! ## 6. 三条自检

### 6a 「对任意 `pre` 停在 `left = []`」不可能 —— 机检的核心事实

`halted` 与带子无关（所以「站在最左格」不能当停机条件）： -/

theorem halt_tape_indep {Q Γ : Type} (M : TM Q Γ) (q : Q) (l l' : List Γ) (a a' : Γ)
    (r r' : List Γ) : M.halted ⟨q, l, a, r⟩ ↔ M.halted ⟨q, l', a', r'⟩ := by
  simp [TM.halted]

/-! ### 6b 前提非空：具体算例真跑一遍（不是 `∃` 界、不是 `≤`） -/

-- 回带首：`n = 3`，带子 `… data 9 | 头 data 1`，3 步回到带首
example : (rewindM 3).run 3
    ⟨⟨0, by decide⟩, [Sym.data 5, Sym.data 7, Sym.data 9], Sym.data 1, [Sym.data 2]⟩
    = ⟨⟨3, by decide⟩, [], Sym.data 9, [Sym.data 7, Sym.data 5, Sym.data 1, Sym.data 2]⟩ :=
  rewindM_run 3 [Sym.data 5, Sym.data 7] (Sym.data 9) (Sym.data 1) [Sym.data 2] rfl

-- 走到标记：`data 6` 起、跨过 `[data 1, data 2]`，停在 `mark` 上
example : (walkToMarkM).run 4
    ⟨Qwk.go, [Sym.data 4], Sym.data 6, [Sym.data 1, Sym.data 2, Sym.mark, Sym.sep]⟩
    = ⟨Qwk.done, [Sym.data 2, Sym.data 1, Sym.data 6, Sym.data 4], Sym.mark, [Sym.sep]⟩ :=
  walkToMarkM_run [Sym.data 4] (Sym.data 6) [Sym.data 1, Sym.data 2] [Sym.sep]
    (by decide) (by decide)

-- 反例的味道：读符号停机会在任何同符号处提前停（这里 `mark` 不在最左，`left ≠ []`）
example : (walkToMarkM).run 2
    ⟨Qwk.go, [Sym.data 7], Sym.data 8, [Sym.mark, Sym.data 1, Sym.mark]⟩
    = ⟨Qwk.done, [Sym.data 8, Sym.data 7], Sym.mark, [Sym.data 1, Sym.mark]⟩ :=
  walkToMarkM_run [Sym.data 7] (Sym.data 8) [] [Sym.data 1, Sym.mark]
    (by decide) (fun x hx => by simp at hx)

/-! ### 6c 精确而非上界

- `rewindM_run` 恰 `n` 步，`rewindM_run_ge` 给下界 `|P| + 1`，两条夹成**等号**。
- `walkToMarkM_run` 恰 `|mid| + 2` 步，`walkToMarkM_run_ge` 给「到标记至少 `|mid| + 1`」，
  多出的那一步正是「读到 `mark` 才停机」那一步。
- `_space` 是**等式**（`zLen` 两端相等），不是 `≤`。 -/

/-! ## 7. 公理自检 -/
#print axioms rewindM_walk
#print axioms rewindM_run
#print axioms rewindM_noHalt
#print axioms rewindM_space
#print axioms walkToMarkM_run
#print axioms walkToMarkM_noHalt
#print axioms walkToMarkM_space
#print axioms walkToMarkM_exit_moveM_entry
#print axioms halt_tape_indep
#print axioms rewindM_run_ge
#print axioms walkToMarkM_run_ge
end WalkTM
end PvsNP
