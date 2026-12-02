import PvsNP.CmpStateTM

/-!
# L5r · 一元数值编码 `un`

交接卡：`CARD_L5r_一元编码.md`。

`CmpStateTM.cmpSt` 只会把带子上的**符号串**和 `target : List LSym` 逐格比，
而表项里的 `q / a / q' / a'` 都是自然数。本文件给出「自然数 → `List LSym`」的编码，
并把 `cmpSt` 的行为翻译成「状态区是不是正好 `n` 个」。

## 编码方案（一元 + 终止符）

* `un n = replicate n (st 0)` —— 纯一元，长度即数值；
* `unT n = un n ++ [st 1]` —— 带终止符 `st 1` 的一元码。

两者都用：`cmpSt` 直接比的是 `un n`（状态区就是 `n` 枚 `st 0`，没有多余记号），
而**两个字段连排**必须用 `unT`——纯一元连排有歧义
（`un 1 ++ un 2 = un 3 = un 2 ++ un 1`，见 `un_append_ambiguous`），
终止符 `st 1 ≠ st 0` 把每个字段的长度固定下来（见 `unT_app_inj` / `un_inj_on_codes`）。

## 桥接

`cmpSt (un n)` 扫到 `markS` 后：

* 状态区正好 `n` 枚 `st 0`、其后不是 `st _` ⇒ `acc`（`cmpSt_accept_un`）；
* 状态区只有 `j < n` 枚 `st 0`、其后不是 `st 0` ⇒ `rej`（`cmpSt_reject_un`）；
* 状态区已有 `n` 枚 `st 0` 却还跟着 `st _` ⇒ `rej`（`cmpSt_reject_un_more`）。

判据：零 `sorry` / 零 `admit` / 零新 axiom / 零 `native_decide`；
公理 ⊆ `{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace Unary

open PvsNP.TapeL5g

/-! ## 1. 编码 -/

/-- 一元编码：`n` ↦ `n` 枚 `st 0`。 -/
def un (n : ℕ) : List LSym := List.replicate n (LSym.st 0)

/-- 带终止符的一元编码：`un n` 后接一枚 `st 1`（终止符，连排时用来分段）。 -/
def unT (n : ℕ) : List LSym := un n ++ [LSym.st 1]

/-! ## 2. `un`：长度、单射、空串判定 -/

@[simp] theorem un_zero : un 0 = [] := rfl

/-- 递推形状：`un (n+1) = st 0 :: un n`。 -/
theorem un_succ (n : ℕ) : un (n + 1) = LSym.st 0 :: un n := by
  simp [un, List.replicate_succ]

/-- `Nat.succ` 版本的递推形状（归纳时直接可用）。 -/
theorem un_succ' (n : ℕ) : un n.succ = LSym.st 0 :: un n := un_succ n

/-- 长度就是数值。 -/
@[simp] theorem un_length (n : ℕ) : (un n).length = n := by
  simp [un]

/-- 连排加法：一元码对加法是「自由」的（这正是它不能连排的原因）。 -/
theorem un_append (a b : ℕ) : un (a + b) = un a ++ un b := by
  simp only [un]
  rw [List.replicate_add]

/-- 空串当且仅当数值为 `0`。 -/
theorem un_ne_nil_iff (n : ℕ) : un n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg List.length h
    simpa [un_length] using this
  · intro h
    rw [h]
    rfl

/-- 一元码单射：长度相同即数值相同。 -/
theorem un_injective {m n : ℕ} (h : un m = un n) : m = n := by
  have := congrArg List.length h
  simpa [un_length] using this

/-- 单射的 `iff` 形式。 -/
theorem un_injective_iff {m n : ℕ} : un m = un n ↔ m = n :=
  ⟨un_injective, fun h => by rw [h]⟩

/-! ## 3. `unT`：终止符码 -/

@[simp] theorem unT_length (n : ℕ) : (unT n).length = n + 1 := by
  simp [unT, un_length]

theorem unT_ne_nil (n : ℕ) : unT n ≠ [] := by
  intro h
  have := unT_length n
  rw [h] at this
  simp at this

theorem unT_injective {m n : ℕ} (h : unT m = unT n) : m = n := by
  have := congrArg List.length h
  simpa [unT_length] using this

/-- 两种编码的关系（按定义即成立）。 -/
theorem unT_eq (n : ℕ) : unT n = un n ++ [LSym.st 1] := rfl

/-- 终止符码的递推形状：多一枚 `st 0` 就多一层。 -/
theorem unT_succ (n : ℕ) : unT (n + 1) = LSym.st 0 :: unT n := by
  simp [unT, un_succ]

/-! ## 4. 连排单射（终止符的分段作用）

核心引理：两个一元串都以 `st 1` 终止时，等式左边的前导 `st 0` 段长度
唯一确定首字段——`st 1` 在 `un a` 里不出现，所以逐枚 `st 0` 剥皮即可。 -/

/-- 核心分段引理：`un a ++ st 1 :: X = un b ++ st 1 :: Y ⇒ a = b ∧ X = Y`。 -/
theorem un_cons_inj {a b : ℕ} {X Y : List LSym}
    (h : un a ++ LSym.st 1 :: X = un b ++ LSym.st 1 :: Y) : a = b ∧ X = Y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero =>
      -- 两边都从 `st 1` 开始：直接剥掉同一枚终止符
      simp only [un, List.replicate_zero, List.nil_append] at h
      cases h
      exact ⟨rfl, rfl⟩
    | succ k =>
      -- 左边以 `st 1` 开头，右边以 `st 0` 开头：矛盾
      rw [un_succ'] at h
      simp only [un, List.replicate_zero, List.nil_append] at h
      exact absurd h (by simp)
  | succ k ih =>
    rw [un_succ'] at h
    cases b with
    | zero =>
      -- 右边以 `st 1` 开头，左边以 `st 0` 开头：矛盾
      simp only [un, List.replicate_zero, List.nil_append] at h
      exact absurd h (by simp)
    | succ m =>
      rw [un_succ'] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, h'⟩ := h
      obtain ⟨hk, hX⟩ := ih h'
      exact ⟨by rw [hk], hX⟩

/-- 终止符码的连排单射：`unT a ++ X = unT b ++ Y ⇒ a = b ∧ X = Y`。 -/
theorem unT_app_inj {a b : ℕ} {X Y : List LSym}
    (h : unT a ++ X = unT b ++ Y) : a = b ∧ X = Y := by
  have h' : un a ++ LSym.st 1 :: X = un b ++ LSym.st 1 :: Y := by
    simpa [unT, List.append_assoc] using h
  exact un_cons_inj h'

/-- 两个整字段连排无歧义（卡 §2.2 `un_inj_on_codes`）。 -/
theorem un_inj_on_codes {a b a' b' : ℕ}
    (h : unT a ++ unT b = unT a' ++ unT b') : a = a' ∧ b = b' := by
  obtain ⟨ha, hrest⟩ := unT_app_inj (X := unT b) (Y := unT b') h
  exact ⟨ha, unT_injective hrest⟩

/-- 反例：纯一元连排确实有歧义（`1,2` 与 `2,1` 撞成三段）。 -/
theorem un_append_ambiguous : un 1 ++ un 2 = un 2 ++ un 1 := by
  decide

/-- 加终止符后同样的两位串不再相撞。 -/
theorem unT_append_distinct : unT 1 ++ unT 2 ≠ unT 2 ++ unT 1 := by
  intro h
  have := (un_inj_on_codes h).1
  exact absurd this (by decide)

/-! ## 5. 分段引理：短码是长码的前缀段 -/

/-- `j < n` 时 `un n = un j ++ st 0 :: un (n-j-1)`：短码之后紧跟的下一格就是 `st 0`。 -/
theorem un_split {j n : ℕ} (h : j < n) :
    un n = un j ++ LSym.st 0 :: un (n - j - 1) := by
  have hn : n = j + (1 + (n - j - 1)) := by omega
  calc un n = un (j + (1 + (n - j - 1))) := congrArg un hn
    _ = un j ++ un (1 + (n - j - 1)) := un_append j (1 + (n - j - 1))
    _ = un j ++ LSym.st 0 :: un (n - j - 1) := by
      have h1 : 1 + (n - j - 1) = (n - j - 1) + 1 := by omega
      rw [h1, un_succ]

/-! ## 6. 桥接：把 `cmpSt (un n)` 翻成「状态区正好几个」 -/

open PvsNP.CmpStateTM

/-- **接受**（正好 `n` 个）：状态区是 `un n` 后跟不以 `st _` 开头的尾巴 ⇒ `acc`。
步数 `pre.length + n + 3`（`pre.length + 1` 扫描 + `1` 跨 `markS` + `n` 比对 + `1` 收尾）。 -/
theorem cmpSt_accept_un (n : ℕ) (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (R : List LSym) (hR : ∀ (m : ℕ) (rs : List LSym), R ≠ LSym.st m :: rs) :
    ((cmpSt (un n)).run (pre.length + n + 3) (entCfg l a pre (un n ++ R))).state
      = FS.acc := by
  have h := cmpSt_accept (un n) l a pre ha hpre R hR
  simpa [un_length] using h

/-- **接受**（尾部正好到头）：状态区恰好是 `un n`，右边直接是空白 ⇒ `acc`。 -/
theorem cmpSt_accept_un_nil (n : ℕ) (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) :
    ((cmpSt (un n)).run (pre.length + n + 3) (entCfg l a pre (un n))).state
      = FS.acc := by
  have h := cmpSt_accept_un n l a pre ha hpre [] (fun m rs h => by cases h)
  simpa using h

/-- **拒绝**（不够 `n` 个）：状态区只有 `un j`（`j < n`）且其后首格不是 `st 0` ⇒ `rej`。
步数 `pre.length + j + 3`（没比到 `n` 就停了）。 -/
theorem cmpSt_reject_un {j n : ℕ} (hjn : j < n)
    (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (A' : List LSym) (hA : ∀ (c : LSym) (cs : List LSym), A' = c :: cs → c ≠ LSym.st 0) :
    ((cmpSt (un n)).run (pre.length + j + 3) (entCfg l a pre (un j ++ A'))).state
      = FS.rej := by
  have h := cmpSt_reject (un n) l a pre ha hpre (un j) (LSym.st 0) (un (n - j - 1))
    (un_split hjn) A' hA
  simpa [un_length] using h

/-- **拒绝**（多了）：状态区已有满 `n` 枚 `st 0` 却还跟着 `st _` ⇒ `rej`
（`cmpSt` 的收尾判定拒绝把状态区当数据区）。步数 `pre.length + n + 3`。 -/
theorem cmpSt_reject_un_more (n m : ℕ) (rs : List LSym)
    (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) :
    ((cmpSt (un n)).run (pre.length + n + 3)
      (entCfg l a pre (un n ++ LSym.st m :: rs))).state = FS.rej := by
  have hd := cmp_done (un n) l a pre ha hpre (LSym.st m :: rs)
  rw [un_length] at hd
  rw [show pre.length + n + 3 = (pre.length + n + 2) + 1 from by omega,
    (cmpSt (un n)).run_add (pre.length + n + 2) 1, hd, run_one, cmpGo_cons,
    step_cmp_nil_st]

/-- 比对不动带子（`R` 非空）：接受后整条带子逐格不变。 -/
theorem cmpSt_tape_un (n : ℕ) (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS)
    (c : LSym) (cs : List LSym) (hc : ∀ m, c ≠ LSym.st m) :
    tape ((cmpSt (un n)).run (pre.length + n + 3) (entCfg l a pre (un n ++ c :: cs)))
      = tape (entCfg l a pre (un n ++ c :: cs)) := by
  have h := cmpSt_tape_eq (un n) l a pre ha hpre c cs hc
  simpa [un_length] using h

/-- 比对不动带子（状态区正好到头）：带子只在末尾多一个显式化的空白。 -/
theorem cmpSt_tape_un_nil (n : ℕ) (l : List LSym) (a : LSym) (pre : List LSym)
    (ha : a ≠ LSym.markS) (hpre : ∀ x ∈ pre, x ≠ LSym.markS) :
    tape ((cmpSt (un n)).run (pre.length + n + 3) (entCfg l a pre (un n)))
      = tape (entCfg l a pre (un n)) ++ [none] := by
  have h := cmpSt_tape_accept_nil (un n) l a pre ha hpre
  simpa [un_length] using h

/-! ## 7. 小测（`decide`，不用 `native_decide`） -/

example : (un 3).length = 3 := by decide

example : un 2 ≠ un 3 := by decide

example : unT 0 = [LSym.st 1] := by decide

/-- 机器小测：状态区 `un 2` 后接空白 ⇒ 接受。 -/
example :
    ((cmpSt (un 2)).run 5 (entCfg [] (LSym.data 0) [] (un 2))).state = FS.acc := by
  decide

/-- 机器小测：状态区只有 1 枚 `st 0`、第 2 格是 `data 1` ⇒ 拒绝。 -/
example :
    ((cmpSt (un 2)).run 4
      (entCfg [] (LSym.data 0) [] (un 1 ++ [LSym.data 1]))).state = FS.rej := by
  decide

end Unary
end PvsNP
