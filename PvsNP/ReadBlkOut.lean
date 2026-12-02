import PvsNP.HornerLemmas

/-!
# L7af · 带值出口的读块机 `readBlkOutTM`（accept 态本身就装值）

交接卡：`CARD_L7af_带值出口读块.md`。

## 为什么要单做一台

`readBlkCntTM`（`ReadFieldRead.lean`）的 `accept` 是**固定状态** `k * 2^k`，
终点状态不可能等于第 j 格的值；值只能留在 Horner 轨迹里、或走带面。
本机改口径：**没有「单独的 accept」**，走完 k 位直接停在**值状态**上，
读它的人按状态读值 —— 出口自带值，可直接接下一台机。

## 状态编码

状态集 `Fin (2^k + 2)`：

* `0 … 2^k-1` —— **值状态**，`acc` 即已读位的 Horner 值；
* `2^k` —— `bad`（坏符号 / 位数不对时进，本机作 `reject`）；
* `2^k+1` —— 备用（本机作 `accept`，成功路径**永不**进入）。

因为读相位不需要计数器（不区分「读到第几位」，只靠带面记号判定收尾），
状态直接就是累加值：读一位 `acc ↦ acc * 2 + b`。

## 位序与收尾

起点：某格**最右的 `sep`**，state = `0`；读 `sep` 左移一步；随后向左读 k 位，
`acc ← acc*2 + b`（Horner）；格内低位在前，故读序是高位在前，
读满 k 位有 `acc = n % 2^k`（`HornerLemmas.valList_rev_bits`）。

第 `k+1` 步（1 步起点 + k 步读位）后：**state = 值**、读头落在格前一格 `l0`、
带面一字不改。此后若再被驱动，`l0` 是坏符号（约定 `Bad l0`）⇒ 进 `2^k`（reject）；
所以「停机」= 在第 `k+1` 步读完时**取状态**，`k+2` 步才进 reject 兜底。

## 与 `readBlkCntTM` 的口径差异（头注必读）

| | `readBlkCntTM` | 本机 `readBlkOutTM` |
|---|---|---|
| 状态集 | `Fin (k*2^k+2)`（`cnt`,`acc` 双编码） | `Fin (2^k+2)`（只装值） |
| 成功终点 | 固定 `accept = k*2^k` | **值状态本身**（`acc < 2^k`） |
| 值在哪 | Horner 轨迹 / 带面 | **状态里** |
| 步数 | `k+1` | `k+1` |

判据：零 `sorry` / `admit` / 新 `axiom` / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadBlkOut

open PvsNP.TapeV3 PvsNP.ReadBlockTM PvsNP.HornerLemmas

/-! ## 1. 字母表记号 -/

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 位符号 `x ↦ some (b x)`。 -/
abbrev bsym (x : ℕ) : Γ := some (V3Sym.b x)

/-- 坏符号：读相位撞上它们就进 `bad`（格内位数不足 / 撞段界 / 空白）。 -/
def Bad (g : Γ) : Prop :=
  g = some V3Sym.hd ∨ g = some V3Sym.start ∨ g = some V3Sym.endCfg ∨
    g = some V3Sym.endSt ∨ g = none

/-! ## 2. 状态空间与编码 -/

/-- 状态空间：`2^k` 个值态 + `bad` + 备用。 -/
abbrev Q (k : ℕ) : Type := Fin (2 ^ k + 2)

def startS (k : ℕ) : Q k := ⟨0, by positivity⟩

/-- 坏符号出口（本机作 reject）。 -/
def badS (k : ℕ) : Q k := ⟨2 ^ k, by omega⟩

/-- 备用态（本机作 accept，成功路径永不进入）。 -/
def spareS (k : ℕ) : Q k := ⟨2 ^ k + 1, by omega⟩

/-- 状态编码：`n ↦ ⟨n⟩`（超界兜底到备用态，防御性）。 -/
def mkQ (k n : ℕ) : Q k :=
  if h : n < 2 ^ k + 2 then ⟨n, h⟩ else spareS k

theorem mkQ_eq {k n : ℕ} (h : n < 2 ^ k + 2) : mkQ k n = ⟨n, h⟩ := by
  simp [mkQ, h]

theorem mkQ_val {k n : ℕ} (h : n < 2 ^ k + 2) : (mkQ k n).val = n := by
  rw [mkQ_eq h]

/-- 值态都在合法区间里。 -/
theorem lt_bound {k n : ℕ} (h : n < 2 ^ k) : n < 2 ^ k + 2 := by omega

theorem startS_eq_mkQ (k : ℕ) : startS k = mkQ k 0 := by
  have hb : (0 : ℕ) < 2 ^ k + 2 := by positivity
  rw [mkQ_eq hb]; exact Fin.ext rfl

/-! ## 3. 转移函数 -/

/-- 纯数值转移：值态读位做 Horner；坏符号 / 位数不对进 `2^k`；出口态自环。 -/
def rdδ (k qv : ℕ) (a : Γ) : ℕ × Γ × Dir :=
  if qv < 2 ^ k then
    match a with
    | some (V3Sym.b x) =>
        if x ≤ 1 then
          if qv * 2 + x < 2 ^ k then (qv * 2 + x, a, Dir.left)
          else (2 ^ k, a, Dir.stay)
        else (2 ^ k, a, Dir.stay)
    | some V3Sym.sep => if qv = 0 then (0, a, Dir.left) else (2 ^ k, a, Dir.stay)
    | _ => (2 ^ k, a, Dir.stay)
  else (qv, a, Dir.stay)

/-- **带值出口的读块机**：从格尾 `sep` 向左 Horner 读 k 位，停在值状态。 -/
def readBlkOutTM (k : ℕ) : TM (Q k) Γ where
  start := startS k
  accept := spareS k
  reject := badS k
  blank := none
  inp := fun b => bsym (if b then 1 else 0)
  δ := fun q a =>
    let r := rdδ k q.val a
    (mkQ k r.1, r.2.1, r.2.2)

/-- 值态不撞 accept / reject。 -/
theorem not_halted_lt {k : ℕ} (q : Q k) (h : q.val < 2 ^ k) (l : List Γ) (g : Γ)
    (r : List Γ) : ¬ (readBlkOutTM k).halted ⟨q, l, g, r⟩ := by
  rintro (hacc | hrej)
  · have hv : q.val = 2 ^ k + 1 := by
      simpa [readBlkOutTM, spareS] using congrArg Fin.val hacc
    omega
  · have hv : q.val = 2 ^ k := by
      simpa [readBlkOutTM, badS] using congrArg Fin.val hrej
    omega

/-! ## 4. 转移方程 -/

/-- 值态读好位：`acc ↦ acc*2+x`，左移（Horner 一步）。 -/
theorem rdδ_go (k acc x : ℕ) (haccK : acc < 2 ^ k) (hx : x ≤ 1)
    (hz : acc * 2 + x < 2 ^ k) :
    rdδ k acc (bsym x) = (acc * 2 + x, bsym x, Dir.left) := by
  simp [rdδ, bsym, haccK, hx, hz]

/-- 起始步：state 值 0 读 `sep` ⇒ 左移。 -/
theorem rdδ_sep0 (k : ℕ) (a : Γ) (ha : a = some V3Sym.sep) :
    rdδ k 0 a = (0, a, Dir.left) := by
  subst ha
  simp [rdδ]

/-- 坏符号 ⇒ 进 `2^k`（stay）。 -/
theorem rdδ_bad (k acc : ℕ) (a : Γ) (haccK : acc < 2 ^ k) (hbad : Bad a) :
    rdδ k acc a = (2 ^ k, a, Dir.stay) := by
  rcases hbad with h | h | h | h | h <;> subst h <;> simp [rdδ, haccK]

/-- 坏位（`x ≥ 2`）⇒ 进 `2^k`（stay）。 -/
theorem rdδ_bit_bad (k acc x : ℕ) (haccK : acc < 2 ^ k) (hx : ¬ x ≤ 1) :
    rdδ k acc (bsym x) = (2 ^ k, bsym x, Dir.stay) := by
  simp [rdδ, bsym, haccK, hx]

/-! ## 5. 单步 -/

@[simp] theorem run_zero (k : ℕ) (c : Cfg (Q k) Γ) : (readBlkOutTM k).run 0 c = c := rfl

theorem run_succ (k t : ℕ) (c : Cfg (Q k) Γ) :
    (readBlkOutTM k).run (t + 1) c = (readBlkOutTM k).run t ((readBlkOutTM k).step c) := rfl

/-- 累计步：读一位，state 走 `acc → acc*2+x`，读头左移。 -/
theorem step_go (k acc x : ℕ) (_hk : 1 ≤ k) (haccK : acc < 2 ^ k) (hx : x ≤ 1)
    (hz : acc * 2 + x < 2 ^ k) (l r : List Γ) :
    (readBlkOutTM k).step ⟨mkQ k acc, l, bsym x, r⟩
      = ⟨mkQ k (acc * 2 + x), l.tail, l.headD none, bsym x :: r⟩ := by
  have hbound : acc < 2 ^ k + 2 := lt_bound haccK
  have hltq : (mkQ k acc).val < 2 ^ k := by rw [mkQ_val hbound]; exact haccK
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l (bsym x) r)]
  show (readBlkOutTM k).move (mkQ k (rdδ k (mkQ k acc).val (bsym x)).1) l
      (rdδ k (mkQ k acc).val (bsym x)).2.1 r (rdδ k (mkQ k acc).val (bsym x)).2.2 = _
  rw [mkQ_val hbound, rdδ_go k acc x haccK hx hz]
  show (readBlkOutTM k).move (mkQ k (acc * 2 + x)) l (bsym x) r Dir.left = _
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- 起始步：从 `sep` 左移一格（state 值 0 保持）。 -/
theorem step_sep (k : ℕ) (_hk : 1 ≤ k) (l r : List Γ) :
    (readBlkOutTM k).step ⟨startS k, l, some V3Sym.sep, r⟩
      = ⟨startS k, l.tail, l.headD none, some V3Sym.sep :: r⟩ := by
  have hb : (0 : ℕ) < 2 ^ k + 2 := by positivity
  rw [startS_eq_mkQ]
  have hltq : (mkQ k 0).val < 2 ^ k := by rw [mkQ_val hb]; exact Nat.two_pow_pos k
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l (some V3Sym.sep) r)]
  show (readBlkOutTM k).move (mkQ k (rdδ k (mkQ k 0).val (some V3Sym.sep)).1) l
      (rdδ k (mkQ k 0).val (some V3Sym.sep)).2.1 r
      (rdδ k (mkQ k 0).val (some V3Sym.sep)).2.2 = _
  rw [mkQ_val hb, rdδ_sep0 k _ rfl]
  show (readBlkOutTM k).move (mkQ k 0) l (some V3Sym.sep) r Dir.left = _
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- 坏符号 ⇒ 进 `badS`（reject），头与带面不动。 -/
theorem step_bad (k acc : ℕ) (haccK : acc < 2 ^ k) (l : List Γ) (bad : Γ) (r : List Γ)
    (hbad : Bad bad) :
    (readBlkOutTM k).step ⟨mkQ k acc, l, bad, r⟩ = ⟨badS k, l, bad, r⟩ := by
  have hbound : acc < 2 ^ k + 2 := lt_bound haccK
  have hltq : (mkQ k acc).val < 2 ^ k := by rw [mkQ_val hbound]; exact haccK
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l bad r)]
  show (readBlkOutTM k).move (mkQ k (rdδ k (mkQ k acc).val bad).1) l
      (rdδ k (mkQ k acc).val bad).2.1 r (rdδ k (mkQ k acc).val bad).2.2 = _
  rw [mkQ_val hbound, rdδ_bad k acc bad haccK hbad]
  show (readBlkOutTM k).move (mkQ k (2 ^ k)) l bad r Dir.stay = _
  have hmk : mkQ k (2 ^ k) = badS k := by
    have h : 2 ^ k < 2 ^ k + 2 := by omega
    rw [mkQ_eq h]; exact Fin.ext rfl
  rw [hmk]
  rfl

/-- 带面（自左向右）：读头左边反序、读头、读头右边。 -/
def tapeOf {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 非空表的 `headD`/`tail` 重组。 -/
theorem cons_headD_tail {α : Type} (d : α) {l : List α} (h : l ≠ []) :
    l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

/-! ## 6. 主定理：读满 k 位停在值状态 -/

/-- 从「读头在某位、state = `acc`」出发，读完整条 `x :: t` 恰 `(x::t).length` 步，
state = `walkVal acc (x::t)`，带面按读头扫过的顺序重排。
`pre` 是已读位的倒序前缀（右侧），`(x::t).tail.map bsym ++ L` 是左侧剩余位及上下文。 -/
theorem run_cons (k : ℕ) (hk : 1 ≤ k) :
    ∀ (j acc x : ℕ) (t : List ℕ) (pre L R : List Γ),
      j + (x :: t).length = k → acc < 2 ^ j → x ≤ 1 → (∀ y ∈ t, y ≤ 1) →
      (readBlkOutTM k).run (x :: t).length
        ⟨mkQ k acc, ((x :: t).tail.map bsym) ++ L, bsym x,
          pre ++ (some V3Sym.sep :: R)⟩
      = ⟨mkQ k (walkVal acc (x :: t)), L.tail, L.headD none,
          ((x :: t).reverse.map bsym) ++ pre ++ (some V3Sym.sep :: R)⟩ := by
  intro j acc x t
  induction t generalizing j acc x with
  | nil =>
    intro pre L R hjk hacc hx _
    have hcnt : j + 1 = k := by simpa using hjk
    have haccK : acc < 2 ^ k := by
      have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hz' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k := by rw [hcnt] at hz'; exact hz'
    rw [show (x :: []).length = 1 from rfl, show (1 : ℕ) = 0 + 1 from rfl, run_succ, run_zero]
    rw [step_go k acc x hk haccK hx hz]
    simp [walkVal]
  | cons y t' ih =>
    intro pre L R hjk hacc hx hgood
    have hy : y ≤ 1 := hgood y (by simp)
    have hgood' : ∀ z ∈ t', z ≤ 1 := fun z hz => hgood z (by simp [hz])
    have hlen : j + 1 + (y :: t').length = k := by
      simp only [List.length_cons] at hjk ⊢; omega
    have haccK : acc < 2 ^ k := by
      have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hacc' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k :=
      lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show (x :: y :: t').length = (y :: t').length + 1 from rfl, run_succ,
      step_go k acc x hk haccK hx hz]
    have htail : (List.map bsym (x :: y :: t').tail ++ L).tail = (t'.map bsym) ++ L := by
      rw [List.tail_append_of_ne_nil (by simp), ← List.map_tail]
      rfl
    have hhead : (List.map bsym (x :: y :: t').tail ++ L).headD none = bsym y := by simp
    rw [htail, hhead]
    simpa only [List.tail_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.cons_append, List.append_assoc, List.nil_append, walkVal] using
      ih (j + 1) (acc * 2 + x) y (bsym x :: pre) L R hlen hacc' hy hgood'

/-- **`readBlkOut_run`**：从格尾 `sep` 起恰 `k + 1` 步，停在**值状态** `n % 2^k`，
读头落在格前一格 `l0`，带面不变。 -/
theorem readBlkOut_run (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    (readBlkOutTM k).run (k + 1)
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨mkQ k (n % 2 ^ k), L', l0, (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
  have hlen : ((bits k n).reverse).length = k := by simp [bits_length]
  have hne : (bits k n).reverse ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hvs : (blk k n).reverse.map some = (bits k n).reverse.map bsym := by
    simp [blk, List.map_reverse, List.map_map, Function.comp_def]
  have hbits : ∀ b ∈ (bits k n).reverse, b ≤ 1 := by
    intro b hb
    have hb' : b ∈ bits k n := List.mem_reverse.mp hb
    simp only [bits, List.mem_map, List.mem_range] at hb'
    obtain ⟨i, _, rfl⟩ := hb'
    have h2 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hval : walkVal 0 ((bits k n).reverse) = n % 2 ^ k := by
    rw [walkVal_zero, valList_rev_bits]
  have hdecomp : (bits k n).reverse = (bits k n).reverse.headD 0 :: (bits k n).reverse.tail :=
    (cons_headD_tail 0 hne).symm
  have hlen' : 0 + ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k := by
    rw [← hdecomp]; simpa using hlen
  rw [show k + 1 = 1 + k from by omega, (readBlkOutTM k).run_add]
  rw [show (readBlkOutTM k).run 1
      ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = (readBlkOutTM k).step
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩ from
    (by rw [show (1:ℕ) = 0 + 1 from rfl, run_succ, run_zero])]
  have hmain := run_cons k hk 0 0 ((bits k n).reverse.headD 0) ((bits k n).reverse.tail)
    [] (l0 :: L') R hlen' (by norm_num : (0:ℕ) < 2 ^ 0)
    (hbits _ (by rw [hdecomp]; exact List.mem_cons_self ..))
    (fun z hz => hbits z (by rw [hdecomp]; exact List.mem_cons_of_mem _ hz))
  rw [show ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k from by omega] at hmain
  rw [step_sep k hk, hvs, hdecomp, startS_eq_mkQ]
  have hrevX : ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).reverse = bits k n := by
    rw [← hdecomp, List.reverse_reverse]
  rw [hrevX, ← hdecomp, hval] at hmain
  rw [show List.map bsym (bits k n) = List.map some (blk k n) from by
    simp [blk, List.map_map, Function.comp_def]] at hmain
  simp only [List.nil_append, List.append_nil] at hmain
  exact hmain

/-- **出口值**：`k+1` 步后的状态读数恰为格值 `n % 2^k`。 -/
theorem readBlkOut_val (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    ((readBlkOutTM k).run (k + 1)
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩).state.val
      = n % 2 ^ k := by
  rw [readBlkOut_run k n hk l0 L' R]
  exact mkQ_val (lt_bound (Nat.mod_lt _ (Nat.two_pow_pos k)))

/-- **带子逐格不变**。 -/
theorem readBlkOut_tape_eq (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    tapeOf ((readBlkOutTM k).run (k + 1)
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩)
      = tapeOf (⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
        : Cfg (Q k) Γ) := by
  rw [readBlkOut_run k n hk l0 L' R]
  simp only [tapeOf, List.reverse_append, List.reverse_cons, List.reverse_reverse,
    List.map_reverse, List.append_assoc, List.cons_append]
  congr 1

/-! ## 7. 坏符号路线 -/

/-- **`readBlkOut_bad`**：值态撞坏符号 ⇒ 恰 1 步进 `2^k`（reject），带面不动。 -/
theorem readBlkOut_bad (k acc : ℕ) (_hk : 1 ≤ k) (haccK : acc < 2 ^ k)
    (l : List Γ) (bad : Γ) (r : List Γ) (hbad : Bad bad) :
    (readBlkOutTM k).run 1 ⟨mkQ k acc, l, bad, r⟩ = ⟨badS k, l, bad, r⟩ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ, run_zero]
  exact step_bad k acc haccK l bad r hbad

/-- 进 `badS` 后正式停机（`halted` 成立，不再动）。 -/
theorem readBlkOut_bad_halted (k : ℕ) (l : List Γ) (bad : Γ) (r : List Γ) :
    (readBlkOutTM k).halted ⟨badS k, l, bad, r⟩ :=
  Or.inr rfl

/-! ## 8. decide 小测：`k = 2`、`n = 1`（位串 `[1,0]`，高位在前读作 `0,1`） -/

example : bits 2 1 = [1, 0] := by decide

/-- `k+1 = 3` 步后停在值状态 `1 = n`（1 位起点 + 2 位读）。 -/
example : ((readBlkOutTM 2).run 3
    ⟨startS 2, [bsym 0, bsym 1], some V3Sym.sep, []⟩).state.val = 1 := by decide

/-- 出口值就是 `n % 2^k`。 -/
example : ((readBlkOutTM 2).run 3
    ⟨startS 2, [bsym 0, bsym 1], some V3Sym.sep, []⟩).state.val = 1 % 2 ^ 2 := by decide

/-- 坏符号（`n = 2` 时读 2 位足够，但这里直接喂 `hd`）⇒ 1 步进 `2^2 = 4`。 -/
example : ((readBlkOutTM 2).run 1
    ⟨startS 2, [], some V3Sym.hd, []⟩).state.val = 4 := by decide

/-! ## 9. 公理检查 -/

#print axioms rdδ_go
#print axioms rdδ_bad
#print axioms step_go
#print axioms run_cons
#print axioms readBlkOut_run
#print axioms readBlkOut_val
#print axioms readBlkOut_tape_eq
#print axioms readBlkOut_bad

end ReadBlkOut
end PvsNP
