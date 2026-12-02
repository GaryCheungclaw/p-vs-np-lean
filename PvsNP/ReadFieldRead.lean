import PvsNP.HornerLemmas

/-!
# L7w · 读字段的「读相位」：带位数计数器的单格读取机 `readBlkCntTM`

交接卡：`CARD_L7w_读相位计数器.md`。

## 位序方向（首句结论）

**格内低位在前、读头从格尾 `sep` 起向左走**，所以实际读到的顺序是**高位在前**：
`cell k n = b₀ b₁ … b_{k-1} sep`，从 `sep` 向左依次读到 `b_{k-1}, b_{k-2}, …, b₀`。
每读一位做 `acc ← acc * 2 + b`（Horner），读满 `k` 位后 `acc = Σ bᵢ·2ⁱ = n % 2^k`。
（数值层引理：`HornerLemmas.horner_k_full`，即 `valList ((bits k n).reverse) = n % 2^k`。）

## 状态编码

状态空间 `Fin (k * 2^k + 2)`：读相位用 `(cnt, acc) ↦ cnt * 2^k + acc`（`cnt < k`、
`acc < 2^k`，恰 `k * 2^k` 个状态），另留 `accept = k * 2^k`、`reject = k * 2^k + 1`。
`cnt` 满 `k` 的那一步直接进 `accept`（TM 的 accept 是固定状态，不能同时编码数值）。

## 机器

* 起点：某格**最右的 `sep`**（跳段落点），state = `(0, 0)`；
* 读 `sep`（且 state 值 = 0）：左移一步，state 不变；
* 读位 `b x`（`x ≤ 1`）：
  - `cnt + 1 < k` 且 `acc * 2 + x < 2^k` ⇒ state 变 `(cnt+1, acc*2+x)`，左移；
    （`acc * 2 + x ≥ 2^k` 只可能在非良形输入上出现，直接 reject）
  - `cnt + 1 = k` ⇒ accept，左移；
  - `x ≥ 2`（坏位）⇒ reject；
* 读 `sep`（state 值 ≠ 0）⇒ reject（格内位数不足）；
* `hd` / `start` / `endCfg` / `endSt` / 空白 ⇒ reject（撞段界提前）；
* `accept` / `reject` 自环。

判据：零 `sorry` / `admit` / 新 axiom / `native_decide`；公理 ⊆
`{propext, Classical.choice, Quot.sound}`。
-/

set_option autoImplicit false

namespace PvsNP
namespace ReadFieldRead

open PvsNP.TapeV3 PvsNP.ReadBlockTM PvsNP.HornerLemmas

/-! ## 1. 字母表记号 -/

/-- 带字母表：`none` = 带外空白。 -/
abbrev Γ : Type := Option V3Sym

/-- 位符号 `x ↦ some (b x)`。 -/
abbrev bsym (x : ℕ) : Γ := some (V3Sym.b x)

/-- 坏符号：读相位撞上它们就 reject（格内位数不足 / 撞段界）。 -/
def Bad (g : Γ) : Prop :=
  g = some V3Sym.hd ∨ g = some V3Sym.start ∨ g = some V3Sym.endCfg ∨
    g = some V3Sym.endSt ∨ g = none

/-! ## 2. 状态空间与编码 -/

/-- 状态空间：`k * 2^k` 个 `(cnt, acc)` 态 + `accept` + `reject`。 -/
abbrev Q (k : ℕ) : Type := Fin (k * 2 ^ k + 2)

def startS (k : ℕ) : Q k := ⟨0, by positivity⟩

def acceptS (k : ℕ) : Q k := ⟨k * 2 ^ k, by omega⟩

def rejectS (k : ℕ) : Q k := ⟨k * 2 ^ k + 1, by omega⟩

/-- 状态编码 `(cnt, acc) ↦ cnt * 2^k + acc`（超界兜底到 reject，防御性）。 -/
def mkQ (k n : ℕ) : Q k :=
  if h : n < k * 2 ^ k + 2 then ⟨n, h⟩ else rejectS k

theorem mkQ_eq {k n : ℕ} (h : n < k * 2 ^ k + 2) : mkQ k n = ⟨n, h⟩ := by
  simp [mkQ, h]

theorem mkQ_val {k n : ℕ} (h : n < k * 2 ^ k + 2) : (mkQ k n).val = n := by
  rw [mkQ_eq h]

/-- `(0, 0)` 态的两种写法相同（`0 * 2^k + 0` 不是定义相等，需显式）。 -/
theorem mkQ_enc_zero (k : ℕ) : mkQ k (0 * 2 ^ k + 0) = mkQ k 0 := by simp

theorem startS_eq_mkQ (k : ℕ) : startS k = mkQ k 0 := by
  have hb : (0:ℕ) < k * 2 ^ k + 2 := by omega
  rw [mkQ_eq hb]; exact Fin.ext rfl

/-- 编码态不可能是 accept / reject。 -/
theorem mkQ_lt (k cnt acc : ℕ) (hk : 1 ≤ k) (hcnt : cnt < k) (hacc : acc < 2 ^ k) :
    cnt * 2 ^ k + acc < k * 2 ^ k := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hmul : cnt * 2 ^ k ≤ (k - 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
  have hstep : (k - 1) * 2 ^ k + 2 ^ k = k * 2 ^ k := by
    calc (k - 1) * 2 ^ k + 2 ^ k = ((k - 1) + 1) * 2 ^ k := by ring
      _ = k * 2 ^ k := by rw [hk1]
  omega

/-- 解码：`(cnt * 2^k + acc) / 2^k = cnt`（`acc < 2^k`）。 -/
theorem div_enc (k cnt acc : ℕ) (hacc : acc < 2 ^ k) :
    (cnt * 2 ^ k + acc) / 2 ^ k = cnt := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hacc,
    Nat.zero_add]

/-- 解码：`(cnt * 2^k + acc) % 2^k = acc`（`acc < 2^k`）。 -/
theorem mod_enc (k cnt acc : ℕ) (hacc : acc < 2 ^ k) :
    (cnt * 2 ^ k + acc) % 2 ^ k = acc := by
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc]

/-- **`cnt_step`**：单步对 `(cnt, acc)` 的作用 —— 新的解码对就是 `(cnt+1, acc*2+x)`。 -/
theorem cnt_step (k cnt acc x : ℕ) (hz : acc * 2 + x < 2 ^ k) :
    ((cnt + 1) * 2 ^ k + (acc * 2 + x)) / 2 ^ k = cnt + 1 ∧
      ((cnt + 1) * 2 ^ k + (acc * 2 + x)) % 2 ^ k = acc * 2 + x :=
  ⟨div_enc k (cnt + 1) (acc * 2 + x) hz, mod_enc k (cnt + 1) (acc * 2 + x) hz⟩

/-- **`cnt_run`**：走满 `k` 步（不含起始 `sep` 步）后累加值 = 字段值。
引的是 `HornerLemmas.horner_k_full`：`valList ((bits k n).reverse.take k) = n % 2^k`。 -/
theorem cnt_run (k n : ℕ) :
    valList ((bits k n).reverse.take k) = n % 2 ^ k :=
  horner_k_full k n

/-! ## 3. 转移函数 -/

/-- 纯数值转移（第一分量给状态编码值，不含 `Fin` 包装）。 -/
def rdδ (k : ℕ) (qv : ℕ) (a : Γ) : ℕ × Γ × Dir :=
  if qv = k * 2 ^ k + 1 ∨ qv = k * 2 ^ k then (qv, a, Dir.stay)
  else if qv < k * 2 ^ k then
    (let cnt := qv / 2 ^ k
     let acc := qv % 2 ^ k
     match a with
     | some (V3Sym.b x) =>
         if x ≤ 1 then
           if cnt + 1 < k then
             if acc * 2 + x < 2 ^ k then
               ((cnt + 1) * 2 ^ k + (acc * 2 + x), a, Dir.left)
             else (k * 2 ^ k + 1, a, Dir.stay)
           else (k * 2 ^ k, a, Dir.left)
         else (k * 2 ^ k + 1, a, Dir.stay)
     | some V3Sym.sep => if qv = 0 then (0, a, Dir.left) else (k * 2 ^ k + 1, a, Dir.stay)
     | _ => (k * 2 ^ k + 1, a, Dir.stay))
  else (k * 2 ^ k + 1, a, Dir.stay)

/-- **读相位机**：从格尾 `sep` 向左 Horner 读 `k` 位。 -/
def readBlkCntTM (k : ℕ) : TM (Q k) Γ where
  start := startS k
  accept := acceptS k
  reject := rejectS k
  blank := none
  inp := fun b => bsym (if b then 1 else 0)
  δ := fun q a =>
    let r := rdδ k q.val a
    (mkQ k r.1, r.2.1, r.2.2)

/-! ## 4. 转移方程 -/

/-- 累计相位的一步（`cnt + 1 < k`）。 -/
theorem rdδ_go (k cnt acc x : ℕ) (hk : 1 ≤ k) (hcnt : cnt + 1 < k)
    (hacc : acc < 2 ^ k) (hx : x ≤ 1) (hz : acc * 2 + x < 2 ^ k) :
    rdδ k (cnt * 2 ^ k + acc) (bsym x)
      = ((cnt + 1) * 2 ^ k + (acc * 2 + x), bsym x, Dir.left) := by
  have hlt : cnt * 2 ^ k + acc < k * 2 ^ k := mkQ_lt k cnt acc hk (by omega) hacc
  have h1 : ¬ (cnt * 2 ^ k + acc = k * 2 ^ k + 1) := by omega
  have h2 : ¬ (cnt * 2 ^ k + acc = k * 2 ^ k) := by omega
  have hdiv := div_enc k cnt acc hacc
  have hmod := mod_enc k cnt acc hacc
  simp only [rdδ, bsym, h1, h2, hdiv, hmod, hlt, hx, hcnt, hz]
  simp

/-- 最后一位（`cnt + 1 = k`）⇒ accept。 -/
theorem rdδ_acc (k cnt acc x : ℕ) (hk : 1 ≤ k) (hcnt : cnt + 1 = k)
    (hacc : acc < 2 ^ k) (hx : x ≤ 1) :
    rdδ k (cnt * 2 ^ k + acc) (bsym x) = (k * 2 ^ k, bsym x, Dir.left) := by
  have hcnt' : cnt < k := by omega
  have hlt : cnt * 2 ^ k + acc < k * 2 ^ k := mkQ_lt k cnt acc hk hcnt' hacc
  have h1 : ¬ (cnt * 2 ^ k + acc = k * 2 ^ k + 1) := by omega
  have h2 : ¬ (cnt * 2 ^ k + acc = k * 2 ^ k) := by omega
  have hdiv := div_enc k cnt acc hacc
  have hmod := mod_enc k cnt acc hacc
  have hnc : ¬ (cnt + 1 < k) := by omega
  simp only [rdδ, bsym, h1, h2, hdiv, hmod, hlt, hx, hnc]
  simp

/-- 起始步：state 值 0 读 `sep` ⇒ 左移。 -/
theorem rdδ_sep0 (k : ℕ) (hk : 1 ≤ k) (a : Γ) (ha : a = some V3Sym.sep) :
    rdδ k 0 a = (0, a, Dir.left) := by
  have hk0 : 0 < k * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  have h0 : ¬ (0 = k * 2 ^ k + 1 ∨ 0 = k * 2 ^ k) := by
    intro h; rcases h with h | h <;> omega
  subst ha
  simp only [rdδ]
  rw [ite_eq_right h0, ite_eq_left hk0]
  simp

/-- 坏符号 ⇒ reject（stay）。 -/
theorem rdδ_bad (k qv : ℕ) (a : Γ) (hlt : qv < k * 2 ^ k) (hbad : Bad a) :
    rdδ k qv a = (k * 2 ^ k + 1, a, Dir.stay) := by
  have h1 : ¬ (qv = k * 2 ^ k + 1) := by omega
  have h2 : ¬ (qv = k * 2 ^ k) := by omega
  rcases hbad with h | h | h | h | h <;> subst h <;>
    simp only [rdδ, h1, h2, hlt] <;>
    simp

/-- 状态值 < `k * 2^k` 的配置没停机。 -/
theorem not_halted_lt {k : ℕ} (q : Q k) (h : q.val < k * 2 ^ k) (l : List Γ) (g : Γ)
    (r : List Γ) : ¬ (readBlkCntTM k).halted ⟨q, l, g, r⟩ := by
  rintro (hacc | hrej)
  · have hv : q.val = k * 2 ^ k := by
      simpa [readBlkCntTM, acceptS] using congrArg Fin.val hacc
    omega
  · have hv : q.val = k * 2 ^ k + 1 := by
      simpa [readBlkCntTM, rejectS] using congrArg Fin.val hrej
    omega

@[simp] theorem run_zero (k : ℕ) (c : Cfg (Q k) Γ) : (readBlkCntTM k).run 0 c = c := rfl

theorem run_succ (k t : ℕ) (c : Cfg (Q k) Γ) :
    (readBlkCntTM k).run (t + 1) c = (readBlkCntTM k).run t ((readBlkCntTM k).step c) := rfl

/-- 累计步：读一位，state 走 `(cnt,acc) → (cnt+1, acc*2+x)`，读头左移。 -/
theorem step_go (k cnt acc x : ℕ) (hk : 1 ≤ k) (hcnt : cnt + 1 < k)
    (hacc : acc < 2 ^ k) (hx : x ≤ 1) (hz : acc * 2 + x < 2 ^ k)
    (l r : List Γ) :
    (readBlkCntTM k).step ⟨mkQ k (cnt * 2 ^ k + acc), l, bsym x, r⟩
      = ⟨mkQ k ((cnt + 1) * 2 ^ k + (acc * 2 + x)), l.tail, l.headD none, bsym x :: r⟩ := by
  have hlt : cnt * 2 ^ k + acc < k * 2 ^ k := mkQ_lt k cnt acc hk (by omega) hacc
  have hbound : cnt * 2 ^ k + acc < k * 2 ^ k + 2 := by omega
  have hltq : (mkQ k (cnt * 2 ^ k + acc)).val < k * 2 ^ k := by
    rw [mkQ_val hbound]; exact hlt
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l (bsym x) r)]
  show (readBlkCntTM k).move (mkQ k (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val (bsym x)).1) l
      (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val (bsym x)).2.1 r
      (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val (bsym x)).2.2 = _
  rw [mkQ_val hbound, rdδ_go k cnt acc x hk hcnt hacc hx hz]
  show (readBlkCntTM k).move (mkQ k ((cnt + 1) * 2 ^ k + (acc * 2 + x))) l (bsym x) r
      Dir.left = _
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- 收尾步：读最后一位 ⇒ accept，读头左移。 -/
theorem step_acc (k cnt acc x : ℕ) (hk : 1 ≤ k) (hcnt : cnt + 1 = k)
    (hacc : acc < 2 ^ k) (hx : x ≤ 1) (l r : List Γ) :
    (readBlkCntTM k).step ⟨mkQ k (cnt * 2 ^ k + acc), l, bsym x, r⟩
      = ⟨acceptS k, l.tail, l.headD none, bsym x :: r⟩ := by
  have hcnt' : cnt < k := by omega
  have hlt : cnt * 2 ^ k + acc < k * 2 ^ k := mkQ_lt k cnt acc hk hcnt' hacc
  have hbound : cnt * 2 ^ k + acc < k * 2 ^ k + 2 := by omega
  have hltq : (mkQ k (cnt * 2 ^ k + acc)).val < k * 2 ^ k := by
    rw [mkQ_val hbound]; exact hlt
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l (bsym x) r)]
  show (readBlkCntTM k).move (mkQ k (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val (bsym x)).1) l
      (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val (bsym x)).2.1 r
      (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val (bsym x)).2.2 = _
  rw [mkQ_val hbound, rdδ_acc k cnt acc x hk hcnt hacc hx]
  show (readBlkCntTM k).move (mkQ k (k * 2 ^ k)) l (bsym x) r Dir.left = _
  have hmk : mkQ k (k * 2 ^ k) = acceptS k := by
    have h : k * 2 ^ k < k * 2 ^ k + 2 := by omega
    rw [mkQ_eq h]; exact Fin.ext rfl
  rw [hmk]
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- 起始步：从 `sep` 左移一格（state 值 0 保持）。 -/
theorem step_sep (k : ℕ) (hk : 1 ≤ k) (l r : List Γ) :
    (readBlkCntTM k).step ⟨startS k, l, some V3Sym.sep, r⟩
      = ⟨startS k, l.tail, l.headD none, some V3Sym.sep :: r⟩ := by
  have hb : (0 : ℕ) < k * 2 ^ k + 2 := by omega
  have hstart : startS k = mkQ k 0 := by
    rw [mkQ_eq hb]; exact Fin.ext rfl
  rw [hstart]
  have hltq : (mkQ k 0).val < k * 2 ^ k := by
    rw [mkQ_val hb]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos k)
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l (some V3Sym.sep) r)]
  show (readBlkCntTM k).move (mkQ k (rdδ k (mkQ k 0).val (some V3Sym.sep)).1) l
      (rdδ k (mkQ k 0).val (some V3Sym.sep)).2.1 r
      (rdδ k (mkQ k 0).val (some V3Sym.sep)).2.2 = _
  rw [mkQ_val hb, rdδ_sep0 k hk _ rfl]
  show (readBlkCntTM k).move (mkQ k 0) l (some V3Sym.sep) r Dir.left = _
  cases l with
  | nil => rfl
  | cons b l' => rfl

/-- 带面（自左向右）：读头左边反序、读头、读头右边。 -/
def tapeOf {Q : Type} (c : Cfg Q Γ) : List Γ := c.left.reverse ++ c.head :: c.right

/-- 坏符号 ⇒ reject（stay）。 -/
theorem step_bad (k cnt acc : ℕ) (hk : 1 ≤ k) (hcnt : cnt < k) (hacc : acc < 2 ^ k)
    (l : List Γ) (bad : Γ) (r : List Γ) (hbad : Bad bad) :
    (readBlkCntTM k).step ⟨mkQ k (cnt * 2 ^ k + acc), l, bad, r⟩
      = ⟨rejectS k, l, bad, r⟩ := by
  have hlt : cnt * 2 ^ k + acc < k * 2 ^ k := mkQ_lt k cnt acc hk hcnt hacc
  have hbound : cnt * 2 ^ k + acc < k * 2 ^ k + 2 := by omega
  have hltq : (mkQ k (cnt * 2 ^ k + acc)).val < k * 2 ^ k := by
    rw [mkQ_val hbound]; exact hlt
  rw [SeqTM.step_def, ite_eq_right (not_halted_lt _ hltq l bad r)]
  show (readBlkCntTM k).move (mkQ k (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val bad).1) l
      (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val bad).2.1 r
      (rdδ k (mkQ k (cnt * 2 ^ k + acc)).val bad).2.2 = _
  rw [mkQ_val hbound, rdδ_bad k _ bad hlt hbad]
  show (readBlkCntTM k).move (mkQ k (k * 2 ^ k + 1)) l bad r Dir.stay = _
  have hmk : mkQ k (k * 2 ^ k + 1) = rejectS k := by
    have h : k * 2 ^ k + 1 < k * 2 ^ k + 2 := by omega
    rw [mkQ_eq h]; exact Fin.ext rfl
  rw [hmk]
  rfl

/-! ## 5. 读相位主定理 -/

/-- 从「读头在某位、state = `(j, acc)`」出发，读完整条 `x :: t` 恰 `(x::t).length` 步进 accept。
`pre` 是已读位的倒序前缀（右侧），`(x::t).tail.map bsym ++ L` 是左侧剩余位及上下文。 -/
theorem run_cons (k : ℕ) (hk : 1 ≤ k) :
    ∀ (j acc x : ℕ) (t : List ℕ) (pre L R : List Γ),
      j + (x :: t).length = k → acc < 2 ^ j → x ≤ 1 → (∀ y ∈ t, y ≤ 1) →
      (readBlkCntTM k).run (x :: t).length
        ⟨mkQ k (j * 2 ^ k + acc), ((x :: t).tail.map bsym) ++ L, bsym x,
          pre ++ (some V3Sym.sep :: R)⟩
      = ⟨acceptS k, L.tail, L.headD none,
          ((x :: t).reverse.map bsym) ++ pre ++ (some V3Sym.sep :: R)⟩ := by
  intro j acc x t
  induction t generalizing j acc x with
  | nil =>
    intro pre L R hjk hacc hx _
    have hcnt : j + 1 = k := by simpa using hjk
    have haccK : acc < 2 ^ k := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
    show (readBlkCntTM k).run 1
        ⟨mkQ k (j * 2 ^ k + acc), ([] ++ L), bsym x,
          pre ++ (some V3Sym.sep :: R)⟩ = _
    rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ, run_zero]
    rw [step_acc k j acc x hk hcnt haccK hx]
    simp
  | cons y t' ih =>
    intro pre L R hjk hacc hx hgood
    have hy : y ≤ 1 := hgood y (by simp)
    have hgood' : ∀ z ∈ t', z ≤ 1 := fun z hz => hgood z (by simp [hz])
    have hlen : j + 1 + (y :: t').length = k := by
      simp only [List.length_cons] at hjk ⊢; omega
    have hstep : j + 1 < k := by
      have hpos : 0 < (y :: t').length := by simp
      omega
    have haccK : acc < 2 ^ k := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hacc' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k :=
      lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show (x :: y :: t').length = (y :: t').length + 1 from rfl, run_succ,
      step_go k j acc x hk hstep haccK hx hz]
    have htail : (List.map bsym (x :: y :: t').tail ++ L).tail = (t'.map bsym) ++ L := by
      rw [List.tail_append_of_ne_nil (by simp), ← List.map_tail]
      rfl
    have hhead : (List.map bsym (x :: y :: t').tail ++ L).headD none = bsym y := by simp
    rw [htail, hhead]
    simpa only [List.tail_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.cons_append, List.append_assoc, List.nil_append] using
      ih (j + 1) (acc * 2 + x) y (bsym x :: pre) L R hlen hacc' hy hgood'

/-- 非空表的 `headD`/`tail` 重组。 -/
theorem cons_headD_tail {α : Type} (d : α) {l : List α} (h : l ≠ []) :
    l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as => rfl

/-- **`readBlkCnt_run`**：从格尾 `sep` 起恰 `k + 1` 步进 accept，读头落在格前一格 `l0`。 -/
theorem readBlkCnt_run (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    (readBlkCntTM k).run (k + 1)
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = ⟨acceptS k, L', l0, (blk k n).map some ++ (some V3Sym.sep :: R)⟩ := by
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
  have hdecomp : (bits k n).reverse = (bits k n).reverse.headD 0 :: (bits k n).reverse.tail :=
    (cons_headD_tail 0 hne).symm
  have hlen' : 0 + ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k := by
    rw [← hdecomp]; simpa using hlen
  rw [show k + 1 = 1 + k from by omega, (readBlkCntTM k).run_add]
  rw [show (readBlkCntTM k).run 1
      ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
      = (readBlkCntTM k).step
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩ from
    (by rw [show (1:ℕ) = 0 + 1 from rfl, run_succ, run_zero])]
  have hstart : startS k = mkQ k 0 := by
    have hb : (0:ℕ) < k * 2 ^ k + 2 := by omega
    rw [mkQ_eq hb]; exact Fin.ext rfl
  have hmain := run_cons k hk 0 0 ((bits k n).reverse.headD 0) ((bits k n).reverse.tail)
    [] (l0 :: L') R hlen' (by norm_num : (0:ℕ) < 2 ^ 0)
    (hbits _ (by rw [hdecomp]; exact List.mem_cons_self ..))
    (fun z hz => hbits z (by rw [hdecomp]; exact List.mem_cons_of_mem _ hz))
  rw [show ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).length = k from by omega] at hmain
  rw [step_sep k hk, hvs, hdecomp, hstart]
  rw [mkQ_enc_zero k] at hmain
  have hrevX : ((bits k n).reverse.headD 0 :: (bits k n).reverse.tail).reverse = bits k n := by
    rw [← hdecomp, List.reverse_reverse]
  rw [hrevX] at hmain
  rw [show List.map bsym (bits k n) = List.map some (blk k n) from by
    simp [blk, List.map_map, Function.comp_def]] at hmain
  simp only [List.nil_append, List.append_nil] at hmain
  exact hmain

/-- 接受状态正确。 -/
theorem readBlkCnt_accept (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    ((readBlkCntTM k).run (k + 1)
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩).state
      = (readBlkCntTM k).accept := by
  rw [readBlkCnt_run k n hk l0 L' R]
  rfl

/-- **带子逐格不变**。 -/
theorem readBlkCnt_tape_eq (k n : ℕ) (hk : 1 ≤ k) (l0 : Γ) (L' R : List Γ) :
    tapeOf ((readBlkCntTM k).run (k + 1)
        ⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩)
      = tapeOf (⟨startS k, (blk k n).reverse.map some ++ (l0 :: L'), some V3Sym.sep, R⟩
        : Cfg (Q k) Γ) := by
  rw [readBlkCnt_run k n hk l0 L' R]
  simp only [tapeOf, List.reverse_append, List.reverse_cons, List.reverse_reverse,
    List.map_reverse, List.append_assoc, List.cons_append]
  congr 1

/-! ## 6. 拒绝路线：位数不足就 reject -/

/-- 读若干好位后撞坏符号 ⇒ 恰 `(x::t).length + 1` 步 reject。 -/
theorem run_to_bad (k : ℕ) (hk : 1 ≤ k) :
    ∀ (j acc x : ℕ) (t : List ℕ) (pre : List Γ) (bad : Γ) (T R : List Γ),
      j + (x :: t).length < k → acc < 2 ^ j → x ≤ 1 → (∀ y ∈ t, y ≤ 1) → Bad bad →
      (readBlkCntTM k).run ((x :: t).length + 1)
        ⟨mkQ k (j * 2 ^ k + acc), ((x :: t).tail.map bsym) ++ (bad :: T), bsym x,
          pre ++ (some V3Sym.sep :: R)⟩
      = ⟨rejectS k, T, bad, ((x :: t).reverse.map bsym) ++ pre ++ (some V3Sym.sep :: R)⟩ := by
  intro j acc x t
  induction t generalizing j acc x with
  | nil =>
    intro pre bad T R hjk hacc hx _ hbad
    rw [show (x :: []).length + 1 = 1 + 1 from rfl, run_succ]
    rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ, run_zero]
    have hstep : j + 1 < k := by simpa using hjk
    have hacc' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k :=
      lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (by omega))
    have haccK : acc < 2 ^ k := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [step_go k j acc x hk hstep haccK hx hz]
    simp only [List.tail_cons, List.headD_cons, List.map_nil, List.nil_append]
    rw [step_bad k (j + 1) (acc * 2 + x) hk hstep
      (lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (by omega)))
      T bad (bsym x :: (pre ++ (some V3Sym.sep :: R))) hbad]
    simp
  | cons y t' ih =>
    intro pre bad T R hjk hacc hx hgood hbad
    have hy : y ≤ 1 := hgood y (by simp)
    have hgood' : ∀ z ∈ t', z ≤ 1 := fun z hz => hgood z (by simp [hz])
    have hlen : j + 1 + (y :: t').length < k := by
      simp only [List.length_cons] at hjk ⊢; omega
    have hstep : j + 1 < k := by omega
    have hacc' : acc * 2 + x < 2 ^ (j + 1) := by
      have hp : (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
      rw [hp]; omega
    have hz : acc * 2 + x < 2 ^ k :=
      lt_of_lt_of_le hacc' (Nat.pow_le_pow_right (by norm_num) (by omega))
    have haccK : acc < 2 ^ k := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [show (x :: y :: t').length + 1 = ((y :: t').length + 1) + 1 from rfl, run_succ]
    rw [step_go k j acc x hk hstep haccK hx hz]
    have htail : (List.map bsym (x :: y :: t').tail ++ (bad :: T)).tail
        = (t'.map bsym) ++ (bad :: T) := by
      rw [List.tail_append_of_ne_nil (by simp), ← List.map_tail]
      rfl
    have hhead : (List.map bsym (x :: y :: t').tail ++ (bad :: T)).headD none = bsym y := by simp
    rw [htail, hhead]
    simpa only [List.tail_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.singleton_append, List.cons_append, List.append_assoc, List.nil_append] using
      ih (j + 1) (acc * 2 + x) y (bsym x :: pre) bad T R hlen hacc' hy hgood' hbad

/-- **`readBlkCnt_reject`**：格内位数 `gs.length < k` 就撞坏符号 ⇒ 恰 `gs.length + 2` 步 reject。 -/
theorem readBlkCnt_reject (k : ℕ) (hk : 1 ≤ k) (gs : List ℕ) (bad : Γ) (T R : List Γ)
    (hlen : gs.length < k) (hbits : ∀ b ∈ gs, b ≤ 1) (hbad : Bad bad) :
    (readBlkCntTM k).run (gs.length + 2)
        ⟨startS k, gs.map bsym ++ (bad :: T), some V3Sym.sep, R⟩
      = ⟨rejectS k, T, bad, gs.reverse.map bsym ++ (some V3Sym.sep :: R)⟩ := by
  rw [show gs.length + 2 = 1 + (gs.length + 1) from by omega,
    (readBlkCntTM k).run_add]
  rw [show (readBlkCntTM k).run 1
      ⟨startS k, gs.map bsym ++ (bad :: T), some V3Sym.sep, R⟩
      = (readBlkCntTM k).step
        ⟨startS k, gs.map bsym ++ (bad :: T), some V3Sym.sep, R⟩ from
    (by rw [show (1:ℕ) = 0 + 1 from rfl, run_succ, run_zero])]
  rw [step_sep k hk]
  cases gs with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil]
    rw [show (0 : ℕ) + 1 = 0 + 1 from rfl, run_succ, run_zero]
    have hstart : startS k = mkQ k 0 := by
      have hb : (0:ℕ) < k * 2 ^ k + 2 := by omega
      rw [mkQ_eq hb]; exact Fin.ext rfl
    rw [hstart]
    simp only [List.tail_cons, List.headD_cons, List.map_nil, List.reverse_nil, List.nil_append]
    have h := step_bad k 0 0 hk (by omega) (by positivity) T bad (some V3Sym.sep :: R) hbad
    rw [mkQ_enc_zero k] at h
    simpa only [List.map_nil, List.reverse_nil, List.nil_append] using h
  | cons x t =>
    simp only [List.map_cons, List.cons_append, List.tail_cons, List.headD_cons]
    rw [startS_eq_mkQ k]
    have h := run_to_bad k hk 0 0 x t [] bad T R (by simpa using hlen) (by positivity)
      (hbits x (by simp)) (fun z hz => hbits z (by simp [hz])) hbad
    rw [mkQ_enc_zero k] at h
    simpa only [List.tail_cons, List.nil_append, List.append_nil] using h


/-! ## 7. decide 小测：`k = 2`、`n = 1`（位串 `[1,0]`，非回文） -/

example : bits 2 1 = [1, 0] := by decide

/-- 读到第 1 位（高位 0）后 state = `(1, 0)` 编码 `1*4+0 = 4`。 -/
example : ((readBlkCntTM 2).run 2
    ⟨startS 2, [bsym 0, bsym 1], some V3Sym.sep, []⟩).state.val = 4 := by decide

/-- `k + 1 = 3` 步后 accept（第 2 位是 1，`acc = 0*2+1 = 1 = n % 4`）。 -/
example : ((readBlkCntTM 2).run 3
    ⟨startS 2, [bsym 0, bsym 1], some V3Sym.sep, []⟩).state
      = (readBlkCntTM 2).accept := by decide

/-- 字段值 = `n % 2^k`（`k = 2, n = 1`）。 -/
example : valList ((bits 2 1).reverse.take 2) = 1 := by decide

/-! ## 8. 公理检查 -/

#print axioms cnt_step
#print axioms cnt_run
#print axioms readBlkCnt_run
#print axioms readBlkCnt_accept
#print axioms readBlkCnt_tape_eq
#print axioms readBlkCnt_reject

end ReadFieldRead
end PvsNP
