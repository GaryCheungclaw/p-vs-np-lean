import PvsNP.Scan

/-!
# T3 · 单步机的前两个阶段

本文件在 `CfgCodec` 的定宽编码上跑两台机器，并证明它们的 `run` 引理（零 sorry）。

带子上的配置段：

```
encCfgW W q vs = encCellW W q ++ (s :: encCellsW W vs)
encCellW W v   = o^(v+1) z w^(W-(v+2))          （普通格子，定宽 W）
encHeadW W v   = o^(v+1) x w^(W-(v+2))          （头格，唯一含 `x` 的格子）
```

## 阶段 1：`phaseFindHead`（定位头格）

从配置段开头右扫，见到 `x` 就停（不改写任何符号）。头格是第 `j` 格时，
跑 `j*W + (W + v + 3)` 步停在头格的 `x` 上（`v` 是头格里的值）。

## 阶段 2：`readState`（读状态）

状态格 `o^(q+1) z w^(W-(q+2))` 在最前面。机器把每个 `o` 涂成 `x`（本文件约定的
「已处理 `o`」记号），跳过填充 `w`，停在分隔符 `s` 上。跑完 `W + 1` 步后：

* 带首出现 `x^(q+1)`（`q+1` 个 `o` 的等价可读记法）；
* 头部停在 `s` 上 —— **固定位置**（距配置段开头恰好 `W` 格，与 `q` 无关）。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace StepPhase

open PvsNP Lookup Lookup.CfgCodec

/-! ## 0. 字母表事实：`x` 与其它符号都不同 -/

theorem x_ne_o : x ≠ o := by decide
theorem x_ne_z : x ≠ z := by decide
theorem x_ne_s : x ≠ s := by decide
theorem x_ne_w : x ≠ w := by decide

theorem not_mem_x_replicate {n : ℕ} {c : ΓL} (hc : x ≠ c) : x ∉ List.replicate n c :=
  fun h => hc (List.eq_of_mem_replicate h)

theorem not_mem_x_append {a b : List ΓL} (ha : x ∉ a) (hb : x ∉ b) : x ∉ a ++ b :=
  fun h => (List.mem_append.mp h).elim ha hb

theorem not_mem_x_cons {c : ΓL} {l : List ΓL} (hc : x ≠ c) (hl : x ∉ l) : x ∉ c :: l := by
  intro h
  rcases List.mem_cons.mp h with h' | h'
  · exact hc h'
  · exact hl h'

/-- 定宽普通格子里没有 `x`。 -/
theorem not_mem_x_encCellW (W v : ℕ) : x ∉ encCellW W v :=
  not_mem_x_append (not_mem_x_replicate x_ne_o)
    (not_mem_x_cons x_ne_z (not_mem_x_replicate x_ne_w))

/-- 全是普通格（`p.2 = false`）的格子串里没有 `x`。 -/
theorem not_mem_x_encCellsW (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (∀ p ∈ vs, p.2 = false) → x ∉ encCellsW W vs
  | [], _ => by simp [encCellsW]
  | (v, h) :: t, h' => by
    cases h with
    | false =>
      have ht : ∀ p ∈ t, p.2 = false := fun p hp => h' p (by simp [hp])
      have hunf : encCellsW W ((v, false) :: t) = encCellW W v ++ encCellsW W t := by
        simp [encCellsW]
      rw [hunf]
      exact not_mem_x_append (not_mem_x_encCellW W v) (not_mem_x_encCellsW W t ht)
    | true =>
      have hbad : (true : Bool) = false := h' (v, true) (by simp)
      exact absurd hbad (by simp)

/-! ## 1. 定宽格子的长度与拼接 -/

theorem encHeadW_length (W v : ℕ) (hv : v + 2 ≤ W) : (encHeadW W v).length = W := by
  have h : W - (v + 2) + (v + 2) = W := Nat.sub_add_cancel hv
  simp [encHeadW, List.length_append, List.length_replicate]
  omega

theorem encCellsW_append (W : ℕ) (A B : List (ℕ × Bool)) :
    encCellsW W (A ++ B) = encCellsW W A ++ encCellsW W B := by
  induction A with
  | nil => simp [encCellsW]
  | cons p t ih =>
    obtain ⟨v, h⟩ := p
    cases h with
    | false => simp [encCellsW, ih, List.append_assoc]
    | true => simp [encCellsW, ih, List.append_assoc]

theorem encCellsW_length (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (∀ p ∈ vs, p.1 + 2 ≤ W) → (encCellsW W vs).length = vs.length * W
  | [], _ => by simp [encCellsW]
  | (v, h) :: t, hW => by
    have hv : v + 2 ≤ W := hW (v, h) (by simp)
    have ht : ∀ p ∈ t, p.1 + 2 ≤ W := fun p hp => hW p (by simp [hp])
    have ih := encCellsW_length W t ht
    cases h with
    | false =>
      have hunf : encCellsW W ((v, false) :: t) = encCellW W v ++ encCellsW W t := by
        simp [encCellsW]
      rw [hunf, List.length_append, encCellW_length W v hv, ih, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega
    | true =>
      have hunf : encCellsW W ((v, true) :: t) = encHeadW W v ++ encCellsW W t := by
        simp [encCellsW]
      rw [hunf, List.length_append, encHeadW_length W v hv, ih, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega

/-! ## 2. 阶段 1：`phaseFindHead` -/

/-- 定位头格：右扫到 `x` 停住（复用 `Scan.scanTM`，不改写任何符号）。 -/
def phaseFindHead : TM (Fin 3) ΓL := Scan.scanTM x

/-- **通用 `run` 引理**（`scanTM_run` 的直接搬运）。 -/
theorem phaseFindHead_run_generic (pre rest L : List ΓL) (g : ΓL)
    (hg : g ≠ x) (hpre : x ∉ pre) :
    phaseFindHead.run (pre.length + 2) ⟨0, L, g, pre ++ x :: rest⟩
      = ⟨1, pre.reverse ++ g :: L, x, rest⟩ :=
  Scan.scanTM_run x pre L g rest hg hpre

/-- 头之前的那一段（不含配置段开头的第一个 `o`，到 `x` 之前为止）。 -/
def findPre (W q v : ℕ) (A : List (ℕ × Bool)) : List ΓL :=
  List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)
    ++ s :: (encCellsW W A ++ List.replicate (v + 1) o)

theorem findPre_length (W q v : ℕ) (A : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hAv : ∀ p ∈ A, p.1 + 2 ≤ W) :
    (findPre W q v A).length = A.length * W + (W + v + 1) := by
  simp [findPre, List.length_append, List.length_replicate, encCellsW_length W A hAv]
  omega

theorem not_mem_x_findPre (W q v : ℕ) (A : List (ℕ × Bool))
    (hA : ∀ p ∈ A, p.2 = false) : x ∉ findPre W q v A :=
  not_mem_x_append
    (not_mem_x_append (not_mem_x_replicate x_ne_o)
      (not_mem_x_cons x_ne_z (not_mem_x_replicate x_ne_w)))
    (not_mem_x_cons x_ne_s (not_mem_x_append (not_mem_x_encCellsW W A hA)
      (not_mem_x_replicate x_ne_o)))

/-- 已经走过的那一段（含状态格整体）。 -/
def findWalked (W q v : ℕ) (A : List (ℕ × Bool)) : List ΓL :=
  encCellW W q ++ s :: (encCellsW W A ++ List.replicate (v + 1) o)

theorem findWalked_eq (W q v : ℕ) (A : List (ℕ × Bool)) :
    findWalked W q v A = o :: findPre W q v A := by
  rw [findWalked, findPre,
    show encCellW W q = o :: (List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)) from by
      simp [encCellW, List.replicate_succ, List.cons_append],
    List.cons_append, List.append_assoc]

theorem findPre_reverse_cons (W q v : ℕ) (A : List (ℕ × Bool)) (L : List ΓL) :
    (findPre W q v A).reverse ++ o :: L = (findWalked W q v A).reverse ++ L := by
  rw [findWalked_eq, List.reverse_cons, List.append_assoc, List.singleton_append]

/-- **阶段 1 主引理**：头格在第 `j = A.length` 格（`A` 是它左边所有格子），
配置段开头符号是 `o`。跑 `j*W + (W + v + 3)` 步后停在头格的 `x` 上。 -/
theorem phaseFindHead_run (W q v : ℕ) (A B : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hv : v + 2 ≤ W)
    (hA : ∀ p ∈ A, p.2 = false) (hAv : ∀ p ∈ A, p.1 + 2 ≤ W)
    (L R : List ΓL) :
    phaseFindHead.run (A.length * W + (W + v + 3))
      ⟨0, L, o, findPre W q v A
          ++ x :: (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R)⟩
      = ⟨1, (findWalked W q v A).reverse ++ L, x,
          List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R⟩ := by
  have hlen := findPre_length W q v A hq hAv
  have hrun := phaseFindHead_run_generic (findPre W q v A)
    (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R) L o (by decide)
    (not_mem_x_findPre W q v A hA)
  rw [show A.length * W + (W + v + 3) = (findPre W q v A).length + 2 by omega, hrun,
    findPre_reverse_cons]

/-- **阶段 1 主引理（配置段形状版）**：输入就是 `encCfgW` 的尾巴，输出左边是原样保存的
配置段前缀（逆序存），头部停在头格的 `x` 上。 -/
theorem phaseFindHead_run_cfg (W q v : ℕ) (A B : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hv : v + 2 ≤ W)
    (hA : ∀ p ∈ A, p.2 = false) (hAv : ∀ p ∈ A, p.1 + 2 ≤ W)
    (L R : List ΓL) :
    phaseFindHead.run (A.length * W + (W + v + 3))
      ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
      = ⟨1, (findWalked W q v A).reverse ++ L, x,
          List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R⟩ := by
  have hhead : encCellsW W ((v, true) :: B) = encHeadW W v ++ encCellsW W B := by
    simp [encCellsW]
  have hcfg : encCfgW W q (A ++ (v, true) :: B)
      = o :: (findPre W q v A
          ++ x :: (List.replicate (W - (v + 2)) w ++ encCellsW W B)) := by
    simp only [encCfgW, findPre, encCellsW_append, hhead, encHeadW, encCellW,
      List.replicate_succ, List.cons_append, List.append_assoc]
  rw [hcfg, List.tail_cons]
  simpa only [List.append_assoc, List.cons_append] using
    phaseFindHead_run W q v A B hq hv hA hAv L R

#print axioms PvsNP.StepPhase.phaseFindHead_run
#print axioms PvsNP.StepPhase.phaseFindHead_run_cfg

/-! ## 3. 阶段 2：`readState`（数状态号 `q`，把 `q+1` 留在带上）

状态格 `o^(q+1) z w^(W-(q+2))` 在最前面。机器：

* 状态 `0`：见到 `o` 就涂成 `x`（「已处理 `o`」记号）、右移；见到 `z` 进状态 `1`；
* 状态 `1`：跳过填充 `w`、右移；见到分隔符 `s` 就停（接受）。

跑完 `W + 1` 步后带首是 `x^(q+1) z w^(W-(q+2)) s ...`，头停在 `s` 上 ——
距配置段开头恰好 `W` 格，与 `q` 无关（固定位置）。`x^(q+1)` 就是 `q+1` 个 `o`
的等价可读记法。 -/

/-- 读状态机（4 个状态：`0` 涂记、`1` 跳过填充、`2` 接受、`3` 拒绝）。 -/
def readState : TM (Fin 4) ΓL where
  start := 0
  accept := 2
  reject := 3
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    if q = 0 then
      if g = o then (0, x, Dir.right)
      else if g = z then (1, z, Dir.right)
      else (3, g, Dir.stay)
    else if q = 1 then
      if g = w then (1, w, Dir.right)
      else if g = s then (2, s, Dir.stay)
      else (3, g, Dir.stay)
    else (q, g, Dir.stay)

/-! 状态号与符号的不等式（供 `simp` 消条件）。 -/

theorem z_ne_o : z ≠ o := by decide
theorem s_ne_w : s ≠ w := by decide
theorem w_ne_s : w ≠ s := by decide
theorem fin4_zero_ne_two : (0 : Fin 4) ≠ 2 := by decide
theorem fin4_zero_ne_three : (0 : Fin 4) ≠ 3 := by decide
theorem fin4_one_ne_zero : (1 : Fin 4) ≠ 0 := by decide
theorem fin4_one_ne_two : (1 : Fin 4) ≠ 2 := by decide
theorem fin4_one_ne_three : (1 : Fin 4) ≠ 3 := by decide

/-- `replicate (n+1) a = replicate n a ++ [a]`（本文件只用于 `ΓL`，顺手专用版）。 -/
theorem replicate_succ_append (n : ℕ) (a : ΓL) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  rw [List.replicate_add]
  simp

/-- 一步：涂记一个 `o`（`o → x`）并右移。 -/
theorem readState_step_mark (L : List ΓL) (g : ΓL) (R : List ΓL) :
    readState.run 1 ⟨0, L, o, g :: R⟩ = ⟨0, x :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, readState, TM.move, fin4_zero_ne_two, fin4_zero_ne_three]

/-- 一步：`z` 上换状态 `1` 并右移。 -/
theorem readState_step_z (L : List ΓL) (g : ΓL) (R : List ΓL) :
    readState.run 1 ⟨0, L, z, g :: R⟩ = ⟨1, z :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, readState, TM.move, z_ne_o, fin4_zero_ne_two,
    fin4_zero_ne_three]

/-- 一步：跳过填充 `w`、右移。 -/
theorem readState_step_w (L : List ΓL) (g : ΓL) (R : List ΓL) :
    readState.run 1 ⟨1, L, w, g :: R⟩ = ⟨1, w :: L, g, R⟩ := by
  simp [TM.run, TM.step, TM.halted, readState, TM.move, fin4_one_ne_zero, fin4_one_ne_two,
    fin4_one_ne_three]

/-- 一步：在 `s` 上停住（接受）。 -/
theorem readState_step_s (L : List ΓL) (R : List ΓL) :
    readState.run 1 ⟨1, L, s, R⟩ = ⟨2, L, s, R⟩ := by
  simp [TM.run, TM.step, TM.halted, readState, TM.move, fin4_one_ne_zero, s_ne_w,
    fin4_one_ne_two, fin4_one_ne_three]

/-- 涂记循环：头在最左那个 `o` 上、右边还有 `n` 个 `o`，走 `n` 步后头停到 `z` 前最后一个 `o`。 -/
theorem readState_mark_loop : ∀ (n : ℕ) (L : List ΓL) (T : List ΓL),
    readState.run n ⟨0, L, o, List.replicate n o ++ z :: T⟩
      = ⟨0, List.replicate n x ++ L, o, z :: T⟩
  | 0, L, T => by simp [TM.run]
  | n + 1, L, T => by
    have hstep : readState.run 1 ⟨0, L, o, List.replicate (n + 1) o ++ z :: T⟩
        = ⟨0, x :: L, o, List.replicate n o ++ z :: T⟩ := by
      rw [show List.replicate (n + 1) o ++ z :: T = o :: (List.replicate n o ++ z :: T) from by
        rw [List.replicate_succ, List.cons_append]]
      exact readState_step_mark L o (List.replicate n o ++ z :: T)
    calc readState.run (n + 1) ⟨0, L, o, List.replicate (n + 1) o ++ z :: T⟩
        = readState.run n
            (readState.run 1 ⟨0, L, o, List.replicate (n + 1) o ++ z :: T⟩) := by
          rw [show n + 1 = 1 + n by omega, TM.run_add]
      _ = readState.run n ⟨0, x :: L, o, List.replicate n o ++ z :: T⟩ := by rw [hstep]
      _ = ⟨0, List.replicate n x ++ x :: L, o, z :: T⟩ := readState_mark_loop n (x :: L) T
      _ = ⟨0, List.replicate (n + 1) x ++ L, o, z :: T⟩ := by
          simp [replicate_succ_append, List.append_assoc, List.singleton_append]

/-- 涂记完最后一个 `o`、跨到 `z` 上（`n+1` 步的全部涂记）。 -/
theorem readState_mark_all (n : ℕ) (L : List ΓL) (T : List ΓL) :
    readState.run (n + 1) ⟨0, L, o, List.replicate n o ++ z :: T⟩
      = ⟨0, List.replicate (n + 1) x ++ L, z, T⟩ := by
  rw [TM.run_add (m := n) (n := 1), readState_mark_loop n L T, readState_step_mark]
  simp [List.replicate_succ, List.cons_append]

/-- 跳过 `k` 个填充 `w`（头在第一个 `w` 上），停在 `s` 上。 -/
theorem readState_skip_w : ∀ (k : ℕ) (L : List ΓL) (T : List ΓL),
    readState.run (k + 1) ⟨1, L, w, List.replicate k w ++ s :: T⟩
      = ⟨1, List.replicate (k + 1) w ++ L, s, T⟩
  | 0, L, T => by simp [TM.run, TM.step, TM.halted, readState, TM.move, fin4_one_ne_zero,
      fin4_one_ne_two, fin4_one_ne_three]
  | k + 1, L, T => by
    have hstep : readState.run 1 ⟨1, L, w, List.replicate (k + 1) w ++ s :: T⟩
        = ⟨1, w :: L, w, List.replicate k w ++ s :: T⟩ := by
      rw [show List.replicate (k + 1) w ++ s :: T = w :: (List.replicate k w ++ s :: T) from by
        rw [List.replicate_succ, List.cons_append]]
      exact readState_step_w L w (List.replicate k w ++ s :: T)
    calc readState.run (k + 1 + 1) ⟨1, L, w, List.replicate (k + 1) w ++ s :: T⟩
        = readState.run (k + 1)
            (readState.run 1 ⟨1, L, w, List.replicate (k + 1) w ++ s :: T⟩) := by
          rw [show k + 1 + 1 = 1 + (k + 1) by omega, TM.run_add]
      _ = readState.run (k + 1) ⟨1, w :: L, w, List.replicate k w ++ s :: T⟩ := by rw [hstep]
      _ = ⟨1, List.replicate (k + 1) w ++ w :: L, s, T⟩ := readState_skip_w k (w :: L) T
      _ = ⟨1, List.replicate (k + 1 + 1) w ++ L, s, T⟩ := by
          rw [replicate_succ_append (k + 1) w, replicate_succ_append k w]
          simp [List.append_assoc, List.singleton_append]

/-- `z` 一步 + 跳过 `k` 个 `w`，停在 `s` 上（共 `k+1` 步）。 -/
theorem readState_zw : ∀ (k : ℕ) (L : List ΓL) (T : List ΓL),
    readState.run (k + 1) ⟨0, L, z, List.replicate k w ++ s :: T⟩
      = ⟨1, List.replicate k w ++ z :: L, s, T⟩
  | 0, L, T => by simp [TM.run, TM.step, TM.halted, readState, TM.move, z_ne_o,
      fin4_zero_ne_two, fin4_zero_ne_three]
  | k + 1, L, T => by
    have hstep : readState.run 1 ⟨0, L, z, List.replicate (k + 1) w ++ s :: T⟩
        = ⟨1, z :: L, w, List.replicate k w ++ s :: T⟩ := by
      rw [show List.replicate (k + 1) w ++ s :: T = w :: (List.replicate k w ++ s :: T) from by
        rw [List.replicate_succ, List.cons_append]]
      exact readState_step_z L w (List.replicate k w ++ s :: T)
    calc readState.run (k + 1 + 1) ⟨0, L, z, List.replicate (k + 1) w ++ s :: T⟩
        = readState.run (k + 1)
            (readState.run 1 ⟨0, L, z, List.replicate (k + 1) w ++ s :: T⟩) := by
          rw [show k + 1 + 1 = 1 + (k + 1) by omega, TM.run_add]
      _ = readState.run (k + 1) ⟨1, z :: L, w, List.replicate k w ++ s :: T⟩ := by rw [hstep]
      _ = ⟨1, List.replicate (k + 1) w ++ z :: L, s, T⟩ := readState_skip_w k (z :: L) T

/-- **阶段 2 主引理**：状态号为 `q` 时，跑 `W + 1` 步后
带首出现 `x^(q+1)`（`q+1` 个 `o` 的等价读法），头停在分隔符 `s` 上（固定位置、距开头 `W` 格）。 -/
theorem readState_run (W q : ℕ) (hq : q + 2 ≤ W) (L : List ΓL) (rest : List ΓL) :
    readState.run (W + 1)
      ⟨0, L, o, List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w)
          ++ s :: rest⟩
      = ⟨2, List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ L),
          s, rest⟩ := by
  simp only [List.append_assoc, List.cons_append]
  rw [show W + 1 = (q + 1) + ((W - (q + 2)) + 1) + 1 by omega,
    TM.run_add (m := (q + 1) + ((W - (q + 2)) + 1)) (n := 1),
    TM.run_add (m := q + 1) (n := (W - (q + 2)) + 1),
    readState_mark_all q L (List.replicate (W - (q + 2)) w ++ s :: rest),
    readState_zw (W - (q + 2)) (List.replicate (q + 1) x ++ L) rest,
    readState_step_s]

/-- **阶段 2 主引理（配置段形状版）**：状态格确实来自 `encCfgW`。 -/
theorem readState_run_cfg (W q : ℕ) (hq : q + 2 ≤ W) (vs : List (ℕ × Bool))
    (L R : List ΓL) :
    readState.run (W + 1) ⟨0, L, o, (encCfgW W q vs).tail ++ R⟩
      = ⟨2, List.replicate (W - (q + 2)) w ++ z :: (List.replicate (q + 1) x ++ L),
          s, encCellsW W vs ++ R⟩ := by
  have hcfg : encCfgW W q vs = o :: (List.replicate q o
      ++ (z :: List.replicate (W - (q + 2)) w) ++ s :: encCellsW W vs) := by
    simp only [encCfgW, encCellW, List.replicate_succ, List.cons_append, List.append_assoc]
  rw [hcfg, List.tail_cons]
  simpa only [List.append_assoc, List.cons_append] using
    readState_run W q hq L (encCellsW W vs ++ R)

#print axioms PvsNP.StepPhase.readState_run
#print axioms PvsNP.StepPhase.readState_run_cfg

end StepPhase
end PvsNP
