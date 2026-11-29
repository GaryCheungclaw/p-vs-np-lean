import PvsNP.BridgeHlink

/-!
# E6 · `bridge` 变一台定机 + 查表机 + 迭代不变量

E5（`PvsNP/BridgeFull.lean`）交了**参数族** `bridgeFull (W mb mn kb kn nA)`：逐字成立，
但 `LoopSpec.STEP` 要**一台定机**，且 `A` 每趟长一格需要不变量。

本文件办三件事（**不碰** `BridgeFull.lean` / `SimLoopTM.lean` / `StepBridge.lean`）：

## §1 定机 `bridgeDet`

关键观察：`StepB.oneStep` 和 `StepBridge.bridge` 的两台机的**状态空间都与参数无关**
（`Qone` / `Qbr` 是闭的 `abbrev`），所以

```
bridgeDet := oneStep.seq bridge : TM (Qone ⊕ Qbr) ΓL
```

**本身就是一台定机**——参数只在定理的假设里（带形），不在状态类型里。于是
`bridgeDet_run`（整趟 `run`，入口/出口逐字 = `oneStepIn` 带形）与 `bridgeDet_safe`
（全程不停机）都可以直接给 `oneStep ▸ bridge` 的组合口径。

## §2 查表机 `readHdr` + 解码

`(mn, kn)` **本来就在带子上**：第一格 `encCellW W mn`、最后一个 `(kn,false)` 格。
§2 给：

* `decodeCell`（数开头连续 `o`）：把格值从带子上**读回来**（`decodeCell (encCellW W v) = v`）；
* `readHdr = navR`：**一台真机**，只凭带子走到「状态槽尽头」的 `s`，步数 `W+1`（带子量的函数）；
* `next_hdr_*`：出口带子上解出来的参数 = 下一趟的参数（**参数由带子提供**，不是外部给）。

## §3 迭代不变量

`A' = A ++ [(a,false)]` 每趟长一格：

* `Aof`：第 `i` 趟的 `A`；`invA_len : |Aof i| = |A₀| + i`（`invA_run`：值界逐趟保持）；
* `invA_cells : |encCellsW W (Aof i)| = W * (|A₀| + i)`（显式界）；
* `grow_pres / grow_len`：一趟之内 `hA` / `hAn` 的**传递**（新格 `(a,false)` 靠 `a + 2 = W`）。

判据：零 sorry、零 `admit`、零新公理（只 `propext` / `Classical.choice` / `Quot.sound`）。
-/

namespace PvsNP
namespace BridgeDet

open PvsNP Lookup Lookup.CfgCodec
open PvsNP.StepBridge (Qbr bridge bridgeIn bridgeOut brT navR navR_run)
open PvsNP.StepB (Qone oneStep oneStepIn oneStepOut oneStepSteps oneStep_run oneStep_run_state
  oneStep_run_aux encCellW_ne_s)
open PvsNP.Search5Run (seq_round)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false

/-! ## 1. 定机：`oneStep ▸ bridge` 的状态空间是闭的 -/

/-- 整趟的**固定**状态空间：不依赖 `W, mb, mn, kb, kn, nA` 任何一个。 -/
abbrev Qdet : Type := Qone ⊕ Qbr

/-- **一台定机**：`oneStep ▸ bridge`。 -/
def bridgeDet : TM Qdet ΓL := oneStep.seq bridge

theorem bridgeDet_start : bridgeDet.start = Sum.inl oneStep.start := rfl

theorem bridgeDet_accept : bridgeDet.accept = Sum.inr bridge.accept := rfl

/-- 定机的「参数不进口」：`bridgeDet` 的定义里一个参数都没有。 -/
theorem bridgeDet_noParams : bridgeDet = oneStep.seq bridge := rfl

/-! ## 2. 查表：从带子上把格值读回来 -/

/-- 数开头连续 `o` 的个数（定宽格的格值 = 这个数减一）。 -/
def decodeCell : List ΓL → ℕ
  | [] => 0
  | c :: t => if c = o then decodeCell t + 1 else 0

theorem decodeCell_rep : ∀ (n : ℕ) (c : ΓL) (t : List ΓL), c ≠ o →
    decodeCell (List.replicate n o ++ c :: t) = n
  | 0, c, t, hc => by simp [decodeCell, hc]
  | n + 1, c, t, hc => by
    rw [List.replicate_succ, List.cons_append]
    simp [decodeCell, decodeCell_rep n c t hc]

/-- 定宽普通格读回来的值（`o^(v+1) z …`）。 -/
theorem decodeCell_encCellW (W v : ℕ) (r : List ΓL) :
    decodeCell (encCellW W v ++ r) = v + 1 := by
  have h : encCellW W v ++ r
      = List.replicate (v + 1) o ++ (z :: (List.replicate (W - (v + 2)) w ++ r)) := by
    rw [encCellW, List.append_assoc, List.cons_append]
  rw [h]
  exact decodeCell_rep (v + 1) z _ (by decide)

/-- 定宽头格读回来的值（`o^(v+1) x …`）。 -/
theorem decodeCell_encHeadW (W v : ℕ) (r : List ΓL) :
    decodeCell (encHeadW W v ++ r) = v + 1 := by
  have h : encHeadW W v ++ r
      = List.replicate (v + 1) o ++ (x :: (List.replicate (W - (v + 2)) w ++ r)) := by
    rw [encHeadW, List.append_assoc, List.cons_append]
  rw [h]
  exact decodeCell_rep (v + 1) x _ (by decide)

/-- 格子串的**第一格值**：`decodeCell - 1` 就是 `m`。 -/
theorem decode_first_cell (W m : ℕ) (A : List (ℕ × Bool)) :
    decodeCell (encCellsW W ((m, false) :: A)) = m + 1 := by
  rw [show encCellsW W ((m, false) :: A) = encCellW W m ++ encCellsW W A from by
    simp [encCellsW]]
  exact decodeCell_encCellW W m _

theorem decode_first_cell_head (W m : ℕ) (A : List (ℕ × Bool)) :
    decodeCell (encCellsW W ((m, true) :: A)) = m + 1 := by
  rw [show encCellsW W ((m, true) :: A) = encHeadW W m ++ encCellsW W A from by
    simp [encCellsW]]
  exact decodeCell_encHeadW W m _

/-- 残留段 `s :: o^(k+1) :: z :: …` 里 `o` 的个数 = `k + 1`（`kn` 从这儿读）。 -/
theorem decode_tSeg (k : ℕ) (R : List ΓL) :
    decodeCell (List.replicate (k + 1) o ++ (z :: R)) = k + 1 :=
  decodeCell_rep (k + 1) z R (by decide)

/-! ### 2.1 查表机 `readHdr = navR`（真机，步数由带子定） -/

/-- 定宽格去掉首符号后长度 `W - 1`。 -/
theorem encCellW_tail_len (W q : ℕ) (hq : q + 2 ≤ W) :
    ((encCellW W q).tail).length = W - 1 := by
  have h : (encCellW W q).tail
      = List.replicate q o ++ (z :: List.replicate (W - (q + 2)) w) := by
    simp only [encCellW, List.replicate_succ, List.cons_append, List.tail_cons]
  rw [h, List.length_append, List.length_replicate, List.length_cons, List.length_replicate]
  omega

theorem encCellW_tail_ne_s (W q : ℕ) : ∀ c ∈ (encCellW W q).tail, c ≠ s := by
  intro c hc
  exact encCellW_ne_s W q c (List.mem_of_mem_tail hc)

/-- **查表机**：从状态槽扫到「格子区第一格」上，步数 `W + 1`（带子长度决定）。
落点：`s` 在左文，头压在格子区第一格（`o`）上，格子区只剩尾巴。 -/
theorem readHdr_run (W q : ℕ) (hq : q + 2 ≤ W) (v : ℕ) (h : Bool)
    (t : List (ℕ × Bool)) (L : List ΓL) :
    navR.run (W + 1)
        ⟨(0 : Fin 3), s :: L, o, (encCellW W q).tail ++ s :: encCellsW W ((v, h) :: t)⟩
      = ⟨(1 : Fin 3), s :: ((encCellW W q).tail.reverse ++ o :: s :: L), o,
          (if h then (encHeadW W v).tail else (encCellW W v).tail) ++ encCellsW W t⟩ := by
  have hcons : encCellsW W ((v, h) :: t)
      = o :: ((if h then (encHeadW W v).tail else (encCellW W v).tail) ++ encCellsW W t) := by
    cases h <;> simp [encCellsW, encHeadW, encCellW, List.replicate_succ]
  rw [hcons]
  have hlen : ((encCellW W q).tail).length + 2 = W + 1 := by
    rw [encCellW_tail_len W q hq]; omega
  rw [← hlen]
  exact navR_run _ (encCellW_tail_ne_s W q) (s :: L) o o (by decide) _
/-- 查表机的**代价**是带子量的显式函数：`W + 1`。 -/
theorem readHdr_steps (W q : ℕ) (hq : q + 2 ≤ W) :
    ((encCellW W q).tail).length + 2 = W + 1 := by
  rw [encCellW_tail_len W q hq]; omega

/-! ### 2.2 出口带子上解出来的就是下一趟的参数（「参数由带子提供」） -/

/-- 下一趟带子第一格的值 = 下一趟的 `m`（读出来是 `m + 1`，减一即 `m`）。 -/
theorem next_hdr_m (W m : ℕ) (B : List (ℕ × Bool)) :
    decodeCell (encCellsW W ((m, false) :: B)) = m + 1 :=
  decode_first_cell W m B

/-- 下一趟带子头格 = 下一趟的 `a`（标记位 `true` 的那格）。 -/
theorem next_hdr_a (W a : ℕ) (B : List (ℕ × Bool)) :
    decodeCell (encCellsW W ((a, true) :: B)) = a + 1 :=
  decode_first_cell_head W a B

/-- 下一趟残留段的 `o` 段 = 下一趟的 `k`。 -/
theorem next_hdr_k (k : ℕ) (R : List ΓL) :
    decodeCell (List.replicate (k + 1) o ++ (z :: R)) = k + 1 :=
  decode_tSeg k R

/-! ## 3. 整趟 `run` / 不停机（定机口径，逐字） -/

/-- **`bridgeDet_run`**：一台定机跑一整趟，`oneStepSteps + 1 + brT` 步，
入口/出口逐字 = `oneStepIn` 带形（参数全在带子上）。 -/
theorem bridgeDet_run (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (y : ΓL) (Ys₃ : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃) (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    bridgeDet.run (oneStepSteps W q m k a v A + 1 + brT W m k a A Ys₃)
        ⟨bridgeDet.start, (oneStepIn W q m k a v A L R6).left, (oneStepIn W q m k a v A L R6).head,
          (oneStepIn W q m k a v A L R6).right⟩
      = ⟨bridgeDet.accept, (oneStepIn W m m k a k A L R6).left,
          (oneStepIn W m m k a k A L R6).head, (oneStepIn W m m k a k A L R6).right⟩ :=
  BridgeHlink.bridge_hlink W q m k a v A L R6 y Ys₃ hq haW hv hk hm hA hy hYs hyne

/-- **`bridgeDet_safe`**：那 `oneStepSteps + 1 + brT` 步里一个出口都不撞。 -/
theorem bridgeDet_safe (W q m k a v : ℕ) (A : List (ℕ × Bool)) (L R6 : List ΓL)
    (y : ΓL) (Ys₃ : List ΓL)
    (hq : q + 2 ≤ W) (haW : a + 2 = W) (hv : v + 2 ≤ W) (hk : k + 2 ≤ W - 1)
    (hm : m + 2 ≤ W - 1) (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃) (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
    ∀ i < oneStepSteps W q m k a v A + 1 + brT W m k a A Ys₃,
      (bridgeDet.run i
        ⟨bridgeDet.start, (oneStepIn W q m k a v A L R6).left,
          (oneStepIn W q m k a v A L R6).head,
          (oneStepIn W q m k a v A L R6).right⟩).state ≠ bridgeDet.accept
      ∧ (bridgeDet.run i
        ⟨bridgeDet.start, (oneStepIn W q m k a v A L R6).left,
          (oneStepIn W q m k a v A L R6).head,
          (oneStepIn W q m k a v A L R6).right⟩).state ≠ bridgeDet.reject := by
  have hstep := oneStep_run_aux W q m k a v A L R6 hq haW hv hk hm hA
  have hbr : bridge.run (brT W m k a A Ys₃)
      ⟨bridge.start, (oneStepOut W q m k a v A L R6).left,
        (oneStepOut W q m k a v A L R6).head, (oneStepOut W q m k a v A L R6).right⟩
      = bridgeOut W m k a A L R6 := by
    rw [BridgeHlink.oneStepOut_right_brRin]
    exact StepBridge.bridge_run W m k a A L R6 y Ys₃ (fun p hp => (hA p hp).1) hy hYs hyne
  have hbrSafe : ∀ i < brT W m k a A Ys₃,
      (bridge.run i ⟨bridge.start, (oneStepOut W q m k a v A L R6).left,
        (oneStepOut W q m k a v A L R6).head,
        (oneStepOut W q m k a v A L R6).right⟩).state ≠ bridge.accept ∧
      (bridge.run i ⟨bridge.start, (oneStepOut W q m k a v A L R6).left,
        (oneStepOut W q m k a v A L R6).head,
        (oneStepOut W q m k a v A L R6).right⟩).state ≠ bridge.reject := by
    rw [BridgeHlink.oneStepOut_right_brRin]
    exact StepBridge.bridge_noHalt W m k a A L R6 y Ys₃ (fun p hp => (hA p hp).1) hy hYs hyne
  exact (seq_round oneStep bridge rfl (oneStepIn W q m k a v A L R6)
    (oneStepSteps W q m k a v A) (oneStepOut W q m k a v A L R6) hstep.1 hstep.2 rfl
    (brT W m k a A Ys₃) (bridgeOut W m k a A L R6) hbr hbrSafe).2

/-! ## 4. 迭代不变量：`|A| = i` 与显式界 -/

/-- 一趟之后多一格：`A' = A ++ [(a,false)]`（E5 的 `A'` 口径）。 -/
def grow (A : List (ℕ × Bool)) (a : ℕ) : List (ℕ × Bool) := A ++ [(a, false)]

theorem grow_len (A : List (ℕ × Bool)) (a : ℕ) :
    (grow A a).length = A.length + 1 := by
  simp [grow]

/-- 第 `i` 趟的 `A`（`a i` = 第 `i` 趟新加的格值）。 -/
def Aof (A : List (ℕ × Bool)) (a : ℕ → ℕ) : ℕ → List (ℕ × Bool)
  | 0 => A
  | i + 1 => grow (Aof A a i) (a i)

theorem Aof_zero (A : List (ℕ × Bool)) (a : ℕ → ℕ) : Aof A a 0 = A := rfl

theorem Aof_succ (A : List (ℕ × Bool)) (a : ℕ → ℕ) (i : ℕ) :
    Aof A a (i + 1) = Aof A a i ++ [(a i, false)] := rfl

/-- **`|A| = i`（加初值）**：`|Aof i| = |A₀| + i`。 -/
theorem invA_len (A : List (ℕ × Bool)) (a : ℕ → ℕ) :
    ∀ i, (Aof A a i).length = A.length + i
  | 0 => by simp [Aof]
  | i + 1 => by
    rw [Aof_succ, List.length_append, List.length_singleton, invA_len A a i]
    omega

/-- 值界逐趟保持：每格 `false` 且 `p.1 + 2 ≤ W`。 -/
theorem invA_run (W : ℕ) (A : List (ℕ × Bool)) (a : ℕ → ℕ)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) (ha : ∀ i, a i + 2 ≤ W) :
    ∀ i, ∀ p ∈ Aof A a i, p.2 = false ∧ p.1 + 2 ≤ W
  | 0 => hA
  | i + 1 => by
    intro p hp
    rw [Aof_succ] at hp
    rcases List.mem_append.mp hp with h | h
    · exact invA_run W A a hA ha i p h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨rfl, ha i⟩

/-- **显式界**：第 `i` 趟格区长度 = `W * (|A₀| + i)`。 -/
theorem invA_cells (W : ℕ) (A : List (ℕ × Bool)) (a : ℕ → ℕ)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) (ha : ∀ i, a i + 2 ≤ W) (i : ℕ) :
    (encCellsW W (Aof A a i)).length = W * (A.length + i) := by
  rw [encCellsW_length W (Aof A a i)
    (fun v hv => (invA_run W A a hA ha i v hv).2), invA_len A a i]

/-- 一趟之内 `hA` 的**传递**（这就是「逐趟传下去」那一格）。 -/
theorem grow_pres (W a : ℕ) (A : List (ℕ × Bool))
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1 + 2 ≤ W) (ha : a + 2 ≤ W) :
    ∀ p ∈ grow A a, p.2 = false ∧ p.1 + 2 ≤ W := by
  intro p hp
  rw [grow] at hp
  rcases List.mem_append.mp hp with h | h
  · exact hA p h
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨rfl, ha⟩

/-- 一趟之内 `hAn` 的**传递**。 -/
theorem grow_len_nA (nA a : ℕ) (A : List (ℕ × Bool)) (hAn : A.length = nA) :
    (grow A a).length = nA + 1 := by
  rw [grow_len, hAn]

/-! ## 5. `decide` 小例 -/

theorem dec_cell_4_2 : decodeCell (encCellW 4 2) = 3 := by decide

theorem dec_cells_4 : decodeCell (encCellsW 4 [(2, false), (1, true), (0, false)]) = 3 := by
  decide

theorem dec_tseg_3 : decodeCell (List.replicate 4 o ++ (z :: [o, s])) = 4 := by decide

theorem Aof_len_ex0 : (Aof [] (fun _ => 3) 0).length = 0 := by decide

theorem Aof_len_ex1 : (Aof [] (fun _ => 3) 1).length = 1 := by decide

theorem Aof_len_ex2 : (Aof [(1, false)] (fun _ => 3) 3).length = 4 := by decide

theorem Aof_cells_ex : (encCellsW 4 (Aof [] (fun _ => 1) 3)).length = 12 := by decide

theorem readHdr_steps_ex : ((encCellW 4 0).tail).length + 2 = 5 := by decide

end BridgeDet
end PvsNP
