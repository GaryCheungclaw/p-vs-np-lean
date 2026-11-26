import PvsNP.GapBridge3

/-!
# T3 · `Link7`：8c 命中出口 → `bridge3` 入口（三段抄进格区）

8c 命中（`RoundFinal.round_full_run_hit_nohM`）落在「三段在头**后面**、头压 `o`」的形状；
`bridge3`（`GapBridge3.bridge3_run`）要的是「三段在头**前面**、头压 `x`、紧贴一个 `t`」。
本文件补上中间那台适配机：

```
link = walkX K ▸ bridge3        （K = |blk| + 1）
```

**为什么左走就行**：8c 出口左文（近端→远）是
`z o^(q1+1) z o^(γ+1) z o^(γ+1) L`；读成物理序（左→右）刚好是
`L o^(γ+1) z o^(γ+1) z o^(q1+1) z [o]` —— 三段本来就是 `encU γ ++ encU γ ++ encU q1`。
把 `L` 取成 `t :: w^P ++ c :: W`（`t` 紧贴第一段、`w^P` 是格区填充、`c` 是被落点占掉的那格），
穿过整块 `blk`（`z o^(q1+1) z o^(γ+1) z o^(γ+1) t w^P`）再走一格站到 `c` 上、把它写成 `x`，
右文翻过来逐字就是 `w^P ++ t :: encU γ ++ encU γ ++ encU q1 ++ (o :: Rest)` =
`bridge3` 的入口（`A = []`、`k₁ = γ`、`k₂ = γ`、`k₃ = q1`、`R' = o :: Rest`）。

⚠️ 口径：
* 本文件从「8c 命中出口的**带子**」出发（`L` 取上式的那个实例，是代入不是削弱）。
  状态是 `link` 自己的起点（`Sum.inl (Sum.inl K)`）——8c 出口态嵌进 `link` 的那一步
  （「状态嵌入组合子」）是项目级老账（见 `NOTES_T3_assembly.md`），**没有**做；
* `bridge3` 出口 → `stepB` 那一段**接不上**（不是差一个标记），缺口账见 `NOTES_T3_link_plan.md` §4/§6。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Link7

open PvsNP Lookup GapBridge3 GapBridgeN GapBridge

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

/-! ## 1. 适配机 `walkX`：左走 K 格 + 落点写 `x` -/

/-- 适配机状态：`inl k` = 还要左走 `k` 格；`inr 0` 接受；`inr 1` 拒绝（不可达）。 -/
abbrev QW : Type := ℕ ⊕ Fin 2

instance : DecidableEq QW := by unfold QW; infer_instance

/-- 左走计数 + 落点写 `x`。状态号：`inl k` 计数相、`inr 0` 接受、`inr 1` 拒绝。 -/
def walkX (K : ℕ) : TM QW ΓL where
  start := Sum.inl K
  accept := Sum.inr 0
  reject := Sum.inr 1
  blank := z
  inp := fun _ => o
  δ := fun q g =>
    match q with
    | Sum.inl k => if k = 0 then (Sum.inr 0, x, Dir.stay) else (Sum.inl (k - 1), g, Dir.left)
    | Sum.inr _ => (q, g, Dir.stay)

theorem walkX_accept (K : ℕ) : (walkX K).accept = Sum.inr (0 : Fin 2) := rfl
theorem walkX_reject (K : ℕ) : (walkX K).reject = Sum.inr (1 : Fin 2) := rfl
theorem walkX_start (K : ℕ) : (walkX K).start = Sum.inl K := rfl

/-- 左走一步（左文非空、计数非零）。 -/
theorem walkX_step_left {K k : ℕ} (hk : k ≠ 0) (b : ΓL) (L : List ΓL) (a : ΓL)
    (R : List ΓL) :
    (walkX K).step ⟨Sum.inl k, b :: L, a, R⟩ = ⟨Sum.inl (k - 1), L, b, a :: R⟩ := by
  have h1 : ¬ ((Sum.inl k : QW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl k : QW) = Sum.inr (1 : Fin 2)) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkX, hk, TM.move]

/-- 落点写 `x`（计数归零那步）。 -/
theorem walkX_step_write (K : ℕ) (L : List ΓL) (a : ΓL) (R : List ΓL) :
    (walkX K).step ⟨Sum.inl 0, L, a, R⟩ = ⟨Sum.inr 0, L, x, R⟩ := by
  have h1 : ¬ ((Sum.inl (0 : ℕ) : QW) = Sum.inr (0 : Fin 2)) := by simp
  have h2 : ¬ ((Sum.inl (0 : ℕ) : QW) = Sum.inr (1 : Fin 2)) := by simp
  simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkX, if_true, TM.move]

/-- 左走一步的**状态**（不看带子）：计数非零就减一。 -/
theorem walkX_step_state {K k : ℕ} (hk : k ≠ 0) (l : List ΓL) (a : ΓL) (R : List ΓL) :
    ((walkX K).step ⟨Sum.inl k, l, a, R⟩).state = Sum.inl (k - 1) := by
  cases l with
  | nil =>
    have h1 : ¬ ((Sum.inl k : QW) = Sum.inr (0 : Fin 2)) := by simp
    have h2 : ¬ ((Sum.inl k : QW) = Sum.inr (1 : Fin 2)) := by simp
    simp only [TM.step, TM.halted, h1, h2, or_false, ite_false, walkX, hk, TM.move]
  | cons b l' => rw [walkX_step_left hk b l' a R]

/-- **计数相的状态轨迹**：从 `inl k` 出发，`i ≤ k` 步后的状态是 `inl (k - i)`。 -/
theorem walkX_state_iter {K : ℕ} {k : ℕ} :
    ∀ (i : ℕ) (c : Cfg QW ΓL), c.state = Sum.inl k → i ≤ k →
      ((walkX K).run i c).state = Sum.inl (k - i)
  | 0, c, hc, _ => by simp [TM.run, hc]
  | (i + 1), c, hc, hi => by
    have hk : k ≠ 0 := by omega
    obtain ⟨st, l, a, r⟩ := c
    simp only at hc
    cases hc
    show ((walkX K).run i ((walkX K).step ⟨Sum.inl k, l, a, r⟩)).state = Sum.inl (k - (i + 1))
    have hst : ((walkX K).step ⟨Sum.inl k, l, a, r⟩).state = Sum.inl (k - 1) :=
      walkX_step_state (K := K) hk l a r
    rw [walkX_state_iter i _ hst (by omega)]
    congr 1
    omega

/-- **走完一块 + 写 `x`**：左文是 `A ++ c :: B`（`A` 在近端），走 `|A|+1` 格落在 `c` 上写 `x`。 -/
theorem walkX_run (K : ℕ) (A : List ΓL) (c : ΓL) (B : List ΓL) (a : ΓL) (R : List ΓL) :
    (walkX K).run (A.length + 2) ⟨Sum.inl (A.length + 1), A ++ c :: B, a, R⟩
      = ⟨Sum.inr 0, B, x, A.reverse ++ a :: R⟩ := by
  induction A generalizing c B a R with
  | nil =>
    show (walkX K).run (0 + 2) ⟨Sum.inl (0 + 1), ([] : List ΓL) ++ c :: B, a, R⟩
      = ⟨Sum.inr 0, B, x, ([] : List ΓL).reverse ++ a :: R⟩
    rw [show ([] : List ΓL) ++ c :: B = c :: B from rfl]
    show (walkX K).run 1 ((walkX K).step ⟨Sum.inl (0 + 1), c :: B, a, R⟩)
      = ⟨Sum.inr 0, B, x, a :: R⟩
    rw [walkX_step_left (K := K) (k := 0 + 1) (by omega) c B a R]
    rw [show (0 : ℕ) + 1 - 1 = 0 from rfl]
    show (walkX K).step ⟨Sum.inl 0, B, c, a :: R⟩ = ⟨Sum.inr 0, B, x, a :: R⟩
    rw [walkX_step_write]
  | cons a0 A' ih =>
    show (walkX K).run ((a0 :: A').length + 2)
        ⟨Sum.inl ((a0 :: A').length + 1), (a0 :: A') ++ c :: B, a, R⟩
      = ⟨Sum.inr 0, B, x, (a0 :: A').reverse ++ a :: R⟩
    show (walkX K).run (A'.length + 2)
        ((walkX K).step ⟨Sum.inl (A'.length + 2), a0 :: (A' ++ c :: B), a, R⟩)
      = ⟨Sum.inr 0, B, x, (a0 :: A').reverse ++ a :: R⟩
    rw [walkX_step_left (K := K) (k := A'.length + 2) (by omega) a0 (A' ++ c :: B) a R]
    rw [show A'.length + 2 - 1 = A'.length + 1 from by omega]
    rw [ih c B a0 (a :: R)]
    simp [List.reverse_cons, List.append_assoc]

/-- `walkX` 沿途不停机。 -/
theorem walkX_safe (K : ℕ) (A : List ΓL) (c : ΓL) (B : List ΓL) (a : ΓL) (R : List ΓL)
    (i : ℕ) (hi : i < A.length + 2) :
    ((walkX K).run i ⟨Sum.inl (A.length + 1), A ++ c :: B, a, R⟩).state
        ≠ (walkX K).accept ∧
      ((walkX K).run i ⟨Sum.inl (A.length + 1), A ++ c :: B, a, R⟩).state
        ≠ (walkX K).reject := by
  have hst : ((walkX K).run i ⟨Sum.inl (A.length + 1), A ++ c :: B, a, R⟩).state
      = Sum.inl (A.length + 1 - i) :=
    walkX_state_iter (K := K) i _ rfl (by omega)
  rw [hst, walkX_accept, walkX_reject]
  exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩

/-! ## 2. 块 `blk`：8c 出口近端那一整块（三段 + `t` + `w^P`） -/

/-- 近端块：`z o^(q1+1) z o^(γ+1) z o^(γ+1) t w^P`（近端在前）。 -/
def blk (γ q1 P : ℕ) : List ΓL :=
  z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
    (z :: (List.replicate (γ + 1) o ++ (t :: List.replicate P w))))))

/-- **块翻过来 = `w^P ++ t :: encU γ ++ encU γ ++ encU q1`**（这就是 `bridge3` 入口的右文）。 -/
theorem blk_rev (γ q1 P : ℕ) :
    (blk γ q1 P).reverse
      = List.replicate P w ++ (t :: (encU γ ++ (encU γ ++ encU q1))) := by
  simp [blk, encU, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.cons_append]

/-- 块长：`q1 + 2γ + P + 7`。 -/
theorem blk_len (γ q1 P : ℕ) : (blk γ q1 P).length = q1 + 2 * γ + P + 7 := by
  simp [blk, List.length_append, List.length_replicate]
  omega

/-! ## 3. 8c 命中出口的带子 = 本机入口的带子（代入 `L`） -/

/-- 8c 出口（`round_full_run_hit_nohM`）的左文，`L := t :: w^P ++ c :: W` 时逐字等于 `blk ++ c :: W`。 -/
theorem hit_left_eq (γ q1 P : ℕ) (W : List ΓL) (c : ΓL) :
    z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
      z :: (List.replicate (γ + 1) o ++ (t :: (List.replicate P w ++ c :: W))))))
      = blk γ q1 P ++ c :: W := by
  simp [blk, List.append_assoc]

/-! ## 4. 装配：`link = walkX ▸ bridge3` -/

/-- `bridge3` 的状态类型（照 `GapBridge3.bridge3`）。 -/
abbrev Q3 : Type := ((((Fin 10 ⊕ ℕ) ⊕ Fin 10) ⊕ ℕ) ⊕ Fin 10)

instance : DecidableEq Q3 := by unfold Q3; infer_instance

/-- `bridge3` 的步数（= `bridge3_run` 的步数表达式，`k₁ = k₂ = γ`、`k₃ = q1`、`A = []`）。 -/
def b3steps (γ q1 P : ℕ) : ℕ :=
  tSeg P γ [] + 1 + tMark1 P γ [] + 1 +
  tSeg (P - (γ + 1) - 1) γ ([] ++ z :: List.replicate (γ + 1) o) + 1 +
  tMark2 P γ γ [] + 1 +
  tSeg (P - (γ + 1) - 1 - (γ + 1) - 1) q1
    ([] ++ z :: (List.replicate (γ + 1) o ++ z :: List.replicate (γ + 1) o))

/-- `bridge3` 的出口配置（入口是 `blk` 翻过来的那个）。 -/
def b3Exit (γ q1 P : ℕ) (W Rest : List ΓL) : Cfg Q3 ΓL :=
  ⟨Sum.inr 8,
    s :: (List.replicate (q1 + 1) o ++ (s :: (List.replicate (γ + 1) o ++
      (s :: (List.replicate (γ + 1) o ++ W))))), x,
    List.replicate (P - (γ + 1) - 1 - (γ + 1) - 1 - (q1 + 1) - 1) w ++
      ([] ++ z :: (List.replicate (γ + 1) o ++ z :: List.replicate (γ + 1) o)) ++
      z :: (List.replicate (q1 + 1) o ++ z :: (o :: Rest))⟩

/-- 总步数：`(|blk| + 2) + 1 + b3steps`（走 `|blk|+1` 格 + 写 `x` + 交接 1 步 + `bridge3`）。 -/
def linksteps (γ q1 P : ℕ) : ℕ := ((blk γ q1 P).length + 2) + 1 + b3steps γ q1 P

/-- 适配器 + `bridge3` 串成一台机。 -/
def link (γ q1 P : ℕ) : TM (QW ⊕ Q3) ΓL := (walkX ((blk γ q1 P).length + 1)).seq bridge3

/-- `bridge3` 起点的逐字写法（`rfl`）。 -/
theorem bridge3_start :
    GapBridge3.bridge3.start = Sum.inl (Sum.inl (Sum.inl (Sum.inl (0 : Fin 10)))) := rfl

/-- `bridge3` 接受/拒绝态的逐字写法（`rfl`）。 -/
theorem bridge3_accept : GapBridge3.bridge3.accept = Sum.inr pullSeg.accept := rfl
theorem bridge3_reject : GapBridge3.bridge3.reject = Sum.inr pullSeg.reject := rfl

/-! ## 5. `bridge3` 那半：入口 = `blk` 翻过来，出口 = `b3Exit` -/

/-- `bridge3` 从 `blk` 翻过来的入口跑到 `b3Exit`（代入 `k₁=k₂=γ`、`k₃=q1`、`A=[]`）。 -/
theorem b3_run (γ q1 P : ℕ) (W Rest : List ΓL)
    (h1 : γ + 3 ≤ P) (h2 : γ + 3 ≤ P - (γ + 1) - 1)
    (h3 : q1 + 3 ≤ P - (γ + 1) - 1 - (γ + 1) - 1) :
    GapBridge3.bridge3.run (b3steps γ q1 P)
        ⟨GapBridge3.bridge3.start, W, x, (blk γ q1 P).reverse ++ o :: Rest⟩
      = b3Exit γ q1 P W Rest
    ∧ ∀ i < b3steps γ q1 P,
        (GapBridge3.bridge3.run i
          ⟨GapBridge3.bridge3.start, W, x, (blk γ q1 P).reverse ++ o :: Rest⟩).state
            ≠ GapBridge3.bridge3.accept
        ∧ (GapBridge3.bridge3.run i
          ⟨GapBridge3.bridge3.start, W, x, (blk γ q1 P).reverse ++ o :: Rest⟩).state
            ≠ GapBridge3.bridge3.reject := by
  have h := bridge3_run_safe P γ γ q1 ([] : List ΓL) W (o :: Rest) OZW_nil NoZ_nil h1 h2 h3
  refine ⟨?_, ?_⟩
  · simpa [b3Exit, b3steps, blk, bridge3_start, encU, List.append_assoc, List.cons_append,
      List.nil_append] using h.1
  · intro i hi
    simpa [b3Exit, b3steps, blk, bridge3_start, bridge3_accept, bridge3_reject, encU,
      List.append_assoc, List.cons_append, List.nil_append] using h.2 i hi

/-! ## 6. 主定理 -/

/-- **`link_run_aux`**：从 8c 命中出口的**带子**（`blk ++ c :: W`，`c` 是落点那格）出发，
`linksteps` 步后落在 `bridge3` 的出口（三段已抄进格区，头在游标 `x` 上）。 -/
theorem link_run_aux (γ q1 P : ℕ) (W Rest : List ΓL) (c : ΓL)
    (h1 : γ + 3 ≤ P) (h2 : γ + 3 ≤ P - (γ + 1) - 1)
    (h3 : q1 + 3 ≤ P - (γ + 1) - 1 - (γ + 1) - 1) :
    (link γ q1 P).run (linksteps γ q1 P)
        ⟨(link γ q1 P).start, blk γ q1 P ++ c :: W, o, Rest⟩
      = ⟨Sum.inr (b3Exit γ q1 P W Rest).state, (b3Exit γ q1 P W Rest).left,
          (b3Exit γ q1 P W Rest).head, (b3Exit γ q1 P W Rest).right⟩
    ∧ ∀ i < linksteps γ q1 P,
        ((link γ q1 P).run i
          ⟨(link γ q1 P).start, blk γ q1 P ++ c :: W, o, Rest⟩).state
            ≠ (link γ q1 P).accept
        ∧ ((link γ q1 P).run i
          ⟨(link γ q1 P).start, blk γ q1 P ++ c :: W, o, Rest⟩).state
            ≠ (link γ q1 P).reject := by
  have h3r := b3_run γ q1 P W Rest h1 h2 h3
  have h := Search5Run.seq_round (walkX ((blk γ q1 P).length + 1)) GapBridge3.bridge3 rfl
    ⟨Sum.inl ((blk γ q1 P).length + 1), blk γ q1 P ++ c :: W, o, Rest⟩
    ((blk γ q1 P).length + 2)
    ⟨Sum.inr 0, W, x, (blk γ q1 P).reverse ++ o :: Rest⟩
    (walkX_run ((blk γ q1 P).length + 1) (blk γ q1 P) c W o Rest)
    (walkX_safe ((blk γ q1 P).length + 1) (blk γ q1 P) c W o Rest)
    rfl
    (b3steps γ q1 P) (b3Exit γ q1 P W Rest) h3r.1 h3r.2
  refine ⟨?_, ?_⟩
  · simpa [link, linksteps, TM.seq, walkX_start] using h.1
  · intro i hi
    exact h.2 i (by simpa [linksteps] using hi)

/-- **`link_run`**：入口 → 出口的 run 等式（步数显式）。 -/
theorem link_run (γ q1 P : ℕ) (W Rest : List ΓL) (c : ΓL)
    (h1 : γ + 3 ≤ P) (h2 : γ + 3 ≤ P - (γ + 1) - 1)
    (h3 : q1 + 3 ≤ P - (γ + 1) - 1 - (γ + 1) - 1) :
    (link γ q1 P).run (linksteps γ q1 P)
        ⟨(link γ q1 P).start, blk γ q1 P ++ c :: W, o, Rest⟩
      = ⟨Sum.inr (b3Exit γ q1 P W Rest).state, (b3Exit γ q1 P W Rest).left,
          (b3Exit γ q1 P W Rest).head, (b3Exit γ q1 P W Rest).right⟩ :=
  (link_run_aux γ q1 P W Rest c h1 h2 h3).1

/-- **`link_run_safe`**：跑到接受态之前不停机（外层 `seq` / `branch` 要的 side condition）。 -/
theorem link_run_safe (γ q1 P : ℕ) (W Rest : List ΓL) (c : ΓL)
    (h1 : γ + 3 ≤ P) (h2 : γ + 3 ≤ P - (γ + 1) - 1)
    (h3 : q1 + 3 ≤ P - (γ + 1) - 1 - (γ + 1) - 1) (i : ℕ)
    (hi : i < linksteps γ q1 P) :
    ((link γ q1 P).run i
        ⟨(link γ q1 P).start, blk γ q1 P ++ c :: W, o, Rest⟩).state
          ≠ (link γ q1 P).accept
    ∧ ((link γ q1 P).run i
        ⟨(link γ q1 P).start, blk γ q1 P ++ c :: W, o, Rest⟩).state
          ≠ (link γ q1 P).reject :=
  (link_run_aux γ q1 P W Rest c h1 h2 h3).2 i hi

/-- **`link_run_from_hit`**：入口逐字写成 8c 命中出口（`round_full_run_hit_nohM`）的左文
（`L := t :: w^P ++ c :: W`），其余同上。 -/
theorem link_run_from_hit (γ q1 P : ℕ) (W Rest : List ΓL) (c : ΓL)
    (h1 : γ + 3 ≤ P) (h2 : γ + 3 ≤ P - (γ + 1) - 1)
    (h3 : q1 + 3 ≤ P - (γ + 1) - 1 - (γ + 1) - 1) :
    (link γ q1 P).run (linksteps γ q1 P)
        ⟨(link γ q1 P).start,
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ (t :: (List.replicate P w ++ c :: W)))))),
          o, Rest⟩
      = ⟨Sum.inr (b3Exit γ q1 P W Rest).state, (b3Exit γ q1 P W Rest).left,
          (b3Exit γ q1 P W Rest).head, (b3Exit γ q1 P W Rest).right⟩ := by
  rw [hit_left_eq]
  exact link_run γ q1 P W Rest c h1 h2 h3

/-! ## 7. `decide` 小实例（真跑一遍）

参数：`γ = 0`、`q1 = 0`、`P = 9`、`W = []`、`Rest = [w]`、`c = w`。 -/

/-- 块长核对：`(blk 0 0 9).length = 16`。 -/
example : (blk 0 0 9).length = 16 := by decide

/-- 块翻过来的形状核对（`w^9 ++ t :: encU 0 ++ encU 0 ++ encU 0`）。 -/
example : (blk 0 0 9).reverse
    = List.replicate 9 w ++ (t :: (encU 0 ++ (encU 0 ++ encU 0))) := by decide

/-- 总步数：`linksteps 0 0 9 = 18 + 1 + b3steps 0 0 9`。 -/
example : linksteps 0 0 9 = 18 + 1 + b3steps 0 0 9 := by decide

section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- **全程真跑**：`link` 从入口到出口，`decide` 逐格核对。 -/
example : (link 0 0 9).run (linksteps 0 0 9)
    ⟨(link 0 0 9).start, blk 0 0 9 ++ w :: ([] : List ΓL), o, [w]⟩
    = ⟨Sum.inr (b3Exit 0 0 9 [] [w]).state, (b3Exit 0 0 9 [] [w]).left,
        (b3Exit 0 0 9 [] [w]).head, (b3Exit 0 0 9 [] [w]).right⟩ := by
  decide

end

end Link7
end PvsNP

#print axioms PvsNP.Link7.link_run
#print axioms PvsNP.Link7.link_run_safe
#print axioms PvsNP.Link7.link_run_from_hit
