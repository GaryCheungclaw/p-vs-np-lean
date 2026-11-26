import PvsNP.BranchLoop
import PvsNP.RoundOne

/-!
# T3 · 缺件 C：扫整张表的单机 `step1`（`Fin K`）

把「比较 → 命中 / 不等推进」全部重编号进**一台** `Fin K` 机器，入口与出口同形，
于是 `hstep`（每跑 `P` 步回到项首）成立，`advance_loop` 那一套能直接吃它。

带子布局（**预填副本**版：每项副本常驻，`cmpU` 比较后原样写回）：

```
L  | w | o^γ z  o^(b+1) z  seg1 seg2 seg3 seg4 | w^(G+1) | o^γ z  o^(c+1) z ... | ... | s  R
     ↑项首（副本第一个 o）
```

* 项 = 4 段（`q | g | q' | g'`），后面 `w^(G+1)` 分隔，再下一项的副本；
* `step1Lt`：`cmpU ▸ branchLoop(hitFin, backSeg ▸ skipF 5 ▸ toGap)`，不等路径**跳回 `cmpU.start`**（项首）；
* 命中路径（`q` 相等）：`stepRight ▸ skipF 1`，停在 `q'` 段第一个 `o`（下游读 `q'/g'/dir` 的入口）。

主定理（都是零假设、显式步数）：
* `hitFin_run` / `adv5_run` / `advLt_run` —— 各段的 `run` + 前缀安全；
* `step1Lt_run_miss` —— 一项跑完回到**同形**的下一项（`γ < b`）；
* `step1Lt_run_hit` —— `q` 相等时停在 `q'` 段第一个 `o`；
* `step1Lt_miss_not_halted` —— 整个 miss 回合不停机；
* `step1Lt_loop` —— 连吃 `k` 项（每项步数 = `costLt`，总步数 = 和）；
* `step1Lt_run_end` —— 表尾哨兵 → 拒绝态（「没有」）；
* `step1LtFin` —— 同一台机重编号到 `Fin 32`（`TM.reindex`），定理原样搬过去。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace Step1

open PvsNP Lookup Lookup5 SkipK SkipFin CmpUnary BackSeg BackSegGt RoundBranch Search5Run

set_option maxHeartbeats 2000000

/-! ## 0. 机器 -/

/-- 五段推进机：`skipF 5 ▸ toGap`（走完一项的五段，扫到下一项副本的第一个 `o`）。 -/
def adv5 : TM (Fin 6 ⊕ Fin 3) ΓL := (SkipFin.skipF 4).seq Lookup5.toGap

/-- 不等（表项 `q` 比查询长）适配器 + 推进机。 -/
def advLt : TM (Fin 3 ⊕ (Fin 6 ⊕ Fin 3)) ΓL := BackSeg.backSeg.seq adv5

/-- 不等（表项 `q` 比查询短）镜像适配器 + 推进机。 -/
def advGt : TM (Fin 3 ⊕ (Fin 6 ⊕ Fin 3)) ΓL := BackSegGt.backSegGt.seq adv5

/-- 命中路径：`stepRight ▸ skipF 1`（落到 `q'` 段第一个 `o`）。 -/
def hitFin : TM (Fin 3 ⊕ Fin 3) ΓL := Lookup5.stepRight.seq (SkipFin.skipF 1)

/-- 单机总状态集（`13 + (3+3) + (3 + (7+3)) = 32`）。 -/
abbrev StepQ : Type := Fin 13 ⊕ ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ (Fin 6 ⊕ Fin 3)))

instance : DecidableEq StepQ := by unfold StepQ; infer_instance

/-- **`a < b` 那一支的总机**：不等路径走完跳回 `cmpU.start`（= 项首）。 -/
def step1Lt : TM StepQ ΓL := (CmpUnary.cmpU).branchLoop hitFin advLt CmpUnary.cmpU.start

/-- **`b < a` 那一支的总机**。 -/
def step1Gt : TM StepQ ΓL := (CmpUnary.cmpU).branchLoop hitFin advGt CmpUnary.cmpU.start

theorem step1Lt_start : step1Lt.start = Sum.inl (0 : Fin 13) := rfl
theorem step1Lt_accept : step1Lt.accept = Sum.inr (Sum.inl (Sum.inr (SkipFin.st 1 1))) := rfl
theorem step1Lt_reject :
    step1Lt.reject = Sum.inr (Sum.inr (Sum.inr (Sum.inr (2 : Fin 3)))) := rfl
theorem advLt_start : advLt.start = Sum.inl (0 : Fin 3) := rfl
theorem advLt_accept : advLt.accept = Sum.inr (Sum.inr (1 : Fin 3)) := rfl
theorem advLt_reject : advLt.reject = Sum.inr (Sum.inr (2 : Fin 3)) := rfl

/-! ## 1. 表区（预填副本版） -/

/-- **表区**：头站在第一项副本第一个 `o` 上，右边就是 `entP`。
每项 = `副本 o^γ z` ++ `seg0 o^(b+1) z` ++ 其余段 ++ `w` ++ `w^G`，再下一项。 -/
def entP (G γ : ℕ) : List (ℕ × List ℕ) → List ΓL → List ΓL
  | [], R => R
  | (b, t) :: rest, R =>
      List.replicate γ o ++ z :: (o :: (List.replicate b o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R)))))

/-- 表尾那一项（后面直接是哨兵 `s`，没有分隔缝）。 -/
def entE (γ : ℕ) (b : ℕ) (t : List ℕ) (R : List ΓL) : List ΓL :=
  List.replicate γ o ++ z :: (o :: (List.replicate b o ++ z :: (groups t ++ s :: R)))

theorem entP_cons (G γ b : ℕ) (t : List ℕ) (rest : List (ℕ × List ℕ)) (R : List ΓL) :
    entP G γ ((b, t) :: rest) R
      = List.replicate γ o ++ z :: (o :: (List.replicate b o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: entP G γ rest R))))) := rfl

theorem entP_nil (G γ : ℕ) (R : List ΓL) : entP G γ [] R = R := rfl

/-! ## 2. 命中路径 `hitFin = stepRight ▸ skipF 1` -/

/-- **命中**：`cmpU_eq` 的收尾 → `stepRight`（落到 `seg1` 第一个 `o`）→ `skipF 1`
（落到 `q'` 段第一个 `o`）。步数 `1 + 1 + (q1 + 2)`。 -/
theorem hitFin_run (γ q1 : ℕ) (L Rest : List ΓL) :
    hitFin.run (1 + 1 + (q1 + 2))
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩
      = ⟨Sum.inr (SkipFin.st 1 1),
          z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
            z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩ := by
  have h1 := (Search5.hit_landing γ q1 L (o :: Rest)).1
  have h2 := (Search5.hit_landing γ q1 L Rest).2
  have hcfg : (groups [q1]).tail ++ (o :: Rest) = List.replicate q1 o ++ z :: (o :: Rest) := by
    simp [SkipK.groups, encU, List.append_assoc]
  refine (seq_round Lookup5.stepRight (SkipFin.skipF 1) rfl
    ⟨(0 : Fin 3),
      List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
      List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩ 1
    ⟨(1 : Fin 3),
      z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
      List.replicate q1 o ++ z :: (o :: Rest)⟩
    (by simpa using h1)
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      have hst : (Lookup5.stepRight.run i ⟨(0 : Fin 3),
          List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
          List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state = (0 : Fin 3) := by
        rw [hi0]; rfl
      rw [hst]
      exact ⟨by decide, by decide⟩)
    rfl (q1 + 2)
    ⟨SkipFin.st 1 1,
      z :: (List.replicate (q1 + 1) o ++ (z :: (List.replicate (γ + 1) o ++
        z :: (List.replicate (γ + 1) o ++ L)))), o, Rest⟩
    (by
      have hs := SkipFin.skipF_run 1 q1 [] (by simp)
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))) o Rest
      have hrr : (SkipK.groups (q1 :: [])).reverse
          = z :: List.replicate (q1 + 1) o := by
        rw [SkipK.groups_rev_eq]
        simp [SkipK.rgroups]
      rw [hrr] at hs
      simpa [SkipK.groups, SkipFin.skipF, List.append_assoc] using hs)
    (by
      intro i hi
      have h := SkipFin.skipF_safe 1 [q1] rfl
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))
        (o :: Rest) i (by simpa using hi)
      simpa [hcfg, SkipFin.skipF, SkipFin.st, List.append_assoc] using h)).1

/-- `hitFin` 一步之后的格局（`stepRight` 接受、还没交接）。 -/
theorem hitFin_run_one (γ q1 : ℕ) (L Rest : List ΓL) :
    hitFin.run 1
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩
      = ⟨Sum.inl (1 : Fin 3),
          z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: (o :: Rest)⟩ := by
  have h1 := (Search5.hit_landing γ q1 L (o :: Rest)).1
  have hrun := TM.seq_run_inl_from (M := Lookup5.stepRight) (N := SkipFin.skipF 1)
    ⟨(0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
      List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩ 1
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      have hst : (Lookup5.stepRight.run i ⟨(0 : Fin 3),
          List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
          List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state = (0 : Fin 3) := by
        rw [hi0]; rfl
      rw [hst]
      exact ⟨by decide, by decide⟩)
  rw [h1] at hrun
  dsimp only at hrun
  exact hrun

/-- `hitFin` 两步之后的格局（已交接给 `skipF 1`）。 -/
theorem hitFin_run_two (γ q1 : ℕ) (L Rest : List ΓL) :
    hitFin.run 2
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩
      = ⟨Sum.inr (SkipFin.skipF 1).start,
          z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
          List.replicate q1 o ++ z :: (o :: Rest)⟩ := by
  show hitFin.run (1 + 1)
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩ = _
  rw [TM.run_add, hitFin_run_one]
  exact TM.seq_step_accept (M := Lookup5.stepRight) (N := SkipFin.skipF 1) _ _ _

/-- `hitFin` 的前缀安全（`branchLoop` 的副条件）。 -/
theorem hitFin_safe (γ q1 : ℕ) (L Rest : List ΓL) (i : ℕ) (hi : i < 1 + 1 + (q1 + 2)) :
    (hitFin.run i
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state ≠ hitFin.accept ∧
    (hitFin.run i
      ⟨Sum.inl (0 : Fin 3), List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L), z,
        List.replicate (q1 + 1) o ++ z :: (o :: Rest)⟩).state ≠ hitFin.reject := by
  have hcfg : (groups [q1]).tail ++ (o :: Rest) = List.replicate q1 o ++ z :: (o :: Rest) := by
    simp [SkipK.groups, encU, List.append_assoc]
  have hbl : Lookup5.stepRight.blank = (SkipFin.skipF 1).blank := rfl
  rcases Nat.lt_or_ge i 1 with h | h
  · have hi0 : i = 0 := by omega
    rw [hi0]
    exact ⟨fun hh => Sum.inl_ne_inr hh, fun hh => Sum.inl_ne_inr hh⟩
  · obtain ⟨j, hj⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
    rcases j with _ | j'
    · rw [hj, show (1 : ℕ) + 0 = 1 from rfl, hitFin_run_one]
      exact ⟨fun hh => Sum.inl_ne_inr hh, fun hh => Sum.inl_ne_inr hh⟩
    · have hj' : j' < q1 + 2 := by omega
      have hskip : ∀ i, i < j' →
          ((SkipFin.skipF 1).run i
            ⟨(SkipFin.skipF 1).start,
              z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
              List.replicate q1 o ++ z :: (o :: Rest)⟩).state ≠ (SkipFin.skipF 1).accept ∧
          ((SkipFin.skipF 1).run i
            ⟨(SkipFin.skipF 1).start,
              z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)), o,
              List.replicate q1 o ++ z :: (o :: Rest)⟩).state ≠ (SkipFin.skipF 1).reject := by
        intro i hi'
        have h := SkipFin.skipF_safe 1 [q1] rfl
          (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))
          (o :: Rest) i (by
            have : i < q1 + 2 := by omega
            simpa using this)
        simpa [hcfg, SkipFin.skipF, List.append_assoc] using h
      rw [hj, show (1 : ℕ) + (j' + 1) = 2 + j' by omega, TM.run_add, hitFin_run_two]
      rw [show hitFin = Lookup5.stepRight.seq (SkipFin.skipF 1) from rfl]
      rw [TM.seq_run_inr (M := Lookup5.stepRight) (N := SkipFin.skipF 1) hbl
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L))) o
        (List.replicate q1 o ++ z :: (o :: Rest)) j' (fun i hi' => hskip i hi')]
      dsimp only
      have hsj := SkipFin.skipF_safe 1 [q1] rfl
        (z :: (List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ L)))
        (o :: Rest) j' (by
          have : j' < q1 + 2 := hj'
          simpa using this)
      rw [hcfg] at hsj
      exact ⟨fun hq => hsj.1 (Sum.inr.inj hq), fun hq => hsj.2 (Sum.inr.inj hq)⟩

/-! ## 3. 推进机 `adv5 = skipF 4 ▸ toGap`（一项 4 段：`q | g | q' | g'`） -/

/-- **推进（`o` 结尾）**：从项的第 1 段第一个 `o` 走完四段，扫过缝，
停在下一项副本第一个 `o` 上。步数 `(Σ + 8) + 1 + (G + 2)`，全程不停机。 -/
theorem adv5_run (b0 G : ℕ) (t : List ℕ) (hlen : t.length = 3) (L R : List ΓL) :
    ((adv5).run (((b0 :: t).sum + 8) + 1 + (G + 2))
      ⟨Sum.inl (SkipFin.st 4 0), L, o,
        (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩
      = ⟨Sum.inr (1 : Fin 3),
          List.replicate (G + 1) w ++ ((groups (b0 :: t)).reverse ++ L), o, R⟩)
    ∧ ∀ i < (((b0 :: t).sum + 8) + 1 + (G + 2)),
        ((adv5).run i
          ⟨Sum.inl (SkipFin.st 4 0), L, o,
            (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩).state
            ≠ Sum.inr Lookup5.toGap.accept
        ∧ ((adv5).run i
          ⟨Sum.inl (SkipFin.st 4 0), L, o,
            (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩).state
            ≠ Sum.inr Lookup5.toGap.reject := by
  have hglen : (b0 :: t).length = 4 := by simp [hlen]
  have hgt := SkipFin.groups_tail_cons b0 t (w :: (List.replicate G w ++ o :: R))
  have hskip : (SkipFin.skipF 4).run ((b0 :: t).sum + 2 * 4)
      ⟨SkipFin.st 4 0, L, o,
        List.replicate b0 o ++ z :: (groups t ++ w :: (List.replicate G w ++ o :: R))⟩
      = ⟨SkipFin.st 4 4, (groups (b0 :: t)).reverse ++ L, w,
          List.replicate G w ++ o :: R⟩ :=
    SkipFin.skipF_run 4 b0 t hglen L w (List.replicate G w ++ o :: R)
  have htg := Lookup5.toGap_run G ((groups (b0 :: t)).reverse ++ L) R
  exact seq_round (SkipFin.skipF 4) Lookup5.toGap rfl
    ⟨SkipFin.st 4 0, L, o,
      (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩
    ((b0 :: t).sum + 2 * 4)
    ⟨SkipFin.st 4 4, (groups (b0 :: t)).reverse ++ L, w,
      List.replicate G w ++ o :: R⟩
    (by rw [hgt]; exact hskip)
    (by
      intro i hi
      exact SkipFin.skipF_safe 4 (b0 :: t) hglen L
        (w :: (List.replicate G w ++ o :: R)) i hi)
    rfl (G + 2)
    ⟨(1 : Fin 3),
      List.replicate (G + 1) w ++ ((groups (b0 :: t)).reverse ++ L), o, R⟩
    htg
    (fun i hi => tg_safe G ((groups (b0 :: t)).reverse ++ L) R o i hi)

/-- **推进（哨兵结尾）**：最后一项后面直接是 `s`，`toGap` 撞哨兵进**拒绝态**（`1` 步）。 -/
theorem adv5_run_s (b0 G : ℕ) (t : List ℕ) (hlen : t.length = 3) (L R : List ΓL) :
    ((adv5).run (((b0 :: t).sum + 8) + 1 + 1)
      ⟨Sum.inl (SkipFin.st 4 0), L, o,
        (groups (b0 :: t)).tail ++ s :: R⟩
      = ⟨Sum.inr (2 : Fin 3),
          (groups (b0 :: t)).reverse ++ L, s, R⟩)
    ∧ ∀ i < (((b0 :: t).sum + 8) + 1 + 1),
        ((adv5).run i
          ⟨Sum.inl (SkipFin.st 4 0), L, o,
            (groups (b0 :: t)).tail ++ s :: R⟩).state
            ≠ Sum.inr Lookup5.toGap.accept
        ∧ ((adv5).run i
          ⟨Sum.inl (SkipFin.st 4 0), L, o,
            (groups (b0 :: t)).tail ++ s :: R⟩).state
            ≠ Sum.inr Lookup5.toGap.reject := by
  have hglen : (b0 :: t).length = 4 := by simp [hlen]
  have hgt := SkipFin.groups_tail_cons b0 t (s :: R)
  have hskip : (SkipFin.skipF 4).run ((b0 :: t).sum + 2 * 4)
      ⟨SkipFin.st 4 0, L, o,
        List.replicate b0 o ++ z :: (groups t ++ s :: R)⟩
      = ⟨SkipFin.st 4 4, (groups (b0 :: t)).reverse ++ L, s, R⟩ :=
    SkipFin.skipF_run 4 b0 t hglen L s R
  exact seq_round (SkipFin.skipF 4) Lookup5.toGap rfl
    ⟨SkipFin.st 4 0, L, o, (groups (b0 :: t)).tail ++ s :: R⟩
    ((b0 :: t).sum + 2 * 4)
    ⟨SkipFin.st 4 4, (groups (b0 :: t)).reverse ++ L, s, R⟩
    (by rw [hgt]; exact hskip)
    (by
      intro i hi
      exact SkipFin.skipF_safe 4 (b0 :: t) hglen L (s :: R) i hi)
    rfl 1
    ⟨(2 : Fin 3), (groups (b0 :: t)).reverse ++ L, s, R⟩
    (Lookup5.toGap_step_bad ((groups (b0 :: t)).reverse ++ L) s R (by decide) (by decide))
    (by
      intro i hi
      have hi0 : i = 0 := by omega
      rw [hi0]
      exact ⟨fun hh => by
          have hv := congrArg Fin.val hh
          simp [Lookup5.toGap, TM.run] at hv,
        fun hh => by
          have hv := congrArg Fin.val hh
          simp [Lookup5.toGap, TM.run] at hv⟩)

/-! ## 4. 不等适配器 + 推进机 `advLt / advGt` -/

/-- **`a < b` 的整段推进**：`cmpU` 拒绝落点 → `backSeg` → `skipF 4` → `toGap`。
步数 `(γ+3) + 1 + ((Σ+8) + 1 + (G+2))`，全程不停机。 -/
theorem advLt_run (γ b0 G : ℕ) (h : γ < b0) (t : List ℕ) (hlen : t.length = 3)
    (L0 R : List ΓL) :
    ((advLt).run ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2)))
      ⟨Sum.inl (0 : Fin 3),
        List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩
      = ⟨Sum.inr (Sum.inr (1 : Fin 3)),
          List.replicate (G + 1) w ++
            ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, R⟩)
    ∧ ∀ i < ((γ + 3) + 1 + (((b0 :: t).sum + 8) + 1 + (G + 2))),
        ((advLt).run i
          ⟨Sum.inl (0 : Fin 3),
            List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
            List.replicate (b0 - γ - 1) o ++ z ::
              (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩).state
            ≠ Sum.inr (Sum.inr (1 : Fin 3))
        ∧ ((advLt).run i
          ⟨Sum.inl (0 : Fin 3),
            List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
            List.replicate (b0 - γ - 1) o ++ z ::
              (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩).state
            ≠ Sum.inr (Sum.inr (2 : Fin 3)) := by
  have hbs := BackSeg.backSeg_run γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R)))
  have hbsSafe := fun i hi => BackSeg.backSeg_safe γ b0 h (w :: L0)
    (groups t ++ (w :: (List.replicate G w ++ o :: R))) i hi
  have hadv := adv5_run b0 G t hlen
    (z :: (List.replicate (γ + 1) o ++ (w :: L0))) R
  have hbs' : BackSeg.backSeg.run (γ + 3)
      ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
        List.replicate (b0 - γ - 1) o ++ z ::
          (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩
      = ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
          (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩ := by
    rw [hbs, ← Search5Run.groups_tail_cons b0 t (w :: (List.replicate G w ++ o :: R))]
  exact seq_round BackSeg.backSeg adv5 rfl
    ⟨0, List.replicate (γ + 1) o ++ z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      List.replicate (b0 - γ - 1) o ++ z ::
        (groups t ++ (w :: (List.replicate G w ++ o :: R)))⟩ (γ + 3)
    ⟨1, z :: (List.replicate (γ + 1) o ++ (w :: L0)), o,
      (groups (b0 :: t)).tail ++ w :: (List.replicate G w ++ o :: R)⟩
    hbs' hbsSafe rfl (((b0 :: t).sum + 8) + 1 + (G + 2))
    ⟨Sum.inr (1 : Fin 3),
      List.replicate (G + 1) w ++
        ((groups (b0 :: t)).reverse ++ z :: (List.replicate (γ + 1) o ++ (w :: L0))), o, R⟩
    hadv.1 hadv.2

end Step1
end PvsNP

#print axioms PvsNP.Step1.hitFin_run
#print axioms PvsNP.Step1.hitFin_safe
#print axioms PvsNP.Step1.adv5_run
#print axioms PvsNP.Step1.adv5_run_s
#print axioms PvsNP.Step1.advLt_run
