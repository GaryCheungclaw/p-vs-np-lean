import PvsNP.BackSafe
import PvsNP.StepBackLemmas
import PvsNP.PhaseSafe

/-!
# T3 阶段 4c′：把「找头」和「回锚点」串成一整段

待建的总装机 `stepTM`（尚不存在）的每个阶段都要**同进同出同一个锚点**，才能用 `TM.seq` 串起来。这里把

* 阶段 1 `StepPhase.phaseFindHead`（从配置段开头右扫到唯一的 `x`，停在头格上）
* 阶段 4c `StepBack.backToSep`（往左走回分隔符 `s`，再右移一格站到格子区第一个符号上）

串成一台机器 `phaseFindHead.seq backToSep`，并证明它跑完之后的**确切落点**。

## 串机的三根拐杖

1. `TM.seq_run_accept_from'`（`Seq.lean`）——终点格局直接给成 `c'`，不用写投影项；
2. `PhaseSafe.phaseFindHead_run_state_cfg`（前半段）与 `BackSafe.backToSep_run_state`（后半段）
   —— 每台机器在到达接受态之前不停机；
3. `StepPhase.phaseFindHead_run_cfg` / `StepBack.backToSep_run` —— 每台机器走多少步、落在哪个格局。

## 这条式子里的列表算术

`phaseFindHead` 收工时的左带子是 `(findWalked W q v A).reverse ++ L`，而

```
findWalked W q v A = encCellW W q ++ s :: (encCellsW W A ++ o^(v+1))
```

逆过来就是「最近的先」：

```
(encCellsW W A ++ o^(v+1)) 的反序  ++  s  ++  (encCellW W q) 的反序  ++  L
```

`backToSep` 要的是「`A'' ++ b :: s :: L`」这个形状，其中 `b` 是紧挨着 `s` 左边的那个符号。
`encCellsW W A ++ o^(v+1)` 一定以 `o` 开头（格子串每格都以 `o` 开头，`A` 空时那串 `o` 也以 `o` 开头），
所以它的**反序的最后一位**就是 `o` —— 于是 `b = o`，`A''` 就是去掉这一位之后剩下的部分，即
`(encCellsW W A ++ o^(v+1)).tail.reverse`。

判据：零 sorry、零新 axiom。
-/

namespace PvsNP
namespace FindAndBack

open PvsNP Lookup Lookup.CfgCodec

/-! ## 0. 列表算术：`encCellsW W A ++ o^(v+1)` 以 `o` 开头 -/

/-- `encCellsW W A ++ o^(v+1)` 一定以 `o` 开头（每格以 `o` 开头；`A` 空时那串 `o` 非空）。 -/
theorem encCellsW_head_o (W : ℕ) (A : List (ℕ × Bool)) (v : ℕ)
    (hA : ∀ p ∈ A, p.2 = false) :
    encCellsW W A ++ List.replicate (v + 1) o
      = o :: (encCellsW W A ++ List.replicate (v + 1) o).tail := by
  cases A with
  | nil =>
    rw [encCellsW, List.nil_append, List.replicate_succ]
    rfl
  | cons p t =>
    obtain ⟨c, h⟩ := p
    have hh : h = false := hA (c, h) (by simp)
    subst hh
    have hunf : encCellsW W ((c, false) :: t) = encCellW W c ++ encCellsW W t := by
      simp [encCellsW]
    rw [hunf, encCellW, List.replicate_succ, List.cons_append, List.append_assoc]
    simp [List.cons_append, List.append_assoc]

/-- 格子区（含头格那串 `o`）里没有分隔符 `s`。 -/
theorem s_not_mem_findY (W : ℕ) (A : List (ℕ × Bool)) (v : ℕ) :
    s ∉ encCellsW W A ++ List.replicate (v + 1) o := by
  intro h
  rcases List.mem_append.mp h with h1 | h2
  · exact StepBackLemmas.s_not_mem_encCellsW W A h1
  · exact (by decide : s ≠ o) (List.eq_of_mem_replicate h2)

/-- 回锚点要走的那一段（`(encCellsW W A ++ o^(v+1)).tail.reverse`）里没有 `s`。 -/
theorem s_not_mem_tail_reverse (W : ℕ) (A : List (ℕ × Bool)) (v : ℕ) :
    ∀ c ∈ (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse, c ≠ s := by
  intro c hc hcs
  have hY : s ∉ encCellsW W A ++ List.replicate (v + 1) o := s_not_mem_findY W A v
  have h1 : c ∈ (encCellsW W A ++ List.replicate (v + 1) o).tail := List.mem_reverse.mp hc
  have h2 : c ∈ encCellsW W A ++ List.replicate (v + 1) o := List.mem_of_mem_tail h1
  exact hY (hcs ▸ h2)

/-- **关键分解**：找到头之后，左带子（`findWalked` 的反序）正好是
「回锚点要走的一段 」+ `o` + `s` + 「状态格的反序」。 -/
theorem findWalked_reverse_eq (W v : ℕ) (A : List (ℕ × Bool)) (q : ℕ)
    (hA : ∀ p ∈ A, p.2 = false) (L : List ΓL) :
    (StepPhase.findWalked W q v A).reverse ++ L
      = (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse ++ o :: s ::
          ((encCellW W q).reverse ++ L) := by
  have hY := encCellsW_head_o W A v hA
  rw [StepPhase.findWalked, List.reverse_append, List.reverse_cons, hY, List.reverse_cons]
  simp [List.append_assoc]

/-- 那一段的长度：`|A| * W + v`（就是 `backToSep` 要走的「左格数」）。 -/
theorem findY_tail_length (W : ℕ) (A : List (ℕ × Bool)) (v : ℕ)
    (hAv : ∀ p ∈ A, p.1 + 2 ≤ W) :
    (encCellsW W A ++ List.replicate (v + 1) o).tail.length = A.length * W + v := by
  have hlen : (encCellsW W A ++ List.replicate (v + 1) o).length = A.length * W + (v + 1) := by
    rw [List.length_append, List.length_replicate, StepPhase.encCellsW_length W A hAv]
  have hne : encCellsW W A ++ List.replicate (v + 1) o ≠ [] := by
    intro h
    have h2 := hlen
    rw [h] at h2
    simp at h2
  rw [List.length_tail, hlen]
  omega

/-! ## 1. 串机主定理：找到头 + 回锚点 -/

/-- **找头 + 回锚点**：从配置段开头（`encCfgW` 的尾巴，`o` 上）出发，

* 先跑 `|A| * W + (W + v + 3)` 步找到头格的 `x`（`A` 是头格左边的格子，`v` 是头格的值）；
* 再跑 `v + |A| * W + 3` 步往左走回分隔符 `s`、再右移一格；

一共 `(|A|*W + (W+v+3)) + 1 + (v + |A|*W + 3)` 步，落在

```
⟨接受态, s :: (状态格的反序 ++ 左带子), o, (encCellsW W A ++ o^(v+1)).tail ++ x :: 右带子⟩
```

即：**头停在紧挨 `s` 右边的那个 `o` 上**，左边是把配置段前缀原样保存（逆序），
右边是「格子区剩余部分 + 头格那串 `o` 的其余 `o` + 头的 `x` + 原右带子」。 -/
theorem findAndBack_run (W q v : ℕ) (A B : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hv : v + 2 ≤ W)
    (hA : ∀ p ∈ A, p.2 = false) (hAv : ∀ p ∈ A, p.1 + 2 ≤ W) (L R : List ΓL) :
    (StepPhase.phaseFindHead.seq StepBack.backToSep).run
      ((A.length * W + (W + v + 3)) + 1 + (v + A.length * W + 3))
      ⟨Sum.inl 0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
    = ⟨Sum.inr 1, s :: ((encCellW W q).reverse ++ L), o,
        (encCellsW W A ++ List.replicate (v + 1) o).tail ++ x ::
          (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R)⟩ := by
  have hrun := StepPhase.phaseFindHead_run_cfg W q v A B hq hv hA hAv L R
  have hlen := findY_tail_length W A v hAv
  -- 前半段：到接受态之前不停机
  have hM : ∀ i < A.length * W + (W + v + 3),
      (StepPhase.phaseFindHead.run i
        ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ 1 ∧
      (StepPhase.phaseFindHead.run i
        ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩).state ≠ 2 :=
    fun i hi => PhaseSafe.phaseFindHead_run_state_cfg W q v A B hq hv hA hAv L R i (by omega)
  -- 后半段：从「头格上」出发回锚点，到接受态之前不停机
  have hN : ∀ i < v + A.length * W + 3,
      (StepBack.backToSep.run i ⟨StepBack.backToSep.start,
        (StepPhase.findWalked W q v A).reverse ++ L, x,
        List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R⟩).state ≠ 1 ∧
      (StepBack.backToSep.run i ⟨StepBack.backToSep.start,
        (StepPhase.findWalked W q v A).reverse ++ L, x,
        List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R⟩).state ≠ 2 := by
    intro i hi
    have hi' : i ≤ (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse.length + 2 := by
      rw [List.length_reverse, hlen]; omega
    have hstate := BackSafe.backToSep_run_state
      (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse o
      ((encCellW W q).reverse ++ L) (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R) x
      (s_not_mem_tail_reverse W A v) (by decide) (by decide) i hi'
    simpa [findWalked_reverse_eq W v A q hA L,
      show (0 : Fin 3) = StepBack.backToSep.start from rfl] using hstate
  -- 后半段的确切落点
  have hcore : StepBack.backToSep.run (v + A.length * W + 3)
      ⟨0, (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse ++ o :: s ::
          ((encCellW W q).reverse ++ L), x,
        List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R⟩
      = ⟨1, s :: ((encCellW W q).reverse ++ L), o,
          (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse.reverse ++ x ::
            (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R)⟩ := by
    rw [show v + A.length * W + 3 =
      (encCellsW W A ++ List.replicate (v + 1) o).tail.reverse.length + 3 from by
        rw [List.length_reverse, hlen]; omega]
    exact StepBack.backToSep_run _ o ((encCellW W q).reverse ++ L)
      (List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R) x
      (s_not_mem_tail_reverse W A v) (by decide) (by decide)
  -- 串起来
  have h := TM.seq_run_accept_from' StepPhase.phaseFindHead StepBack.backToSep rfl
    ⟨0, L, o, (encCfgW W q (A ++ (v, true) :: B)).tail ++ R⟩
    ⟨1, (StepPhase.findWalked W q v A).reverse ++ L, x,
      List.replicate (W - (v + 2)) w ++ encCellsW W B ++ R⟩
    hrun hM rfl (v + A.length * W + 3) hN
  rw [h]
  dsimp only
  rw [show StepBack.backToSep.start = (0 : Fin 3) from rfl]
  rw [findWalked_reverse_eq W v A q hA L]
  rw [hcore]
  simp only [List.reverse_reverse]

#print axioms PvsNP.FindAndBack.encCellsW_head_o
#print axioms PvsNP.FindAndBack.findWalked_reverse_eq
#print axioms PvsNP.FindAndBack.findAndBack_run

end FindAndBack
end PvsNP
