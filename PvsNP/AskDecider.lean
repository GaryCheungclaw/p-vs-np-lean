import PvsNP.AskSpace
import PvsNP.AskWriteBack
import PvsNP.Reindex

/-!
# F5 · 把 ask 设备接成一台带 oracle 的 `SpaceDecider`

前四棒交的东西：

* `AskDevice`：检测机 `detect`（内层机进 `ask` → 清左带 → `pending`）；
* `AskHang`：`hang`（`detect` ▸ 交接子机 ▸ 子机跑完落 `Ctl.after`）；
* `AskWriteBack`：`writeAns` 一步写回答案 + `Restores` 归位规格 + `askAnswer_run`；
* `AskSpace`：整段空间账（格数 `= 1 + |z|`、查询块逐字留、显式多项式
  `P(n) = (1 + d + (e+1)^D + D) · n^(max d (e·D))`）。

本棒只做**封装**：把 `hang M ask S` 用状态重命名（`TM.reindex`）装进现成的
`SpaceDecider` 结构（不自定义近似版），并给出它的三条账：

1. `askDecider` —— 真正的 `SpaceDecider`（`M` 段 = `hang` 重命名到 `Fin k`）；
2. `askDecider_accepts` —— **没 ask 时**判定结果与内层机逐位相同
   （即「oracle 没被问到，答案无关」，用 `runInSpace` 逐段镜像证）；
3. `askDecider_run` / `askDecider_space` —— **问到 ask 时**整段 `t+1+(k+2)+(1+b+1)` 步后
   落 `Ctl.after`、格数 `= 1 + |z|` 且 `≤ spaceCoef · n^spaceDeg`（直接吃 F4）。

## 为什么 `hang` 不 `.seq` 写回段（诚实记账）

`TM.seq` 的交接条件是「前段进**接受态**」。`hang` 的 `accept = Sum.inl M.accept`、
跑完子机后故意停在**非停机**的 `Ctl.after`（`step_finish` 原地不动），所以
`hang.seq writeAns` 的第二段永远不会启动 —— 写回是**语句层面**接的（`askAnswer_run`），
不是机器层面。要做成一台机器就得改 `hang` 的 `after` 出口，那是 `AskHang.lean` 的地盘
（本棒红线：不许改），留给下一棒。

零 sorry / 零 admit；公理 ⊆ `{propext, Quot.sound, Classical.choice}`。
-/

namespace PvsNP

-- `Ctl` 的有限性（`AskHang.Ctl` 只 `deriving DecidableEq`，这里补 `Fintype`，不改原文件）。
deriving instance Fintype for AskHang.Ctl

namespace AskDecider

open TM

variable {k m sk : ℕ}

/-- 状态重命名：`Fin k ⊕ Ctl (Fin sk) ≃ Fin (card)`。 -/
noncomputable abbrev eState (k sk : ℕ) :
    (Fin k ⊕ AskHang.Ctl (Fin sk)) ≃ Fin (Fintype.card (Fin k ⊕ AskHang.Ctl (Fin sk))) :=
  Fintype.equivFin _

/-- **带 oracle 的判定器**：内层机 `M`（`ask` 是查询态）、子机 `S`、声称的次数界 `d`。
机器段 = `hang M ask S` 换名到 `Fin k`（`SpaceDecider` 要求 `Fin` 形状）。
写回段（`writeAns`）如文件头所说在语句层面接，不进这台机器的状态集。 -/
noncomputable def askDecider (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (d : ℕ) : SpaceDecider where
  k := Fintype.card (Fin k ⊕ AskHang.Ctl (Fin sk))
  m := m
  M := (AskHang.hang M ask S).reindex (eState k sk)
  d := d

@[simp] theorem askDecider_k (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (d : ℕ) :
    (askDecider M ask S d).k = Fintype.card (Fin k ⊕ AskHang.Ctl (Fin sk)) := rfl

@[simp] theorem askDecider_m (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (d : ℕ) : (askDecider M ask S d).m = m := rfl

@[simp] theorem askDecider_d (M : TM (Fin k) (Fin m)) (ask : Fin k)
    (S : TM (Fin sk) (Fin m)) (d : ℕ) : (askDecider M ask S d).d = d := rfl

/-! ## 1. 没 ask：判定结果就是内层机的判定

先把「内层机从任意格局起、`T` 步内不进 `ask`」这段的空间受限运行整段镜像过来。 -/

/-- 单步镜像（内层格局处、未停机、`state ≠ ask`）。 -/
theorem step_mirror (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (hq : c.state ≠ ask) (hc : ¬ M.halted c) :
    (AskHang.hang M ask S).step ⟨Sum.inl c.state, c.left, c.head, c.right⟩
      = ⟨Sum.inl (M.step c).state, (M.step c).left, (M.step c).head, (M.step c).right⟩ :=
  AskHang.step_inl M ask S c.state hq c.left c.head c.right hc

/-- `hang` 在 `Sum.inl q`（`q ≠ ask`）处的停机 ⟺ 内层机停机。 -/
theorem halted_inl (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (q : Fin k) (l : List (Fin m)) (a : Fin m) (r : List (Fin m)) (_hq : q ≠ ask) :
    (AskHang.hang M ask S).halted ⟨Sum.inl q, l, a, r⟩ = M.halted ⟨q, l, a, r⟩ := by
  unfold TM.halted
  simp only [AskHang.hang, Sum.inl.injEq]

/-- **空间受限运行整段镜像**：内层机 `T` 步内不进 `ask` ⇒ 挂接机与内层机逐位同步。 -/
theorem runInSpace_mirror (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (c : Cfg (Fin k) (Fin m)) (SB : ℕ) :
    ∀ T : ℕ, (∀ i, i ≤ T → (M.run i c).state ≠ ask) →
      (AskHang.hang M ask S).runInSpace SB T ⟨Sum.inl c.state, c.left, c.head, c.right⟩ =
        (M.runInSpace SB T c).map
          (fun c' => ⟨Sum.inl c'.state, c'.left, c'.head, c'.right⟩)
  | 0, _ => by
    by_cases h : c.space ≤ SB
    · have h' : (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
          Cfg (Fin k ⊕ AskHang.Ctl (Fin sk)) (Fin m)).space ≤ SB := h
      simp [TM.runInSpace, h, h']
    · have h' : ¬ (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
          Cfg (Fin k ⊕ AskHang.Ctl (Fin sk)) (Fin m)).space ≤ SB := h
      simp [TM.runInSpace, h, h']
  | T + 1, hno => by
    have h0 : c.state ≠ ask := hno 0 (by omega)
    by_cases h : c.space ≤ SB
    · have h' : (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
          Cfg (Fin k ⊕ AskHang.Ctl (Fin sk)) (Fin m)).space ≤ SB := h
      rw [PvsNP.runInSpace_succ, PvsNP.runInSpace_succ, if_pos h, if_pos h']
      by_cases hh : M.halted c
      · have hh' : (AskHang.hang M ask S).halted
            ⟨Sum.inl c.state, c.left, c.head, c.right⟩ := by
          rw [halted_inl M ask S c.state c.left c.head c.right h0]; exact hh
        rw [if_pos hh, if_pos hh']; simp
      · have hh' : ¬ (AskHang.hang M ask S).halted
            ⟨Sum.inl c.state, c.left, c.head, c.right⟩ := by
          rw [halted_inl M ask S c.state c.left c.head c.right h0]; exact hh
        rw [if_neg hh, if_neg hh', step_mirror M ask S c h0 hh]
        have hno' : ∀ i, i ≤ T → (M.run i (M.step c)).state ≠ ask := by
          intro i hi
          have hstep : (M.run i (M.step c)).state = (M.run (i + 1) c).state := by
            cases i with
            | zero => rfl
            | succ j => rfl
          rw [hstep]; exact hno (i + 1) (by omega)
        rw [runInSpace_mirror M ask S (M.step c) SB T hno']
    · have h' : ¬ (⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
          Cfg (Fin k ⊕ AskHang.Ctl (Fin sk)) (Fin m)).space ≤ SB := h
      rw [PvsNP.runInSpace_succ, PvsNP.runInSpace_succ, if_neg h, if_neg h']
      rfl

/-- **`askDecider_accepts`（无 ask 分支）**：只要内层机在给定步数内不进 `ask`，
带 oracle 的判定器的判定结果与内层机**逐位相同**（`configCount` 是外层卡片的步数上限）。 -/
theorem askDecider_accepts (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (d : ℕ) (x : List Bool) (SB T : ℕ)
    (hnoask : ∀ i, i ≤ T → (M.run i (M.init x)).state ≠ ask) :
    (askDecider M ask S d).M.acceptsInSpaceBound x SB T = M.acceptsInSpaceBound x SB T := by
  change ((AskHang.hang M ask S).reindex (eState k sk)).acceptsInSpaceBound x SB T
      = M.acceptsInSpaceBound x SB T
  rw [TM.acceptsInSpaceBound_reindex (eState k sk) (AskHang.hang M ask S) x SB T]
  unfold TM.acceptsInSpaceBound
  have hinitH : (AskHang.hang M ask S).init x
      = ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ :=
    by cases x <;> rfl
  rw [hinitH, runInSpace_mirror M ask S (M.init x) SB T hnoask]
  cases hr : M.runInSpace SB T (M.init x) with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    show decide ((⟨Sum.inl c.state, c.left, c.head, c.right⟩ :
        Cfg (Fin k ⊕ AskHang.Ctl (Fin sk)) (Fin m)).state = (AskHang.hang M ask S).accept)
      = decide (c.state = M.accept)
    exact decide_eq_decide.2 (by simp [AskHang.hang])

/-! ## 2. 问到 ask：整段落 `Ctl.after`，带子逐字是子机交还的带子 -/

/-- **`askDecider_run`**：内层机第 `t` 步首进 `ask`、查询块长 `k`、子机 `b` 步内不停、`b` 步后
`Restores` 归位 —— 则整台（重命名后）跑 `t+1+(k+2)+(1+b+1)` 步后落在 `Ctl.after`
（重命名像），带子 = 子机交还的带子（左带空、查询块逐字还在右带）。 -/
theorem askDecider_run (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (d : ℕ) (x : List Bool) (t kk b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = kk)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List (Fin m)) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (st : Fin sk) (hst : st = S.accept ∨ st = S.reject)
    (hrest : ∀ r' : List (Fin m), S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨st, [], M.blank, r'⟩) :
    ∃ r' : List (Fin m),
      (askDecider M ask S d).M.run (t + 1 + (kk + 2) + (1 + b + 1))
          ((askDecider M ask S d).M.init x)
        = ⟨(eState k sk) (Sum.inr AskHang.Ctl.after), [], M.blank, r'⟩ := by
  obtain ⟨r', hrun⟩ := AskWriteBack.hang_run_st M ask S x t kk b h hask hacc hrej hbuf hlen
    hhead hbl hb st hst (fun r' => by simpa using congrArg Cfg.state (hrest r'))
  refine ⟨r', ?_⟩
  change ((AskHang.hang M ask S).reindex (eState k sk)).run
      (t + 1 + (kk + 2) + (1 + b + 1))
      (((AskHang.hang M ask S).reindex (eState k sk)).init x)
    = ⟨(eState k sk) (Sum.inr AskHang.Ctl.after), [], M.blank, r'⟩
  have hinitHang : (AskHang.hang M ask S).init x
      = ⟨Sum.inl (M.init x).state, (M.init x).left, (M.init x).head, (M.init x).right⟩ :=
    by cases x <;> rfl
  rw [hinitHang] at hrun
  rw [TM.reindex_init, hinitHang, TM.reindex_run (eState k sk) (AskHang.hang M ask S)
    (t + 1 + (kk + 2) + (1 + b + 1)) ⟨Sum.inl (M.init x).state, (M.init x).left,
    (M.init x).head, (M.init x).right⟩, hrun]
  simp only [hrest r', Cfg.reindex]

/-! ## 3. 空间界 = F4 的显式多项式 -/

/-- **`askDecider_space`**：整段跑完的格数精确 `= 1 + |z|`（`z` = 查询块，一条带），
并在 `|z| ≤ n^e + e` 时**吃下 F4 的显式界**
`P(n) = (1 + d + (e+1)^D + D) · n^(max d (e·D))`。

（`|z| ≤ n^e + e` 是「查询长有界」——F1 §2 里 `q(n) = n^e + e` 的那一条；本棒不证它，
由下一棒的子机/检测段给。） -/
theorem askDecider_space (M : TM (Fin k) (Fin m)) (ask : Fin k) (S : TM (Fin sk) (Fin m))
    (d : ℕ) (x : List Bool) (t kk b : ℕ)
    (h : ∀ i < t, (M.run i (M.init x)).state ≠ ask ∧ ¬ M.halted (M.run i (M.init x)))
    (hask : (M.run t (M.init x)).state = ask)
    (hacc : ask ≠ M.accept) (hrej : ask ≠ M.reject)
    (hbuf : ∀ a ∈ (M.run t (M.init x)).left, a ≠ M.blank)
    (hlen : (M.run t (M.init x)).left.length = kk)
    (hhead : (M.run t (M.init x)).head ≠ M.blank)
    (hbl : M.blank = S.blank)
    (hb : ∀ (r' : List (Fin m)) (i : ℕ), i < b →
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.accept ∧
      (S.run i ⟨S.start, [], M.blank, r'⟩).state ≠ S.reject)
    (st : Fin sk) (hst : st = S.accept ∨ st = S.reject)
    (hrest : ∀ r' : List (Fin m), S.run b ⟨S.start, [], M.blank, r'⟩ = ⟨st, [], M.blank, r'⟩)
    (eD n : ℕ) (hn : 1 ≤ n) (hD : 1 ≤ eD) :
    ∃ r' : List (Fin m),
      (askDecider M ask S d).M.run (t + 1 + (kk + 2) + (1 + b + 1))
          ((askDecider M ask S d).M.init x)
        = ⟨(eState k sk) (Sum.inr AskHang.Ctl.after), [], M.blank, r'⟩ ∧
      AskSpace.cells (⟨(eState k sk) (Sum.inr AskHang.Ctl.after), [], M.blank, r'⟩ :
          Cfg (Fin (Fintype.card (Fin k ⊕ AskHang.Ctl (Fin sk)))) (Fin m))
        = 1 + r'.length ∧
      (r'.length ≤ n ^ eD + eD →
        1 + r'.length ≤ AskSpace.spaceCoef d eD eD * n ^ AskSpace.spaceDeg d eD eD) := by
  obtain ⟨r', hrun⟩ := askDecider_run M ask S d x t kk b h hask hacc hrej hbuf hlen hhead
    hbl hb st hst hrest
  refine ⟨r', hrun, ?_, ?_⟩
  · show ([] : List (Fin m)).length + 1 + r'.length = 1 + r'.length
    simp
  · intro hz
    -- F4 的显式界：`n^d + d` 与 `(n^e+e)^D + D` 之和 ≤ coef · n^deg，
    -- 这里只需要 `1 + |z| ≤ n^d + d + ((n^e+e)^D + D)` 的那半边。
    have hpow : 1 ≤ n ^ d := Nat.one_le_pow d n hn
    have hBC : n ^ eD + eD ≤ (n ^ eD + eD) ^ eD := by
      have h1 : (n ^ eD + eD) ^ 1 ≤ (n ^ eD + eD) ^ eD :=
        Nat.pow_le_pow_right (by omega) hD
      simpa using h1
    have h1 : 1 + r'.length ≤ (n ^ d + d) + ((n ^ eD + eD) ^ eD + eD) := by omega
    exact le_trans h1 (AskSpace.space_bound d eD eD n hD hn)

/-! ## 4. 小例（`decide`）：最简内层 + 最简子机一条 -/

namespace Smoke

/-- 最简内层：一步接受（`0 → 1`；`1` = accept、`2` = reject、`3` = ask）。 -/
def inner : TM (Fin 4) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ _ => (1, 1, Dir.stay)

/-- 最简子机：一步接受。 -/
def subTM : TM (Fin 3) (Fin 2) where
  start := 0
  accept := 1
  reject := 2
  blank := 0
  inp := fun b => if b then 1 else 0
  δ := fun _ _ => (1, 1, Dir.stay)

/-- 装出来的确实是个 `SpaceDecider`。 -/
noncomputable example : SpaceDecider := askDecider inner (3 : Fin 4) subTM 2

/-- 状态数 = `Fin 4 ⊕ Ctl (Fin 3)` 的基数 = 4 + 3 + 3 = 10。 -/
example : (askDecider inner (3 : Fin 4) subTM 2).k = 10 := by decide

/-- 次数界原样带出来。 -/
example : (askDecider inner (3 : Fin 4) subTM 2).d = 2 := rfl

/-- `inner` 跑一步就进 accept，之后原地不动。 -/
theorem inner_run_one : ∀ i, 1 ≤ i →
    inner.run i (inner.init [true]) = inner.run 1 (inner.init [true]) := by
  intro i hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' : inner.run (1 + j) (inner.init [true]) = inner.run 1 (inner.init [true]) :=
      ih (by omega)
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega, TM.run_succ, ih',
      TM.step, if_pos (by decide : inner.halted (inner.run 1 (inner.init [true])))]

/-- 无 ask 分支：`inner` 一步就接受，从不在任何步数里进 `ask`（`ask` 态 `3` 的 δ 走不到）⇒
判定器与内层机判定相同（小实例：3 格空间够）。 -/
example :
    (askDecider inner (3 : Fin 4) subTM 2).M.acceptsInSpaceBound [true] 3 8
      = inner.acceptsInSpaceBound [true] 3 8 := by
  have hno : ∀ i, i ≤ 8 → (inner.run i (inner.init [true])).state ≠ (3 : Fin 4) := by
    intro i _
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; decide
    · rw [inner_run_one i hpos]; decide
  exact askDecider_accepts inner (3 : Fin 4) subTM 2 [true] 3 8 hno

/-- 空间界的数值实例（F4 §5 同款）：`d = 2, e = D = 1, n = 3`。
`coef = 1+2+2 = 5? ` —— 实算 `(1+1)^1 = 2` ⇒ coef = 1 + 2 + 2 + 1 = 6，deg = max 2 1 = 2。 -/
example : AskSpace.spaceDeg 2 1 1 = 2 := by decide
example : AskSpace.spaceCoef 2 1 1 = 6 := by decide

end Smoke

end AskDecider
end PvsNP

#print axioms PvsNP.AskDecider.askDecider_accepts
#print axioms PvsNP.AskDecider.askDecider_run
#print axioms PvsNP.AskDecider.askDecider_space
