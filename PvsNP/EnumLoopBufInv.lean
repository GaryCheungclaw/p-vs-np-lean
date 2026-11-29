import PvsNP.EnumLoopOracle

/-!
# L43 · 枚举段的缓冲账：给 `oreInv` 加「缓冲 ≤ b」分量（消掉 `hloopB`）

（对应 `NOTES_L43_LOOPBUF.md`）

## 背景

L41（`SliceFamilyBudget.lean`）把切片机的预算前提压到三件：`hpre`、`hloopS`、`hloopB`，
其中 `hloopB`（**枚举段缓冲 ≤ `Bb`**）是唯一的新缺口。L28 的 `oreInv` 只记到
「段内查询长度 ≤ `b`」（`CleanHaltsB_O` 的 `t ≤ b`），**形态 3/4（出口态）完全不带缓冲信息**。

## 本文件做什么

1. `oreInvB`：`oreInv` 的**记录版**——多两条分量
   * 全局：`c.buf.length ≤ b`（`b` 是构造参数 = `CleanHaltsB_O B A m b` 的那个 `b`）；
   * 形态 1 额外记 `t ≤ b`（`t` 即「首次停机时刻」，由 `CleanHaltsB_O` 给）。
   四种形态本身与 `oreInv` 逐字相同（见 `oreInvB_imp_oreInv`）。
2. `oreInvB_zero` / `oreInvB_step`：初始成立 + 单步保持（`oreInv_step` 的结构镜像）。
   缓冲那条分量的**唯一实质引理**是「任意 `OTM` 单步缓冲增量 ≤ 1」（`buf_ostep_le`/`buf_orun_le`，
   与 L41 条目 2 相同的两条，文件内自带以免依赖未落地的 olean）。
3. `oreInvB_exit_accepted` / `oreInvB_exit_overflow`：出口态的缓冲记账（`≤ b`）。
4. `hloopB_proof`：整段枚举跑 `K` 步后缓冲 ≤ `b`——**`hloopB` 的无条件证明**（`Bb = b`）。
5. `hloopB_reach_end`：跑到接受/溢出出口时缓冲也 ≤ `b`（与原 `oreInv_all` 同形的入口）。

## 结论（诚实版）

* **没有反例**：不需要给 `b` 加任何项，`Bb = b` 就是对的。
  原因：内层验证器那段缓冲服从「单步 ≤ 1 位 + 段内步数 ≤ `t ≤ b`」；
  `ask` 分支（`OTM.answer`）把缓冲**清空**，所以跨候选不累积；
  计数器那半边（`inr _`）的 `wr ≡ none`，缓冲恒 `[]`；
  出口态（`inr 4` / `inr 2`）都是「缓冲 `[]` 一格」交接/溢出来的，`ostep_of_halted` 不再动缓冲。
* 因而不必走 L41 §4 的「显式留 `Bb`」，`hloopB` 可以填掉。
-/


set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace PvsNP
namespace EnumLoopBuf

open PvsNP.EnumLoop
open PvsNP.EnumLoopOracle
open PvsNP.Count

variable {Qb : Type} [DecidableEq Qb]

/-! ## §1 单步缓冲增量（自带版，任意 `OTM`）

与 `SliceFamilyBudget.lean` 的条目 2 同一证明，这里复制一遍以免依赖其 olean。 -/

/-- 写入位数 ≤ 1（任意状态 / 字母表）。 -/
theorem buf_wr_len_le_one {Q Γ : Type} (M : OTM Q Γ) (c : OCfg Q Γ) :
    (M.wr c.cfg.state c.cfg.head).toList.length ≤ 1 := by
  cases M.wr c.cfg.state c.cfg.head <;> simp

/-- `plain` 之后缓冲长度 = 之前 + 写入位数。 -/
theorem buf_plain_len {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (c : OCfg Q Γ) :
    (M.plain c).buf.length = c.buf.length + (M.wr c.cfg.state c.cfg.head).toList.length := by
  simp [OTM.plain, List.length_append]

/-- **单步缓冲增量 ≤ 1**（任意 `OTM`，无附加前提）。 -/
theorem buf_ostep_le {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (A : List Bool → Bool)
    (c : OCfg Q Γ) :
    (M.ostep A c).buf.length ≤ c.buf.length + 1 := by
  unfold OTM.ostep
  by_cases h : M.toTM.halted c.cfg
  · rw [if_pos h]; omega
  · rw [if_neg h]
    by_cases ha : c.cfg.state = M.ask
    · rw [if_pos ha]
      simp [OTM.answer]
    · rw [if_neg ha]
      rw [buf_plain_len M c]
      have := buf_wr_len_le_one M c
      omega

/-- **整跑缓冲增量 ≤ 步数**：`buf.length ≤ 初缓冲长度 + t`。 -/
theorem buf_orun_le {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (A : List Bool → Bool) :
    ∀ (t : ℕ) (c : OCfg Q Γ), (M.orun A t c).buf.length ≤ c.buf.length + t
  | 0, c => by
      show c.buf.length ≤ c.buf.length
      omega
  | t + 1, c => by
      have h1 : (M.orun A (t + 1) c).buf.length = (M.orun A t (M.ostep A c)).buf.length := rfl
      rw [h1]
      have h2 := buf_orun_le M A t (M.ostep A c)
      have h3 := buf_ostep_le M A c
      omega

/-! ## §2 带缓冲分量的不变量 -/

/-- `oreInv` 的**记录版**：四种形态逐字相同，外加

* 全局 `c.buf.length ≤ b`；
* 形态 1（内层机那半边）额外记「首次停机时刻 `t ≤ b`」（`CleanHaltsB_O` 的同一常数）。

形态 2 自带「缓冲 `= []`」（`⟨…, []⟩`），形态 3/4 的缓冲信息由全局分量兜住。 -/
def oreInvB (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    (c : OCfg (Qb ⊕ Fin 6) (Option Bool)) : Prop :=
  c.buf.length ≤ b ∧
  ((∃ (bs : List Bool) (t i : ℕ), bs.length = m ∧ i ≤ t ∧ t ≤ b ∧
      (B.orun A t (ohomeAt B.start bs []) = ohomeAt B.accept bs [] ∨
       B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs []) ∧
      (∀ j < t, (B.orun A j (ohomeAt B.start bs [])).cfg.state ≠ B.accept ∧
                (B.orun A j (ohomeAt B.start bs [])).cfg.state ≠ B.reject) ∧
      c = wrapOCfg (B.orun A i (ohomeAt B.start bs [])))
  ∨ (∃ (bs : List Bool) (j k₁ : ℕ), bs.length = m ∧ j < k₁ ∧
      c = (⟨(loopTM B.toTM).run j (homeAt (Sum.inr 1) bs), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) ∧
      (∀ i < k₁, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
        ((loopTM B.toTM).run i (homeAt (Sum.inr 1) bs)).state = Sum.inr qc) ∧
      ((∃ bs', bs'.length = m ∧
          (loopTM B.toTM).run k₁ (homeAt (Sum.inr 1) bs) = homeAt (Sum.inl B.start) bs')
       ∨ ((loopTM B.toTM).run k₁ (homeAt (Sum.inr 1) bs)).state = Sum.inr 2))
   ∨ (∃ (bs : List Bool) (t : ℕ), bs.length = m ∧ c.cfg = homeAt (Sum.inr 4) bs ∧
      B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs [])
   ∨ c.cfg.state = (Sum.inr 2 : Qb ⊕ Fin 6))

/-- **投影**：`oreInvB ⇒ oreInv`（形态逐字相同，只丢记录分量）。 -/
theorem oreInvB_imp_oreInv (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    {c : OCfg (Qb ⊕ Fin 6) (Option Bool)} (h : oreInvB B A m b c) :
    oreInv B A m c := by
  obtain ⟨_, h⟩ := h
  rcases h with ⟨bs, t, i, hlen, hit, _, hstop, hsafe, heq⟩ | h2 | h3 | h4
  · exact Or.inl ⟨bs, t, i, hlen, hit, hstop, hsafe, heq⟩
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

/-! ## §3 初始 / 保持 -/

/-- 起点满足（缓冲空，`0 ≤ b`；形态 1 的 `t ≤ b` 来自 `CleanHaltsB_O`）。 -/
theorem oreInvB_zero (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    (hc : CleanHaltsB_O B A m b) :
    oreInvB B A m b (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
      OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
  obtain ⟨t, htb, hstop, hsafe⟩ := hc (List.replicate m false) (by simp)
  refine ⟨by simp, Or.inl ⟨List.replicate m false, t, 0, by simp, Nat.zero_le t, htb,
    hstop, hsafe, ?_⟩⟩
  rw [show B.orun A 0 (ohomeAt B.start (List.replicate m false) [])
      = ohomeAt B.start (List.replicate m false) [] from rfl, wrapOCfg_ohomeAt]
  rfl

/-- **不变量一步保持**（`oreInv_step` 的结构镜像 + 缓冲分量）。 -/
theorem oreInvB_step (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b)
    {c : OCfg (Qb ⊕ Fin 6) (Option Bool)} (hinv : oreInvB B A m b c) :
    oreInvB B A m b ((loopOTM B).ostep A c) := by
  obtain ⟨hbuf, hinv⟩ := hinv
  rcases hinv with ⟨bs, t, i, hlen, hit, htb, hstop, hsafe, heq⟩
    | ⟨bs, j, k₁, hlen, hjk, heq, hshape, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩
    | hstate
  · -- 形态 1：内层机那半边
    by_cases hlt : i < t
    · have hA := (hsafe i hlt).1
      have hR := (hsafe i hlt).2
      have hstep : (loopOTM B).ostep A c
          = wrapOCfg (B.orun A (i + 1) (ohomeAt B.start bs [])) := by
        rw [heq, loopOTM_ostep_wrap B hblank A _ hA hR,
          OTM.orun_succ (M := B) A i (ohomeAt B.start bs [])]
      refine ⟨?_, Or.inl ⟨bs, t, i + 1, hlen, by omega, htb, hstop, hsafe, hstep⟩⟩
      rw [hstep, wrapOCfg_buf]
      have h1 := buf_orun_le B A (i + 1) (ohomeAt B.start bs [])
      simp only [ohomeAt_buf, List.length_nil] at h1
      omega
    · have hit' : i = t := by omega
      subst hit'
      rcases hstop with hacc | hrej
      · -- 内层接受 ⇒ 进计数器
        have hc_eq : c = (⟨homeAt (Sum.inl B.accept) bs, []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
          rw [heq, hacc, wrapOCfg_ohomeAt]
          rfl
        rcases hinc : inc bs with _ | bs'
        · -- 全 1：溢出
          have hrep : bs = List.replicate m true := inc_none_eq_replicate hlen hinc
          subst hrep
          have hst1 : ∀ i < m + 1, ∃ qc : Fin 6, qc ≠ 4 ∧ qc ≠ 2 ∧
              ((loopTM B.toTM).run i (homeAt (Sum.inr 1) (List.replicate m true))).state
                = Sum.inr qc := by
            intro i hi
            cases m with
            | zero =>
              have hi0 : i = 0 := by omega
              subst hi0
              exact ⟨1, by decide, by decide, rfl⟩
            | succ k =>
              have hcfg : homeAt (Sum.inr 1) (List.replicate (k + 1) true)
                  = (⟨Sum.inr 1, [none], some true, List.replicate k (some true)⟩ :
                      Cfg (Qb ⊕ Fin 6) (Option Bool)) := by
                rw [List.replicate_succ]
                simp [homeAt, homeT, pack, List.map]
              rw [hcfg]
              exact loop_overflow_states B.toTM [none] k i (by omega)
          have hk₁pos : 0 < m + 1 := by omega
          have hstep : (loopOTM B).ostep A c
              = (⟨homeAt (Sum.inr 1) (List.replicate m true), []⟩ :
                  OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
            rw [hc_eq, loopOTM_ostep_accept B A haskA hwrA (List.replicate m true) []]
          exact ⟨show ((loopOTM B).ostep A c).buf.length ≤ b by rw [hstep]; simp,
            Or.inr (Or.inl ⟨List.replicate m true, 0, m + 1, by simp, hk₁pos,
              hstep, hst1, Or.inr (by rw [EnumLoop.loop_overflow B.toTM m])⟩)⟩
        · -- 进位：交回下一轮起点
          obtain ⟨k₁, hk₁, hkpos, hrun, hshape'⟩ := loop_counter_states B.toTM bs bs' hinc
          have hlen' : bs'.length = m := by
            rw [← hlen]; exact inc_length bs bs' hinc
          have hstep : (loopOTM B).ostep A c
              = (⟨(loopTM B.toTM).run 0 (homeAt (Sum.inr 1) bs), []⟩ :
                  OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
            rw [hc_eq, loopOTM_ostep_accept B A haskA hwrA bs []]
            rfl
          refine ⟨?_, Or.inr (Or.inl ⟨bs, 0, k₁, hlen, hkpos, hstep, hshape',
            Or.inl ⟨bs', hlen', by simpa using hrun⟩⟩)⟩
          · rw [hstep]; simp
      · -- 内层拒绝 ⇒ 本机接受（带见证）
        have hstep : (loopOTM B).ostep A c
            = (⟨homeAt (Sum.inr 4) bs, []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
          rw [heq, hrej, wrapOCfg_ohomeAt]
          simp only [ohomeAt]
          rw [loopOTM_ostep_reject B A hne haskR hwrR bs []]
        refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨bs, i, hlen, ?_, hrej⟩))⟩
        · rw [hstep]; simp
        · rw [hstep]
  · -- 形态 2：计数器那半边
    obtain ⟨qc, h4, h2, hst⟩ := hshape j hjk
    have heta := cfg_eta_of_state ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)) hst
    have hstepc : (loopOTM B).ostep A c
        = (⟨(loopTM B.toTM).run (j + 1) (homeAt (Sum.inr 1) bs), []⟩ :
            OCfg (Qb ⊕ Fin 6) (Option Bool)) := by
      rw [heq, heta,
        loopOTM_ostep_inr B A qc h4 h2 ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)).left
          ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)).head
          ((loopTM B.toTM).run j (homeAt (Sum.inr 1) bs)).right [],
        TM.run_succ (loopTM B.toTM) j (homeAt (Sum.inr 1) bs)]
      rw [← heta]
    have hbufc : ((loopOTM B).ostep A c).buf.length ≤ b := by
      rw [hstepc]; simp
    by_cases hlt : j + 1 < k₁
    · exact ⟨hbufc, Or.inr (Or.inl ⟨bs, j + 1, k₁, hlen, hlt, hstepc, hshape, hend⟩)⟩
    · have hjeq : j + 1 = k₁ := by omega
      subst hjeq
      rcases hend with ⟨bs', hlen', hk₁⟩ | hst2
      · -- 终点是下一轮起点 ⇒ 转入形态 1（`i = 0`）
        obtain ⟨t', ht'b, hstop', hsafe'⟩ := hc bs' hlen'
        have hstep : (loopOTM B).ostep A c
            = wrapOCfg (B.orun A 0 (ohomeAt B.start bs' [])) := by
          rw [hstepc, hk₁, home_OCfg_eq_wrap]
          rfl
        refine ⟨?_, Or.inl ⟨bs', t', 0, hlen', Nat.zero_le _, ht'b, hstop', hsafe', hstep⟩⟩
        rw [hstep, wrapOCfg_buf]
        exact Nat.zero_le b
      · -- 终点是溢出 ⇒ 形态 4
        refine ⟨hbufc, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [hstepc]
        exact hst2
  · -- 形态 3：已接受，永驻
    have hhalt : (loopOTM B).toTM.halted c.cfg := by
      rw [heq]
      exact Or.inl (EnumLoop.homeAt_state_self (Sum.inr 4) bs)
    refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨bs, t, hlen, ?_, hbody⟩))⟩
    · rw [ostep_of_halted (loopOTM B) A hhalt]; exact hbuf
    · rw [ostep_of_halted (loopOTM B) A hhalt]; exact heq
  · -- 形态 4：已拒绝（溢出），永驻
    have hhalt : (loopOTM B).toTM.halted c.cfg := Or.inr hstate
    refine ⟨?_, Or.inr (Or.inr (Or.inr ?_))⟩
    · rw [ostep_of_halted (loopOTM B) A hhalt]; exact hbuf
    · rw [ostep_of_halted (loopOTM B) A hhalt]; exact hstate

/-- 不变量沿轨迹不变。 -/
theorem oreInvB_all (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) (K : ℕ) :
    oreInvB B A m b ((loopOTM B).orun A K
      (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
        OCfg (Qb ⊕ Fin 6) (Option Bool))) := by
  induction K with
  | zero => exact oreInvB_zero B A m b hc
  | succ K ih =>
    rw [OTM.orun_succ]
    exact oreInvB_step B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc ih

/-! ## §4 出口态 -/

/-- 接受出口（`inr 4`）：缓冲 ≤ `b`，且见证在形态 3 里。 -/
theorem oreInvB_exit_accepted (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    {c : OCfg (Qb ⊕ Fin 6) (Option Bool)} (hinv : oreInvB B A m b c)
    (h4 : c.cfg.state = (Sum.inr 4 : Qb ⊕ Fin 6)) :
    c.buf.length ≤ b ∧ ∃ (bs : List Bool) (t : ℕ), bs.length = m ∧
      c.cfg = homeAt (Sum.inr 4) bs ∧
      B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs [] := by
  obtain ⟨hbuf, h⟩ := hinv
  refine ⟨hbuf, ?_⟩
  rcases h with ⟨bs, t, i, hlen, hit, _, hstop, hsafe, heq⟩ | ⟨bs, j, k₁, hlen, hjk, heq, hshape, hend⟩
    | ⟨bs, t, hlen, heq, hbody⟩ | hstate
  · -- 形态 1：状态在 `inl` 半边
    have hcong := congrArg (fun x => x.cfg.state) heq
    rw [h4] at hcong
    simp [wrapOCfg, EnumLoop.wrapInl] at hcong
  · -- 形态 2：计数器段状态是 `inr qc`（`qc ≠ 4`）
    exfalso
    obtain ⟨qc, h4', _, hst⟩ := hshape j hjk
    have hcong := congrArg (fun x => x.cfg.state) heq
    rw [hst] at hcong
    rw [h4] at hcong
    exact h4' (Sum.inr.inj hcong).symm
  · exact ⟨bs, t, hlen, heq, hbody⟩
  · rw [h4] at hstate
    exact absurd hstate (by simp)

/-- 溢出出口（`inr 2`）：缓冲 ≤ `b`。 -/
theorem oreInvB_exit_overflow (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    {c : OCfg (Qb ⊕ Fin 6) (Option Bool)} (hinv : oreInvB B A m b c)
    (h2 : c.cfg.state = (Sum.inr 2 : Qb ⊕ Fin 6)) :
    c.buf.length ≤ b :=
  hinv.1

/-- 出口态（任一）⇒ 缓冲 ≤ `b`。 -/
theorem oreInvB_exit (B : OTM Qb (Option Bool)) (A : List Bool → Bool) (m b : ℕ)
    {c : OCfg (Qb ⊕ Fin 6) (Option Bool)} (hinv : oreInvB B A m b c)
    (hexit : c.cfg.state = (Sum.inr 4 : Qb ⊕ Fin 6) ∨
             c.cfg.state = (Sum.inr 2 : Qb ⊕ Fin 6)) :
    c.buf.length ≤ b :=
  hinv.1

/-! ## §5 填掉 `hloopB` -/

/-- **`hloopB`（无条件版）**：枚举段跑任意 `K` 步，缓冲恒 `≤ b`。

这就是 L41 里那个「枚举段缓冲 ≤ `Bb`」的前提，取 `Bb = b`（`CleanHaltsB_O` 的常数，**不加项**）。 -/
theorem hloopB_proof (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) (K : ℕ) :
    ((loopOTM B).orun A K
      (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
        OCfg (Qb ⊕ Fin 6) (Option Bool))).buf.length ≤ b :=
  (oreInvB_all B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc K).1

/-- **`hloopB` 的整段形**：`∀ K`，缓冲 ≤ `b`（`chainOTMRaw` 组装要的「这段所有时刻」）。 -/
theorem hloopB_all (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) :
    ∀ K, ((loopOTM B).orun A K
      (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
        OCfg (Qb ⊕ Fin 6) (Option Bool))).buf.length ≤ b :=
  fun K => hloopB_proof B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc K

/-- **出口处的缓冲账**：枚举段跑到接受出口（`inr 4`，空缓冲）时，

* 缓冲仍 `≤ b`；
* 且见证的候选 `bs` 在 `b` 步内被内层机拒绝。

这就是「`loopOTM` 找到了见证」那一步要的缓冲与见证联合形状（与 `oreInv` 的形态 3 同源）。 -/
theorem hloopB_reach_end (B : OTM Qb (Option Bool)) (hblank : B.blank = none)
    (hne : B.reject ≠ B.accept) (hsA : B.start ≠ B.accept) (hsR : B.start ≠ B.reject)
    (haskA : B.ask ≠ B.accept) (haskR : B.ask ≠ B.reject)
    (hwrA : ∀ g : Option Bool, B.wr B.accept g = none)
    (hwrR : ∀ g : Option Bool, B.wr B.reject g = none)
    (A : List Bool → Bool) (m b : ℕ) (hc : CleanHaltsB_O B A m b) {K : ℕ} {s : List Bool}
    (hK : (loopOTM B).orun A K
        (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
          OCfg (Qb ⊕ Fin 6) (Option Bool)) = ⟨homeAt (Sum.inr 4) s, []⟩) :
    ((loopOTM B).orun A K
      (⟨homeAt (Sum.inl B.start) (List.replicate m false), []⟩ :
        OCfg (Qb ⊕ Fin 6) (Option Bool))).buf.length ≤ b ∧
      ∃ (bs : List Bool) (t : ℕ), bs.length = m ∧
        s = bs ∧ B.orun A t (ohomeAt B.start bs []) = ohomeAt B.reject bs [] := by
  have hinv := oreInvB_all B hblank hne hsA hsR haskA haskR hwrA hwrR A m b hc K
  have h4 : ((⟨homeAt (Sum.inr 4) s, []⟩ : OCfg (Qb ⊕ Fin 6) (Option Bool))).cfg.state
      = (Sum.inr 4 : Qb ⊕ Fin 6) := EnumLoop.homeAt_state_self (Sum.inr 4) s
  obtain ⟨hbuf, bs, t, hlen, hcfg, hbody⟩ :=
    oreInvB_exit_accepted B A m b (by rw [hK] at hinv; exact hinv) h4
  refine ⟨?_, bs, t, hlen, (EnumLoop.homeAt_inj hcfg).2, hbody⟩
  rw [hK]
  exact hbuf

/-! ## §6 公理检查 -/

#print axioms oreInvB_zero
#print axioms oreInvB_step
#print axioms oreInvB_all
#print axioms oreInvB_exit_accepted
#print axioms hloopB_proof
#print axioms hloopB_reach_end

end EnumLoopBuf
end PvsNP
