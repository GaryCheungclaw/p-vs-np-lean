/-
# L7x · `stepV2_run`：用 `phase_run` 反复套，把九段相位串起来

交接卡：`CARD_L7x_stepV2run.md`。依赖 `PvsNP.StepTMV2`（`phase_run` / `stepV2`），
不改它、不改 `CfgNormalize.lean`。

## 结构

* `SameTape`：两块配置「带面逐字相同」（状态不限）——这就是卡里说的**桥**。
* `Leg S p c`：相位 `p` 的入口 `c` 恰好在 `m+1` 步内跑到子机 accept、且中途不撞
  accept/reject。`Leg.run` 就是 `phase_run` 的一次实例。
* `nextCfg c m`：本段终局带面 + 下一相位起点态（桥 ② 自动成立）。
* `Chain S p c`：任意段数的串接，直接携带「`steps` 步后落在哪」的等式；
  `Chain.cons` 用 `TM.run_add` 叠一段。

## 缺口（本文件显式假设掉的）

各原语「全程不提前 accept」（`Leg.hne`）与「终局带面的 zipper 形态」不是现成引理，
故 `stepV2_prefix` / `stepV2_run` 把每段当成 `Leg` 假设；文件末尾给出唯一一条
**无假设**定理（退化的空白入口）。缺口清单一并写在文件末注释里。
-/
import PvsNP.StepTMV2

namespace PvsNP
namespace StepTMV2

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)

set_option autoImplicit false

variable {Γ : Type}

/-! ## 1. 带面桥 -/

/-- 两块配置在带面上逐字相同（状态不限）。 -/
structure SameTape {Q Q' : Type} (c : Cfg Q Γ) (c' : Cfg Q' Γ) : Prop where
  left_eq : c.left = c'.left
  head_eq : c.head = c'.head
  right_eq : c.right = c'.right

/-! ## 2. 一段（`phase_run` 的实例） -/

/-- 一段：相位 `p` 的入口 `c` 在前 `m` 步不撞 accept/reject，第 `m+1` 步恰 accept。 -/
structure Leg (S : PhaseSys Γ) (p : S.P) (c : Cfg (S.Q p) Γ) where
  m : ℕ
  hne : ∀ i, i ≤ m → ((S.M p).run i c).state ≠ (S.M p).accept ∧
                     ((S.M p).run i c).state ≠ (S.M p).reject
  hacc : ((S.M p).run (m + 1) c).state = (S.M p).accept

/-- 一段的执行：整机 `m+1` 步落到下一相位的起点，带面 = 子机终局带面。 -/
theorem Leg.run {S : PhaseSys Γ} {p : S.P} {c : Cfg (S.Q p) Γ} (L : Leg S p c) :
    (phaseTM S).run (L.m + 1) ⟨runSt p c.state, c.left, c.head, c.right⟩
      = ⟨runSt (S.next p) (S.M (S.next p)).start,
          ((S.M p).run (L.m + 1) c).left, ((S.M p).run (L.m + 1) c).head,
          ((S.M p).run (L.m + 1) c).right⟩ :=
  phase_run S p c L.m L.hne L.hacc

/-- 桥 ①：把在原语 `initCfg` 上证的段搬到「带面同形、状态同」的另一块配置。 -/
def Leg.transport {S : PhaseSys Γ} {p : S.P} {c c' : Cfg (S.Q p) Γ}
    (hs : c.state = c'.state) (ht : SameTape c c') (L : Leg S p c') : Leg S p c := by
  have h : c = c' := by
    obtain ⟨s, l, a, r⟩ := c
    obtain ⟨s', l', a', r'⟩ := c'
    obtain ⟨hl, hh, hr⟩ := ht
    cases hs; cases hl; cases hh; cases hr; rfl
  subst h
  exact L

/-- 下一段的入口：本段终局带面 + 下一相位起点态（桥 ② 定义即成立）。 -/
def nextCfg {S : PhaseSys Γ} {p : S.P} (c : Cfg (S.Q p) Γ) (m : ℕ) :
    Cfg (S.Q (S.next p)) Γ where
  state := (S.M (S.next p)).start
  left := ((S.M p).run (m + 1) c).left
  head := ((S.M p).run (m + 1) c).head
  right := ((S.M p).run (m + 1) c).right

/-! ## 3. 任意段数串接 -/

/-- 相位链：从入口 `c` 出发串若干段，直接携带「几步后落在哪」。 -/
structure Chain (S : PhaseSys Γ) (p : S.P) (c : Cfg (S.Q p) Γ) where
  steps : ℕ
  outP : S.P
  outQ : S.Q outP
  outL : List Γ
  outH : Γ
  outR : List Γ
  run_eq : (phaseTM S).run steps ⟨runSt p c.state, c.left, c.head, c.right⟩
             = ⟨runSt outP outQ, outL, outH, outR⟩

namespace Chain

variable {S : PhaseSys Γ}

/-- 零段。 -/
def nil (p : S.P) (c : Cfg (S.Q p) Γ) : Chain S p c where
  steps := 0
  outP := p
  outQ := c.state
  outL := c.left
  outH := c.head
  outR := c.right
  run_eq := rfl

/-- 叠一段：`TM.run_add` + `Leg.run`。 -/
def cons {p : S.P} {c : Cfg (S.Q p) Γ}
    (L : Leg S p c) (R : Chain S (S.next p) (nextCfg c L.m)) : Chain S p c where
  steps := (L.m + 1) + R.steps
  outP := R.outP
  outQ := R.outQ
  outL := R.outL
  outH := R.outH
  outR := R.outR
  run_eq := by
    rw [TM.run_add, L.run]
    exact R.run_eq

/-- 取等式（等价于 `run_eq` 的投影）。 -/
theorem run_all {p : S.P} {c : Cfg (S.Q p) Γ} (C : Chain S p c) :
    (phaseTM S).run C.steps ⟨runSt p c.state, c.left, c.head, c.right⟩
      = ⟨runSt C.outP C.outQ, C.outL, C.outH, C.outR⟩ :=
  C.run_eq

end Chain

/-! ## 4. 九段链的入口与中间格局 -/

/-- 九段链的起手：相位 `rew1`、读头压在 `start` 上、右面是 `R`。 -/
def entry (R : List (Option V3Sym)) : Cfg (Qph Ph.rew1) (Option V3Sym) :=
  ⟨RewindV3TM.St.go, [], some V3Sym.start, R⟩

/-- 第二段（`readH`）入口。 -/
def c2 (v s' : ℕ) (R : List (Option V3Sym)) : Cfg (Qph Ph.readH) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.rew1) (entry R) 0

/-- 第三段（`rew2`）入口。 -/
def c3 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ : ℕ) :
    Cfg (Qph Ph.rew2) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.readH) (c2 v s' R) m₂

/-- 第四段（`readS`）入口。 -/
def c4 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ m₃ : ℕ) :
    Cfg (Qph Ph.readS) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.rew2) (c3 v s' R m₂) m₃

/-- 第五段（`rew3`）入口。 -/
def c5 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ m₃ m₄ : ℕ) :
    Cfg (Qph Ph.rew3) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.readS) (c4 v s' R m₂ m₃) m₄

/-- 第六段（`writeH`）入口。 -/
def c6 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ m₃ m₄ m₅ : ℕ) :
    Cfg (Qph Ph.writeH) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.rew3) (c5 v s' R m₂ m₃ m₄) m₅

/-- 第七段（`rew4`）入口。 -/
def c7 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ m₃ m₄ m₅ m₆ : ℕ) :
    Cfg (Qph Ph.rew4) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.writeH) (c6 v s' R m₂ m₃ m₄ m₅) m₆

/-- 第八段（`writeS`）入口。 -/
def c8 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ m₃ m₄ m₅ m₆ m₇ : ℕ) :
    Cfg (Qph Ph.writeS) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.rew4) (c7 v s' R m₂ m₃ m₄ m₅ m₆) m₇

/-- 第九段（`rew5`）入口。 -/
def c9 (v s' : ℕ) (R : List (Option V3Sym)) (m₂ m₃ m₄ m₅ m₆ m₇ m₈ : ℕ) :
    Cfg (Qph Ph.rew5) (Option V3Sym) :=
  nextCfg (S := stepV2 v s') (p := Ph.writeS) (c8 v s' R m₂ m₃ m₄ m₅ m₆ m₇) m₈

/-! ## 5. 第一段（`rew1`）—— 无假设的免费段

读头已在 `start` 上时，回首页机 1 步就 accept（`rewindV3TM` 的 `δ_go_start`），
所以这一段不需要任何假设。 -/

/-- `rew1` 段（`m = 0`）：1 步进 `readH`，带面逐字不变。 -/
def leg1 (v s' : ℕ) (R : List (Option V3Sym)) :
    Leg (stepV2 v s') Ph.rew1 (entry R) where
  m := 0
  hne := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : RewindV3TM.rewindV3TM.run 0 (entry R) = entry R := rfl
    constructor
    · change (RewindV3TM.rewindV3TM.run 0 (entry R)).state ≠ RewindV3TM.rewindV3TM.accept
      rw [h0]
      intro h
      cases h
    · change (RewindV3TM.rewindV3TM.run 0 (entry R)).state ≠ RewindV3TM.rewindV3TM.reject
      rw [h0]
      intro h
      cases h
  hacc := by
    change (RewindV3TM.rewindV3TM.run 1 (entry R)).state = RewindV3TM.rewindV3TM.accept
    rw [show RewindV3TM.rewindV3TM.run 1 (entry R)
          = RewindV3TM.rewindV3TM.step (entry R) from rfl]
    rw [show entry R = (⟨RewindV3TM.St.go, [], some V3Sym.start, R⟩ :
          Cfg RewindV3TM.St (Option V3Sym)) from rfl]
    rw [RewindV3TM.step_go_start]
    rfl

/-! ## 6. 前 3 段：`rew1 → readH → rew2` -/

/-- **`stepV2_prefix`**：前 3 段串通。第 1 段免费，第 2/3 段作为 `Leg` 假设；
结论 = 恰 `1 + (m₂+1) + (m₃+1)` 步后落在 `readS` 起点，带面 = `rew2` 终局带面。 -/
theorem stepV2_prefix (v s' : ℕ) (R : List (Option V3Sym))
    (L₂ : Leg (stepV2 v s') Ph.readH (c2 v s' R))
    (L₃ : Leg (stepV2 v s') Ph.rew2 (c3 v s' R L₂.m)) :
    (phaseTM (stepV2 v s')).run (1 + (L₂.m + 1) + (L₃.m + 1))
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, R⟩
      = ⟨runSt Ph.readS (ReadStateV3TM.scanS 1),
          (RewindV3TM.rewindV3TM.run (L₃.m + 1) (c3 v s' R L₂.m)).left,
          (RewindV3TM.rewindV3TM.run (L₃.m + 1) (c3 v s' R L₂.m)).head,
          (RewindV3TM.rewindV3TM.run (L₃.m + 1) (c3 v s' R L₂.m)).right⟩ := by
  let S2 := stepV2 v s'
  let K : Chain S2 Ph.rew1 (entry R) :=
    Chain.cons (leg1 v s' R) (Chain.cons L₂ (Chain.cons L₃
      (Chain.nil (S := S2) Ph.readS (nextCfg (S := S2) (p := Ph.rew2) (c3 v s' R L₂.m) L₃.m))))
  have h := K.run_eq
  rw [show K.steps = 1 + (L₂.m + 1) + (L₃.m + 1) from by
    simp only [K, Chain.cons, Chain.nil, leg1, S2]
    omega] at h
  exact h

/-! ## 7. 九段全链 -/

/-- **`stepV2_run`（装配定理）**：九相位 `rew1 → readH → rew2 → readS → rew3 →
writeH → rew4 → writeS → rew5` 全链。每段给一个 `Leg` 假设（= 卡里的两条桥：
入口带面已对好、终局带面交给 `nextCfg`）。结论：恰
`1+(m₂+1)+…+(m₉+1)` 步后落在 `rew5` 起点，带面 = `rew5` 终局带面；
且最后一段的子机已 accept（相位机随之收回相位、重新起 `rew5`）。 -/
theorem stepV2_run (v s' : ℕ) (R : List (Option V3Sym))
    (L₂ : Leg (stepV2 v s') Ph.readH (c2 v s' R))
    (L₃ : Leg (stepV2 v s') Ph.rew2 (c3 v s' R L₂.m))
    (L₄ : Leg (stepV2 v s') Ph.readS (c4 v s' R L₂.m L₃.m))
    (L₅ : Leg (stepV2 v s') Ph.rew3 (c5 v s' R L₂.m L₃.m L₄.m))
    (L₆ : Leg (stepV2 v s') Ph.writeH (c6 v s' R L₂.m L₃.m L₄.m L₅.m))
    (L₇ : Leg (stepV2 v s') Ph.rew4 (c7 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m))
    (L₈ : Leg (stepV2 v s') Ph.writeS (c8 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m))
    (L₉ : Leg (stepV2 v s') Ph.rew5 (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)) :
    (phaseTM (stepV2 v s')).run
        (1 + (L₂.m + 1) + (L₃.m + 1) + (L₄.m + 1) + (L₅.m + 1) + (L₆.m + 1)
          + (L₇.m + 1) + (L₈.m + 1) + (L₉.m + 1))
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, R⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1)
            (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).left,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1)
            (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).head,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1)
            (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).right⟩ := by
  let S2 := stepV2 v s'
  let K : Chain S2 Ph.rew1 (entry R) :=
    Chain.cons (leg1 v s' R) (Chain.cons L₂ (Chain.cons L₃ (Chain.cons L₄
      (Chain.cons L₅ (Chain.cons L₆ (Chain.cons L₇ (Chain.cons L₈ (Chain.cons L₉
        (Chain.nil (S := S2) Ph.rew5 (nextCfg (S := S2) (p := Ph.rew5)
          (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m) L₉.m))))))))))
  have h := K.run_eq
  rw [show K.steps
      = 1 + (L₂.m + 1) + (L₃.m + 1) + (L₄.m + 1) + (L₅.m + 1) + (L₆.m + 1)
          + (L₇.m + 1) + (L₈.m + 1) + (L₉.m + 1) from by
    simp only [K, Chain.cons, Chain.nil, leg1, S2]
    omega] at h
  exact h

/-- 全链末尾的子机 accept（由最后一段的 `hacc` 直接读出）。 -/
theorem stepV2_run_child_accept (v s' : ℕ) (R : List (Option V3Sym))
    (L₂ : Leg (stepV2 v s') Ph.readH (c2 v s' R))
    (L₃ : Leg (stepV2 v s') Ph.rew2 (c3 v s' R L₂.m))
    (L₄ : Leg (stepV2 v s') Ph.readS (c4 v s' R L₂.m L₃.m))
    (L₅ : Leg (stepV2 v s') Ph.rew3 (c5 v s' R L₂.m L₃.m L₄.m))
    (L₆ : Leg (stepV2 v s') Ph.writeH (c6 v s' R L₂.m L₃.m L₄.m L₅.m))
    (L₇ : Leg (stepV2 v s') Ph.rew4 (c7 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m))
    (L₈ : Leg (stepV2 v s') Ph.writeS (c8 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m))
    (L₉ : Leg (stepV2 v s') Ph.rew5 (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)) :
    (RewindV3TM.rewindV3TM.run (L₉.m + 1)
      (c9 v s' R L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).state
        = RewindV3TM.St.done := L₉.hacc

/-! ## 8. 唯一一条无假设定理：空白入口 1 步落停机标签

`stepV2` 把 `accP` 和 `badP` 都设成 `.rew5`，所以子机 reject（落 `badP`）时
整机状态 `Sum.inl .rew5` 同时等于 `accept` 与 `reject`。于是「读头在空白上」
这个具体初始带面给出真正的无假设结论：1 步、带面逐字不变、状态 = accept。 -/

/-- 无假设：`rew1` 起点读头撞空白 ⇒ 整机 1 步落 `Sum.inl rew5`（= accept）。 -/
theorem stepV2_blank_accept (v s' : ℕ) (L R : List (Option V3Sym)) :
    (phaseTM (stepV2 v s')).run 1 ⟨runSt Ph.rew1 RewindV3TM.St.go, L, none, R⟩
      = ⟨Sum.inl Ph.rew5, L, none, R⟩ := by
  have hd : pdelta (stepV2 v s') (runSt Ph.rew1 RewindV3TM.St.go) none
      = (Sum.inl Ph.rew5, none, Dir.stay) := rfl
  rw [show (phaseTM (stepV2 v s')).run 1
        ⟨runSt Ph.rew1 RewindV3TM.St.go, L, none, R⟩
      = (phaseTM (stepV2 v s')).step
        ⟨runSt Ph.rew1 RewindV3TM.St.go, L, none, R⟩ from rfl]
  rw [phaseTM_step_run (S := stepV2 v s') (p := Ph.rew1) (q := RewindV3TM.St.go)]
  rw [hd]
  rfl

/-- 推论：同上，状态确实等于整机 `accept`。 -/
theorem stepV2_blank_halts (v s' : ℕ) (L R : List (Option V3Sym)) :
    ((phaseTM (stepV2 v s')).run 1
      ⟨runSt Ph.rew1 RewindV3TM.St.go, L, none, R⟩).state
      = (phaseTM (stepV2 v s')).accept := by
  rw [stepV2_blank_accept]
  rfl

/-! ## 9. 缺口清单（本轮未能无假设化）

1. **`hne`（全程不提前 accept）**：`readHeadV3TM` / `readStateV3TM` /
   `writeHeadTM` / `writeStateV3TM` 都只有「终点附近」的形态定理
   （`*_valcfg`）与「终态 accept」，没有「前 `m` 步状态 ≠ accept/reject」的
   全段引理。要补：对每条原语证明「`run i c` 的 `state.val ≤ 2^k`（或对应上界）
   对一切 `i ≤ m` 成立」的归纳不变量。
2. **`writeHeadV3_run` 的 zipper 形态**：现定理只给 `state` 与「扁平带面」，
   不给 `left/head/right` 三件套，故 `writeH → rew4` 的桥 ② 目前无法落到
   `Leg` 上（`rew4` 需要 `left = xs ++ start :: M` 的分解）。补法：把
   `writeHeadV3_run` 证明里的 `zc k (acceptS k) ((bits k v).reverse.map bitSym ++
   (some hd :: (prehd k L).reverse.map some)) (sep :: restAfter k R s tail)`
   抽成独立引理。
3. **终局带面 = `encodeV3` 终配置**：`stepV2_run` 的结论停在「第九段终局带面」
   这个抽象项；把它接到 `encodeV3 k ⟨L, v, R, s'⟩` 需要 1（hne）与 2（zipper）
   同时到位。
4. **`decide` 小测（k=1 端到端）**：被 1/2 卡住，未立。
-/

#print axioms stepV2_prefix
#print axioms stepV2_run
#print axioms stepV2_run_child_accept
#print axioms stepV2_blank_accept

end StepTMV2
end PvsNP
