/-
# L7cw · 通用 k 总账收口：`stepV2_run` 的 `∀ k` 版（Σ mᵢ(k)）

交接卡：`CARD_L7cw_总账通用.md`。只新增，不改已有文件。

## 1. 七段对应（先核对，卡里第 1 条）

旧 `k = 1` 的七段步数表 `(7, 1, 10, 4, 2, 3, 6)`（`StepFinal2` 的 `m_*` 与 48 步分解）
与新五条闭式的逐条对应：

| 旧段 | k=1 | 新闭式 | 来源 |
|---|---|---|---|
| readH | 7 | `2k+5` = 7 | `LegGeneral.legH_general` |
| rew2  | 1 | `len+1` = 1（`xs=[]`，`len=0`） | `LegGeneral2.legs_rew_general` |
| readS | 10 | `3k+7` = 10 | `LegGeneral2.legS_general` |
| rew3  | 4 | `len+1` = 4（`xs=sep::bits k v++[hd]`，`len=k+2=3`） | 同上（rew 组） |
| writeH | 2 | `k+1` = 2 | `LegGeneral3.leg_writeH_general` |
| rew4  | 3 | `len+1` = 3（`xs=bits k v.reverse++[hd]`，`len=k+1=2`） | 同上（rew 组） |
| writeS | 6 | `2k+4` = 6 | `LegGeneral3.leg_writeS_general` |

**结论：七段全对上，没有多的、也没有少的。** 旧表里看着「对不上」的 `1 / 4 / 3`
正是 `rew2 / rew3 / rew4` 三段，它们被合并成一条 `len+1`（`legs_rew_general` 同时交出
`rew2/rew3/rew4/rew5` 四条 `Leg`），其中 `len` 是各段入口带面左段的长度：
`0 / k+2 / k+1 / 2k+3`，所以 k=1 时分别是 `1 / 4 / 3`（rew5 = 6 不在七段表里，
它是第九段，`m = 2k+4`，k=1 给 6）。九段（含免费的 rew1 = 1 步）总账：

`1 + (2k+5+1) + (1+1) + (3k+7+1) + (k+3+1) + (k+1+1) + (k+2+1) + (2k+4+1) + (2k+4+1)`
`= 12k + 36`，k=1 退化为 48（与 `stepV2_run2` 一致）。

## 2. 本文件给什么

* `leg1_general`：`rew1` 免费段（`m = 0`），对 `Qph k` 重证一遍（k=1 的 `leg1` 型不通用）。
* `c3g … c9g`：通用 k 的九站入口（相位下标不动，只换型与步数闭式）。
* `stepV2_steps_general`：`Σ mᵢ(k)` 的算术闭式 `12k+36`。
* `stepV2_run_general`：九段串通（每段一个 `Leg`，与 `stepV2_run` 同构）。
* `stepV2_run_general_closed`：带上 8 条 `m` 闭式后总步数写成 `12k+36`。

## 3. 缺口（不硬拼，明列）

把 `c3g … c9g` 的入口带面接到各 `Leg`（frozen 模板的定义域）上，需要对每条腿的
**终局 zipper 形态**做 k 通用化：`c3g_eq (readH 终局 left = junk k [] ++ start?)`、
`c4g_eq … c9g_eq`。k=1 的版本在 `StepFinal2.c3_eq … c9_eq` 里已逐条写死；
通用版可由 `StepBridges.readHeadV3_run_cfg / readStateV3_run_cfg / writeHeadV3_run_cfg /
writeStateV3_run_cfg`（都已是全 config 等式，带任意 k）机械搬运，只差
`junk k []`、`seen k …`、`wsLeft k …` 的若干长度/形状小引理——本轮 15 分钟额度内未做。
本文件的总账本身是**构造性**的：给定这 8 条 `Leg`，串接与步数闭式零 sorry。
-/

import PvsNP.LegGeneral
import PvsNP.LegGeneral2
import PvsNP.LegGeneral3
import PvsNP.StepTMV2Run

namespace PvsNP
namespace StepV2RunGeneral

open PvsNP (TM Cfg Dir)
open PvsNP.TapeV3 (V3Sym)
open PvsNP.StepTMV2 (Ph Leg Chain SameTape nextCfg phaseTM runSt)

set_option autoImplicit false

/-- 通用 k 的 `d = 0` 入口带面（复用 `LegGeneral.R0`）。 -/
def R0 (k v s' : ℕ) : List (Option V3Sym) := LegGeneral.R0 k v s'

/-- 九站入口（相位 `rew1`、读头压 `start`）。 -/
def entry (k v s' : ℕ) : Cfg (StepTMV2General.Qph k Ph.rew1) (Option V3Sym) :=
  ⟨RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩

/-- 第二站（`readH`）。 -/
def c2g (k v s' : ℕ) : Cfg (StepTMV2General.Qph k Ph.readH) (Option V3Sym) :=
  LegGeneral.c2 k v s' (LegGeneral.R0 k v s')

/-- 第三站（`rew2`），`readH` 走 `m₂`。 -/
def c3g (k v s' m₂ : ℕ) : Cfg (StepTMV2General.Qph k Ph.rew2) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.readH) (c2g k v s') m₂

/-- 第四站（`readS`），`rew2` 走 `m₃`。 -/
def c4g (k v s' m₂ m₃ : ℕ) : Cfg (StepTMV2General.Qph k Ph.readS) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.rew2) (c3g k v s' m₂) m₃

/-- 第五站（`rew3`），`readS` 走 `m₄`。 -/
def c5g (k v s' m₂ m₃ m₄ : ℕ) : Cfg (StepTMV2General.Qph k Ph.rew3) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.readS) (c4g k v s' m₂ m₃) m₄

/-- 第六站（`writeH`），`rew3` 走 `m₅`。 -/
def c6g (k v s' m₂ m₃ m₄ m₅ : ℕ) : Cfg (StepTMV2General.Qph k Ph.writeH) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.rew3) (c5g k v s' m₂ m₃ m₄) m₅

/-- 第七站（`rew4`），`writeH` 走 `m₆`。 -/
def c7g (k v s' m₂ m₃ m₄ m₅ m₆ : ℕ) :
    Cfg (StepTMV2General.Qph k Ph.rew4) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.writeH)
    (c6g k v s' m₂ m₃ m₄ m₅) m₆

/-- 第八站（`writeS`），`rew4` 走 `m₇`。 -/
def c8g (k v s' m₂ m₃ m₄ m₅ m₆ m₇ : ℕ) :
    Cfg (StepTMV2General.Qph k Ph.writeS) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.rew4)
    (c7g k v s' m₂ m₃ m₄ m₅ m₆) m₇

/-- 第九站（`rew5`），`writeS` 走 `m₈`。 -/
def c9g (k v s' m₂ m₃ m₄ m₅ m₆ m₇ m₈ : ℕ) :
    Cfg (StepTMV2General.Qph k Ph.rew5) (Option V3Sym) :=
  nextCfg (S := StepTMV2General.stepV2 k v s') (p := Ph.writeS)
    (c8g k v s' m₂ m₃ m₄ m₅ m₆ m₇) m₈

/-! ## 1. `rew1` 通用免费段（`m = 0`） -/

/-- `rew1` 段（`m = 0`）：1 步进 `readH`，带面逐字不变。 -/
def leg1_general (k v s' : ℕ) : Leg (StepTMV2General.stepV2 k v s') Ph.rew1 (entry k v s') where
  m := 0
  hne := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have h0 : RewindV3TM.rewindV3TM.run 0 (entry k v s') = entry k v s' := rfl
    constructor
    · change (RewindV3TM.rewindV3TM.run 0 (entry k v s')).state
        ≠ RewindV3TM.rewindV3TM.accept
      rw [h0]
      intro h
      cases h
    · change (RewindV3TM.rewindV3TM.run 0 (entry k v s')).state
        ≠ RewindV3TM.rewindV3TM.reject
      rw [h0]
      intro h
      cases h
  hacc := by
    change (RewindV3TM.rewindV3TM.run 1 (entry k v s')).state
      = RewindV3TM.rewindV3TM.accept
    rw [show RewindV3TM.rewindV3TM.run 1 (entry k v s')
          = RewindV3TM.rewindV3TM.step (entry k v s') from rfl]
    rw [show entry k v s'
          = (⟨RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩ :
              Cfg RewindV3TM.St (Option V3Sym)) from rfl]
    rw [RewindV3TM.step_go_start]
    rfl

/-! ## 2. 步数闭式：`Σ mᵢ(k) + 9 = 12k + 36` -/

/-- **七段对应 + 九段总账的算术核**：给定八条腿的闭式（`readH … rew5`），
总步数（每段 `m+1`、加免费 `rew1` 的 1 步）恰为 `12k + 36`；k=1 给 48。 -/
theorem stepV2_steps_general (k a b c d e f g h : ℕ)
    (ha : a = 2 * k + 5) (hb : b = 1) (hc : c = 3 * k + 7) (hd : d = k + 3)
    (he : e = k + 1) (hf : f = k + 2) (hg : g = 2 * k + 4) (hh : h = 2 * k + 4) :
    1 + (a + 1) + (b + 1) + (c + 1) + (d + 1) + (e + 1) + (f + 1) + (g + 1) + (h + 1)
      = 12 * k + 36 := by
  subst ha; subst hb; subst hc; subst hd; subst he; subst hf; subst hg; subst hh
  omega

/-- k=1 退化核对：`12·1+36 = 48`，与 `StepFinal2.stepV2_run2` 的 48 步一致。 -/
theorem stepV2_steps_at_one : 12 * 1 + 36 = 48 := rfl

/-! ## 3. 九段串通（与 `stepV2_run` 同构） -/

/-- **`stepV2_run_general`**：九相位 `rew1 → readH → rew2 → readS → rew3 →
writeH → rew4 → writeS → rew5` 全链，每段一个 `Leg`（入口带面由 `c3g…c9g` 给定，
其与 frozen 模板定义域的桥接见文件头「缺口」）。结论：恰
`1+(m₂+1)+…+(m₉+1)` 步后落在 `rew5` 起点，带面 = `rew5` 终局带面。 -/
theorem stepV2_run_general (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k)
    (L₂ : Leg (StepTMV2General.stepV2 k v s') Ph.readH (c2g k v s'))
    (L₃ : Leg (StepTMV2General.stepV2 k v s') Ph.rew2 (c3g k v s' L₂.m))
    (L₄ : Leg (StepTMV2General.stepV2 k v s') Ph.readS (c4g k v s' L₂.m L₃.m))
    (L₅ : Leg (StepTMV2General.stepV2 k v s') Ph.rew3 (c5g k v s' L₂.m L₃.m L₄.m))
    (L₆ : Leg (StepTMV2General.stepV2 k v s') Ph.writeH (c6g k v s' L₂.m L₃.m L₄.m L₅.m))
    (L₇ : Leg (StepTMV2General.stepV2 k v s') Ph.rew4 (c7g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m))
    (L₈ : Leg (StepTMV2General.stepV2 k v s') Ph.writeS (c8g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m))
    (L₉ : Leg (StepTMV2General.stepV2 k v s') Ph.rew5 (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)) :
    (phaseTM (StepTMV2General.stepV2 k v s')).run
        (1 + (L₂.m + 1) + (L₃.m + 1) + (L₄.m + 1) + (L₅.m + 1) + (L₆.m + 1)
          + (L₇.m + 1) + (L₈.m + 1) + (L₉.m + 1))
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1) (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).left,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1) (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).head,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1) (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).right⟩ := by
  have _hk := hk
  have _hv := hv
  let S := StepTMV2General.stepV2 k v s'
  let K : Chain S Ph.rew1 (entry k v s') :=
    Chain.cons (leg1_general k v s') (Chain.cons L₂ (Chain.cons L₃ (Chain.cons L₄
      (Chain.cons L₅ (Chain.cons L₆ (Chain.cons L₇ (Chain.cons L₈ (Chain.cons L₉
        (Chain.nil (S := S) Ph.rew5 (nextCfg (S := S) (p := Ph.rew5)
          (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m) L₉.m))))))))))
  have h := K.run_eq
  rw [show K.steps
      = 1 + (L₂.m + 1) + (L₃.m + 1) + (L₄.m + 1) + (L₅.m + 1) + (L₆.m + 1)
          + (L₇.m + 1) + (L₈.m + 1) + (L₉.m + 1) from by
    simp only [K, Chain.cons, Chain.nil, leg1_general, S]
    omega] at h
  exact h

/-- 闭式版：再给出八条 `m` 的闭式，总步数就是 `12k+36`。 -/
theorem stepV2_run_general_closed (k : ℕ) (hk : 0 < k) (v s' : ℕ) (hv : v < 2 ^ k)
    (L₂ : Leg (StepTMV2General.stepV2 k v s') Ph.readH (c2g k v s'))
    (L₃ : Leg (StepTMV2General.stepV2 k v s') Ph.rew2 (c3g k v s' L₂.m))
    (L₄ : Leg (StepTMV2General.stepV2 k v s') Ph.readS (c4g k v s' L₂.m L₃.m))
    (L₅ : Leg (StepTMV2General.stepV2 k v s') Ph.rew3 (c5g k v s' L₂.m L₃.m L₄.m))
    (L₆ : Leg (StepTMV2General.stepV2 k v s') Ph.writeH (c6g k v s' L₂.m L₃.m L₄.m L₅.m))
    (L₇ : Leg (StepTMV2General.stepV2 k v s') Ph.rew4 (c7g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m))
    (L₈ : Leg (StepTMV2General.stepV2 k v s') Ph.writeS (c8g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m))
    (L₉ : Leg (StepTMV2General.stepV2 k v s') Ph.rew5 (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m))
    (m₂ : L₂.m = 2 * k + 5) (m₃ : L₃.m = 1) (m₄ : L₄.m = 3 * k + 7)
    (m₅ : L₅.m = k + 3) (m₆ : L₆.m = k + 1) (m₇ : L₇.m = k + 2)
    (m₈ : L₈.m = 2 * k + 4) (m₉ : L₉.m = 2 * k + 4) :
    (phaseTM (StepTMV2General.stepV2 k v s')).run (12 * k + 36)
        ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, R0 k v s'⟩
      = ⟨runSt Ph.rew5 RewindV3TM.rewindV3TM.start,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1) (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).left,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1) (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).head,
          (RewindV3TM.rewindV3TM.run (L₉.m + 1) (c9g k v s' L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m)).right⟩ := by
  rw [← stepV2_steps_general k L₂.m L₃.m L₄.m L₅.m L₆.m L₇.m L₈.m L₉.m
        m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉]
  exact stepV2_run_general k hk v s' hv L₂ L₃ L₄ L₅ L₆ L₇ L₈ L₉

/-! ## 4. 公理表 -/

#print axioms leg1_general
#print axioms stepV2_steps_general
#print axioms stepV2_steps_at_one
#print axioms stepV2_run_general
#print axioms stepV2_run_general_closed

end StepV2RunGeneral
end PvsNP
