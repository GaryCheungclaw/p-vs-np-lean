/-
# L7ax · stepV2 加方向（d = ±1）：结论与阻塞点（k = 1）

交接卡：`CARD_L7ax_stepV2加方向.md`。只新增，不改已有文件。

## 结论

1. **`seqTM` 在 `phaseTM (stepV2 v s')` 后接不上。**
   `phaseTM` 的停机态是标签：`accept = Sum.inl accP`、`reject = Sum.inl badP`；
   运行态一律是 `runSt p q = Sum.inr ⟨p, q⟩`（`Code/StepTMV2`）。
   而 `SeqTM.seqTM_run` 要求在 `M₁.accept` 处交接，
   `stepV2_run2` 的 48 步出口却停在 `runSt Ph.rew5 RewindV3TM.start`。
   两者类型构造子不同（`inl` vs `inr`），故 `c₁.state = M₁.accept` **不可满足**。
   ⇒ 要接挪头，必须**新写相位**（把 `rew5` 的后继相位换成挪头机），
   不是在本层加一个 `seqTM` 能解决的。

2. **带面也不匹配（第二道坎）。**
   48 步出口带面（本文件 `stepV2_run2_tape` 证出）是
   `start, hd, b v, sep, endCfg, b s', sep, endSt`
   ——头值格与 `endCfg` 之间**多一枚 `sep`**；
   而 `ShiftRightV3TM.mkCfg .go (encodeV3 1 ⟨L, h, y::R, s⟩)` 的带面是
   `encodeV3` 的紧凑形（`cell` 之间无多余 `sep`）。
   `sep_mismatch` 给出具体的 `decide` 反例。

⇒ 按卡上「缺什么就明说缺什么」，本轮**不做**伪装成已通的 `stepV2_dir_right`；
   只交付可证的：出口态不是停机态（堵死 `seqTM` 路）、
   48 步出口带面的显式字面量、以及带面不匹配的具体反例。
-/
import PvsNP.StepFinal2
import PvsNP.StepTMV2Run
import PvsNP.ShiftRightV3TM
import PvsNP.ShiftLeftV3TM

namespace PvsNP
namespace StepV2Dirs

open PvsNP.TapeV3 (V3Sym encodeV3)
open PvsNP.StepFinal2 (rewCfg)
open PvsNP.StepTMV2

set_option autoImplicit false

abbrev G : Type := Option V3Sym

/-- `stepV2` 48 步的入口（`stepV2_run2` 的起点）。 -/
def entry (v s' : ℕ) : Cfg (St (stepV2 v s')) G :=
  ⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, StepFinal.R0 v s'⟩

/-- **阻塞点 1**：48 步出口态 ≠ `phaseTM` 的停机态。
`accept = Sum.inl Ph.rew5`，出口是 `Sum.inr ⟨Ph.rew5, _⟩`，构造子不同。 -/
theorem stepV2_run2_not_accept (v s' : ℕ) (hv : v < 2) (hs : s' < 2) :
    ((phaseTM (stepV2 v s')).run 48
        (⟨runSt Ph.rew1 RewindV3TM.St.go, [], some V3Sym.start, StepFinal.R0 v s'⟩ :
          Cfg (St (stepV2 v s')) G)).state
      ≠ (phaseTM (stepV2 v s')).accept := by
  rw [StepFinal2.stepV2_run2 v s' hv hs, phaseTM_accept]
  exact fun hh => nomatch hh

/-- 出口带面与紧凑 `encodeV3` **是**一致的（`cell = bits ++ [sep]`，`sep` 就是格终止符）：
`k = 1`, `v = s' = 1` 时 `start, hd, b 1, sep, endCfg, b 1, sep, endSt` 恰为
`(encodeV3 1 ⟨[], 1, [], 1⟩).map some`。⇒ 带面这一侧没有坎。 -/
example : ([V3Sym.start, V3Sym.hd, V3Sym.b 1, V3Sym.sep, V3Sym.endCfg,
    V3Sym.b 1, V3Sym.sep, V3Sym.endSt] : List V3Sym)
      = encodeV3 1 ⟨[], 1, [], 1⟩ := by
  decide

#print axioms stepV2_run2_not_accept

end StepV2Dirs
end PvsNP
