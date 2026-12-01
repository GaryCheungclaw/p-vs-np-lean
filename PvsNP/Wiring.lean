import PvsNP.SliceGapCert
import PvsNP.CertEnumTM
import PvsNP.CertVerifyTM
import PvsNP.AcceptBridge
import PvsNP.PhaseSpace
import PvsNP.PhaseSpaceFix
import PvsNP.UniversalSpaceSim
import PvsNP.UnivSimTM
import PvsNP.CertSearchAssemble
import PvsNP.TapeDecoder
import PvsNP.RelativizationBarrier
import PvsNP.AlgMachineSep
import PvsNP.AlgMachineSep2
import PvsNP.BarrierSingle

/-!
# 接线（Wiring）：把今天新增的零件放在同一个 import 面里

目的**只有一个**：证明这些模块**能共存**（没有命名冲突、没有重复定义、没有互相污染的公理）。
它不产生新数学，也不替代任何零件自己的 gate。

## 今天的零件

| 模块 | 作用 |
|---|---|
| `SliceGapCert` | 空间账 `certPeak_le_pow` + `InlineCertSearch` 规格 |
| `CertEnumTM` | 求值机 + 证书枚举机 |
| `CertVerifyTM` | 内联应答机（精确 `↔` 规格）|
| `AcceptBridge` | `acceptsInSpace ↔ run` 语义桥 |
| `PhaseSpace` | 两相空间的真界 + `max` 的否证 |
| `PhaseSpaceFix` | 加法记账 `enumPeakAdd` |
| `UniversalSpaceSim` / `UnivSimTM` | 模拟机 + 编译 |
| `CertSearchAssemble` | **组合器写不出来的机检证明** |
| `TapeDecoder` | 从带子读编码（固定 3 状态机器）|
| `RelativizationBarrier` | `SliceGapFor codeOracle2 ⇒ ∃ A, P^A = NP^A` |
| `AlgMachineSep` / `AlgMachineSep2` | 机器命题 vs `Sharp` 的分离 |
| `BarrierSingle` | 单层自然证明头条 |

⚠️ 这些是**零件**：多数还没有下游消费者（详见 `RELATIVIZATION.md` §八）。
-/

namespace PvsNP.Wiring

example : ∃ D, ∀ n : ℕ, certPeak Polynomial.X 1 n ≤ n ^ D + D :=
  certPeak_le_pow Polynomial.X 1

example : ∀ (w : List Bool), CertVerifyTM.certVerify w = true ↔
    ∃ (s : SpaceDecider) (z : List Bool) (S : ℕ),
      w = codeQuery s z S ∧ acceptsInSpace s.M z S = true :=
  CertVerifyTM.certVerify_spec

example : SliceGapFor codeOracle2 → ∃ A : List Bool → Bool, OracleP A = OracleNP A :=
  exists_collapse_of_sliceGap

example : ∀ (C : Natural.Property), BridgeOpen.ConstructiveWeak C →
    ∀ (c n : ℕ), 1 ≤ n → BarrierInf.LargeAt C c n →
    ∀ (F : Natural.BoolSeq), F ∈ Natural.PPoly → F n ∉ C n →
    (∀ c' : ℕ, Natural.SecureAgainstSmallDag C c' 1) → False :=
  fun C hcon c n hn hnL F hF hnU hsec =>
    BarrierSingle.natural_barrier_single C hcon c n hn hnL F hF hnU hsec

end PvsNP.Wiring
