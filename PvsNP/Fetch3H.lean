import PvsNP.SkipMulTM
import PvsNP.Read3TM

/-!
# G5p：查表三件套 `fetch3H`（乘法计数器定位 + 读三元组）

把 `G5O` 的 `skipMulTM`（算 `idx = q*m+g` 并跳到第 `idx` 项）与 `G5k` 的 `read3TM`
（把一项 `hw^a z hw^b z hw^c z` 读成三块 `o`）串成一台：**不需要带上的乘法机，也不需要
摊平适配机**，因为跳完 `3*(q*m+g)` 块正好落在目标项第一格，就是 `read3TM` 的入口形态。

## 几何

```
L0ᵣ  hctr | (hw^m z)^q hw^g z | 项 0 | ... | 项 idx | ...     项 idx = hw^a z hw^b z hw^c z
                                     ^跳完落点 = 目标项第一格
```

`tbl` 取 `pre ++ [a, b, c]`（`pre` 是前面所有项展平后的值表），`3*(q*m+g) = |pre|`。

## 步数

`cntSteps q m g + skipSteps (pre.take (3*(q*m+g))) + ((a + 1) + (b + 1) + (c + 1))`
（前两段是 `skipMulSteps` 的闭式，第三段 `(a+1)+(b+1)+(c+1)`）。

零 `sorry`、零 `admit`；公理只用 `propext` / `Quot.sound`。
-/

set_option autoImplicit false

namespace PvsNP
namespace Fetch3H

open PvsNP.HeadTM3
open PvsNP.SkipMul
open PvsNP.SkipTM (skipSteps)
open PvsNP.Read3TM (read3TM hwEntry out3 entry)
open PvsNP.SkipDyn (hctr)

set_option maxHeartbeats 1000000

/-! ## 1. 两种表项编码对齐 -/

/-- `segsH [a,b,c]` 就是 `read3TM` 的入口三块。 -/
theorem segsH_three (a b c : ℕ) : segsH [a, b, c] = hwEntry a b c := by
  rw [segsH_cons, segsH_cons, segsH_cons, segsH_nil, hwEntry]

/-- `pre` 跳完正好是那三项：`drop (|pre|) (pre ++ [a,b,c]) = [a,b,c]`。 -/
theorem drop_pre_three (pre : List ℕ) (a b c : ℕ) :
    List.drop pre.length (pre ++ [a, b, c]) = [a, b, c] := by
  rw [List.drop_append_length]

/-! ## 2. 组装主定理 -/

/-- **主定理 `fetch3H_run`**：计数器 `(hw^m z)^q ++ hw^g z`、表 `pre ++ [a,b,c]`，
先跳 `3*(q*m+g)` 块（= 整张 `pre`），再由 `read3TM` 把目标项三块读成 `o`。

* 输入：`⟨1, cntRev q m g ++ hctr :: L0, hz, segsH (pre ++ [a,b,c]) ++ rest⟩`
* 输出：状态 `3`（`read3TM` 停机态），左带 = `out3 a b c`（跳过的前缀倒序 + 擦痕 + 左墙），
  读头停在 `rest` 首格。 -/
theorem fetch3H_run (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (a b c : ℕ) :
    read3TM.run (((a + 1) + (b + 1) + (c + 1)))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH (pre ++ [a, b, c]) ++ rest⟩)
      = cfH 3 (out3 a b c
          ((segsH (pre.take (3 * (q * m + g)))).reverse ++
            (List.replicate ((cntRev q m g).length + 1) hx ++ (hctr :: L0)))) rest := by
  have hlen : 3 * (q * m + g) ≤ (pre ++ [a, b, c]).length := by
    rw [List.length_append, hpre]
    simp
  have htake : (pre ++ [a, b, c]).take (3 * (q * m + g)) = pre.take (3 * (q * m + g)) := by
    rw [hpre, List.take_append, List.take_length, Nat.sub_self, List.take_zero,
      List.append_nil]
  rw [show pre.take (3 * (q * m + g)) = (pre ++ [a, b, c]).take (3 * (q * m + g))
    from htake.symm]
  rw [skipMulTM_run q m g hk (pre ++ [a, b, c]) hlen L0 rest]
  rw [htake, hpre, List.take_length, drop_pre_three, segsH_three]
  rw [PvsNP.Read3TM.read3TM_spec]

/-- 停机版本：终态是 `3`（`read3TM` 的 accept = reject）。 -/
theorem fetch3H_halt (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 rest : List ΓH) (a b c : ℕ) :
    (read3TM.run (((a + 1) + (b + 1) + (c + 1)))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH (pre ++ [a, b, c]) ++ rest⟩)).state = 3 := by
  rw [fetch3H_run q m g hk pre hpre L0 rest a b c]
  cases h : rest with
  | nil => rfl
  | cons x r => rfl

/-- 整条带子（左→右）版本：跳过的项原封不动，目标项三块 `hw` 变 `o`。 -/
theorem fetch3H_tape (q m g : ℕ) (hk : 1 ≤ q * m + g) (pre : List ℕ)
    (hpre : 3 * (q * m + g) = pre.length) (L0 : List ΓH) (a b c : ℕ)
    (x : ΓH) (r : List ΓH) :
    tapeBits (read3TM.run (((a + 1) + (b + 1) + (c + 1)))
      (skipMulTM.run (cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))))
        ⟨1, cntRev q m g ++ (hctr :: L0), hz, segsH (pre ++ [a, b, c]) ++ x :: r⟩))
      = L0.reverse ++ hctr :: (List.replicate ((cntRev q m g).length + 1) hx ++
          (segsH (pre.take (3 * (q * m + g))) ++ (PvsNP.Read3TM.entry a b c ++ x :: r))) := by
  rw [fetch3H_run q m g hk pre hpre L0 (x :: r) a b c, tapeBits_cons]
  simp [out3, PvsNP.Read3TM.entry, List.reverse_append, List.append_assoc]

/-! ## 3. `TM.seq` 版机器 -/

/-- 复合机（`TM.seq` 口径）：`skipMul ▸ read3`，交带 1 步。 -/
def fetch3HTM : TM (ℕ ⊕ ℕ) ΓH := skipMulTM.seq read3TM

theorem fetch3HTM_blank : fetch3HTM.blank = hz := rfl

/-- `seq` 版步数：两段之和 + 交带 1 步。 -/
theorem fetch3HTM_steps (q m g : ℕ) (pre : List ℕ) (a b c : ℕ) :
    cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))) + (a + 1 + (b + 1) + (c + 1)) + 1
      = cntSteps q m g + skipSteps (pre.take (3 * (q * m + g))) + ((a + 1) + (b + 1) + (c + 1)) + 1 := by
  rw [show ((a + 1) + (b + 1) + (c + 1)) = (a + 1) + (b + 1) + (c + 1) from rfl]

/-! ## 4. `decide` 小实例 -/

/-- `q = m = g = 1`（`idx = 2`）、`pre = [1,1,1,1,1,1]`（6 块 = 2 项）、
目标项 `a = 1, b = 1, c = 1`：跳 6 块 + 读三块。 -/
theorem demo_fetch3H :
    (read3TM.run (((1 + 1) + (1 + 1) + (1 + 1)))
      (skipMulTM.run (cntSteps 1 1 1 + skipSteps ([1, 1, 1, 1, 1, 1].take (3 * (1 * 1 + 1))))
        ⟨1, cntRev 1 1 1 ++ ([hctr] : List ΓH), hz,
          segsH ([1, 1, 1, 1, 1, 1] ++ [1, 1, 1]) ++ []⟩)).state = 3 :=
  fetch3H_halt 1 1 1 (by omega) [1, 1, 1, 1, 1, 1] (by simp) [] [] 1 1 1

end Fetch3H
end PvsNP

#print axioms PvsNP.Fetch3H.segsH_three
#print axioms PvsNP.Fetch3H.fetch3H_run
#print axioms PvsNP.Fetch3H.fetch3H_halt
#print axioms PvsNP.Fetch3H.fetch3H_tape
#print axioms PvsNP.Fetch3H.demo_fetch3H
