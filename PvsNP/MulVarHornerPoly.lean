import PvsNP.MulVarHornerTMOk

/-!
# L186 · 一般系数表 Horner：每轮用不同的 `c_k`

L177 的 `hornerTM b c K` 把**加数 `c` 固定**跑 `K` 轮。多项式
`((…((0*b+c₁)*b+c₂)…)*b+c_K)` 需要**每轮换一个系数**。

本文件造 `hornerPolyTM cs b`（`cs : List ℕ` = 系数表 `[c₁,…,c_K]`，`K = cs.length`）：

* 状态沿用 `HSt`（`running r inner`，`r` = 还剩几轮）；
* `δ` 在乘法相按**剩余轮数** `r` 查表：本轮系数 `c_k = cs.getD (cs.length - r) 0`
  （`k = cs.length - r` 就是当前下标，**不把整张表塞进状态空间**，只用下标 + `getD`）；
* 复制相 / 切换 / 终态与 `hornerTM` 逐字相同（与 `c` 无关）。

## 本文件交付（分层）

| 定理 | 内容 |
|---|---|
| `hornerPolyTM` | 一般系数表 Horner 单机 |
| `poly_delta_eq` | **换 `c` 桥（δ 层）**：`r` 相同、`c = cs.getD (cs.length - r) 0` 时，两机 `δ` 逐字一致 |
| `poly_step_eq` | **换 `c` 桥（step 层）**：同上前提下，两机 `step` 逐字一致（状态形状不变） |

判据：零 sorry / 零 admit。
-/

namespace PvsNP
namespace MulVarHornerPoly

open PvsNP.HeadTM3
open PvsNP.MulVarRound
open PvsNP.MulVarHornerTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 机械：系数表 Horner 单机 -/

/-- **`hornerPolyTM cs b`**：系数表 `cs = [c₁,…,c_K]`，`b` = 基数。
`start = running K mulEntry`（`K = cs.length`），`accept = running 0 (Sum.inr 0)`。

δ 的乘法相按剩余轮数 `r` 取 `c_k = cs.getD (cs.length - r) 0`；其余相与 `hornerTM` 相同、与 `c` 无关。 -/
def hornerPolyTM (cs : List ℕ) (b : ℕ) : TM HSt ΓH where
  start := HSt.running cs.length mulEntry
  accept := HSt.running 0 (Sum.inr 0)
  reject := HSt.bad
  blank := hz
  inp := fun x => PvsNP.TranscodeU.c2h (some x)
  δ := fun s g =>
    match s with
    | HSt.running r inner =>
        match inner with
        | Sum.inl ms =>
            let c := cs.getD (cs.length - r) 0
            if ms = (mulRound c).accept then
              (HSt.running r (Sum.inr 9), g, Dir.stay)
            else
              let t := (mulRound c).δ ms g
              (HSt.running r (Sum.inl t.1), t.2.1, t.2.2)
        | Sum.inr q =>
            if q = 0 then
              (if r ≤ 1 then HSt.running 0 (Sum.inr 0)
               else HSt.running (r - 1) mulEntry, g, Dir.stay)
            else
              let t := (PvsNP.MulVarHorner.dupT b).δ q g
              (HSt.running r (Sum.inr t.1), t.2.1, t.2.2)
    | HSt.bad => (HSt.bad, g, Dir.stay)

/-! ## 2. 换 `c` 桥（δ 层）：`r` 相同 + 系数对齐 ⇒ `δ` 逐字一致 -/

/-- **`poly_delta_eq`（核心桥）**：在状态 `running r inner` 上，若 `c = cs.getD (cs.length - r) 0`
（即本轮该用的系数），则 `hornerPolyTM cs b` 与 `hornerTM b c K'` 的 `δ` **逐字相同**。

这就是「换 `c` 不改状态形状」的 δ 层版本：换系数只改查表结果，状态的相结构（`Sum.inl`/`Sum.inr`、
`r`）原样保留。注意对任意 `K'` 都成立（`hornerTM` 的 `δ` 不依赖 `K`）。 -/
theorem poly_delta_eq (cs : List ℕ) (b K' r : ℕ) (inner : (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ)
    (c : ℕ) (hc : c = cs.getD (cs.length - r) 0) (g : ΓH) :
    (hornerPolyTM cs b).δ (HSt.running r inner) g =
      (hornerTM b c K').δ (HSt.running r inner) g := by
  subst hc
  cases inner with
  | inl ms =>
      cases ms with
      | inl n => simp only [hornerPolyTM, hornerTM]
      | inr x => cases x with
        | inl s => simp only [hornerPolyTM, hornerTM]
        | inr n => simp only [hornerPolyTM, hornerTM]
  | inr q => cases q with
    | zero => simp only [hornerPolyTM, hornerTM]
    | succ q => simp only [hornerPolyTM, hornerTM]

/-- **`move_eq`**：两机 `move` 只差 `blank`（都 `hz`），逐字相同（对任意 `d`）。 -/
theorem move_eq (cs : List ℕ) (b c K' : ℕ) (s : HSt)
    (l : List ΓH) (a : ΓH) (R : List ΓH) (d : Dir) :
    (hornerPolyTM cs b).move s l a R d = (hornerTM b c K').move s l a R d := by
  cases d <;> cases l <;> cases R <;> rfl

/-! ## 3. 换 `c` 桥（step 层）：`halted` 一致 + `δ` 一致 ⇒ `step` 一致 -/

/-- **`poly_step_eq`（核心桥，step 层）**：状态 `running r inner` 上，`c = cs.getD (cs.length - r) 0`
时，两机 `step` 逐字相同。证明：`halted` 只依赖 `accept/reject`（两机相同）与状态（相同），
未停机分支 `move` 只依赖 `blank`（两机都 `hz`）+ `δ`（`poly_delta_eq`）。 -/
theorem poly_step_eq (cs : List ℕ) (b K' r : ℕ) (inner : (ℕ ⊕ (SepSt ⊕ ℕ)) ⊕ ℕ)
    (c : ℕ) (hc : c = cs.getD (cs.length - r) 0)
    (l : List ΓH) (g : ΓH) (R : List ΓH) :
    (hornerPolyTM cs b).step ⟨HSt.running r inner, l, g, R⟩ =
      (hornerTM b c K').step ⟨HSt.running r inner, l, g, R⟩ := by
  have hhalt : (hornerPolyTM cs b).halted ⟨HSt.running r inner, l, g, R⟩
      = (hornerTM b c K').halted ⟨HSt.running r inner, l, g, R⟩ := by
    simp only [TM.halted, hornerPolyTM, hornerTM]
  have hδ := poly_delta_eq cs b K' r inner c hc g
  simp only [TM.step, hhalt]
  split
  · rfl
  · change (hornerPolyTM cs b).move ((hornerPolyTM cs b).δ (HSt.running r inner) g).1 l
        ((hornerPolyTM cs b).δ (HSt.running r inner) g).2.1 R
        ((hornerPolyTM cs b).δ (HSt.running r inner) g).2.2
      = (hornerTM b c K').move ((hornerTM b c K').δ (HSt.running r inner) g).1 l
        ((hornerTM b c K').δ (HSt.running r inner) g).2.1 R
        ((hornerTM b c K').δ (HSt.running r inner) g).2.2
    rw [hδ]
    exact move_eq cs b c K' _ l _ R _

end MulVarHornerPoly
end PvsNP
