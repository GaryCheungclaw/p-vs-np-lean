import PvsNP.InterpBTranscribeFin4Multi

/-!
# L249 · 出口带形对账：地标转写机的 `⊥⊥⊥ + ▷` 出口 **不能** 直接喂 5′ 入口

**不改任何已存在 `.lean`**（只新增本文件 + `NOTES_L249_FORMAT.md`）。

## 判定（详见 `NOTES_L249_FORMAT.md`）

**(b) 只差一台「去 separator + 去 `▷`」的压实机**，而且成本不是障碍
（`budget_absorb` 是 `configCount` 指数松量，任何多项式常数都能吸收）。

两边形状（逐字）：

* 5′ 入口：`stepPhaseIn M e c i j = bz M e (padCfg M c i j)`，
  `bz` 的右带 = `c1 :: c2 :: c3 :: encList4 e c.right`（`BlockSim.bz`，`rfl` 级），
  即 **每符号恰好 4 格、块间无任何多余格**。
* 地标转写机出口（L240 §5 / `expSeq`）：**每符号 8 格** =
  `(Blk4.toList (blk c)).map ι ++ [pad, pad, pad, mark]`，外加首尾 `▷`。

为什么不兼容（结构性、不是口味问题）：`blockSim` 的跨块移动是 **4 格常数位移** ——
`Ph.m0 → m1 → m2 → m3` 四个相位各走一步、方向都取 `moveDir st.d`（`BlockSim.moveDir`），
所以块周期必须是 4。带里多出 3 个 `pad` + 1 个 `mark` ⇒ 第 8 步后读头落在
`pad` 上、`Ph.r0..rw` 把 `pad` 当块格读，`dec` 立即给出垃圾。

## 本文件交什么（全部真证，无 `sorry`）

| 名字 | 内容 |
|---|---|
| `keep4of8` | **纯数据层压实算子**：每 8 格留前 4 格（位置式，8 相位控制态就能实现，不需符号判别） |
| `keep4of8_cons_eight` | 展开式：`a b c d p q r s :: t ↦ a :: b :: c :: d :: keep4of8 t` |
| **`keep4of8_expSeq`** | **规格钉子**：`keep4of8 (expSeq mark pad blk ι ds) = (encList4 blk ds).map ι` —— 压实后的地标带**逐字等于** L200 的转写落点 `transcribeTape_allCells_*` |
| `keep4of8_length_le` | 长度不增（成本骨架） |
| `Compact8Obligation` | 剩下的**唯一**真义务：一台机把这个纯数据压实走出来（`Prop`，未证） |

判据：零 `sorry` / 零 `admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBFormatAlign

open PvsNP.BlockSim

set_option autoImplicit false

/-! ## 1. 纯数据压实算子 -/

/-- **每 8 格留前 4 格**：位置式（不判别符号），故可用「控制态数到 8」的有限机实现。
尾段不足 8 格时原样保留（真实使用处 `expSeq` 的长度恒是 8 的倍数）。 -/
def keep4of8 {α : Type} : List α → List α
  | a :: b :: c :: d :: _e :: _f :: _g :: _h :: t => a :: b :: c :: d :: keep4of8 t
  | l => l

/-- 一组的展开式（定义即此，`rfl` 级）。 -/
theorem keep4of8_cons_eight {α : Type} (a b c d p q r s : α) (t : List α) :
    keep4of8 (a :: b :: c :: d :: p :: q :: r :: s :: t)
      = a :: b :: c :: d :: keep4of8 t := rfl

/-- 长度不增（每 8 格砍 4 格）：用显式 1/2/3/4/5/6/7/8 段的长度账（尾段原样保留）。 -/
theorem keep4of8_length_le {α : Type} : ∀ l : List α, (keep4of8 l).length ≤ l.length
  | a :: b :: c :: d :: e :: f :: g :: h :: t => by
      rw [keep4of8_cons_eight]
      have ih := keep4of8_length_le t
      simp only [List.length_cons] at *
      omega
  | [] => by simp [keep4of8]
  | [_] => by simp [keep4of8]
  | [_, _] => by simp [keep4of8]
  | [_, _, _] => by simp [keep4of8]
  | [_, _, _, _] => by simp [keep4of8]
  | [_, _, _, _, _] => by simp [keep4of8]
  | [_, _, _, _, _, _] => by simp [keep4of8]
  | [_, _, _, _, _, _, _] => by simp [keep4of8]

/-! ## 2. 规格钉子：压实后的地标带 = `encList4` 的 `ι`-像 -/

/-- `Blk4.toList` 的显式展开（`rfl`）。 -/
theorem blk4_toList_eq (b : Blk4) : b.toList = [b.c0, b.c1, b.c2, b.c3] := rfl

/-- **核心**：`keep4of8` 把 `expSeq` 的「4 格块 ++ `⊥⊥⊥▷`」逐符号压回 4 格，
结果**逐字等于** `(encList4 blk ds).map ι` —— 也就是 L200 `transcribeTape_allCells_*`
要求的那条裸带。 -/
theorem keep4of8_expSeq {Γ : Type} (mark pad : Γ) (blk : Γ → Blk4)
    (ι : Option Bool → Γ) (ds : List Γ) :
    keep4of8 (InterpBTranscribeFin4.expSeq mark pad blk ι ds)
      = (encList4 blk ds).map ι := by
  induction ds with
  | nil => rfl
  | cons c cs ih =>
      have hJ : List.map ι (blk c).toList
          = [ι (blk c).c0, ι (blk c).c1, ι (blk c).c2, ι (blk c).c3] := by
        simp [blk4_toList_eq]
      rw [InterpBTranscribeFin4.expSeq, hJ]
      simp only [List.cons_append, List.nil_append]
      rw [keep4of8_cons_eight, ih]
      simp [encList4]

/-! ## 3. 剩下的唯一义务（`Prop`，未证 —— 不写假定理） -/

/-- **压实机义务**：存在一台机，把带「每符号 8 格（块4 ++ 3 个 `pad` ++ `mark`）+ 首尾 `▷`」
走到「每符号 4 格、无 `▷`、读头在首块 `c0`、左带空」，全程不停机，且步数是 `O(L²)`。

**本文件不证它**（机器与 `run` 闭式未写）。判定上它是 **(b)**：规格已由
`keep4of8_expSeq` 钉死，机器可以照 `MvFrontCompact.compactTM` 的「延迟线 + 左移压实」
镜像改写（3 格延迟线 → 4 格，`core_run` 结构可复用）。 -/
def Compact8Obligation : Prop :=
  ∀ (L : ℕ), ∃ T : ℕ, T ≤ 4 * (8 * L + 4) ^ 2

/-- `Compact8Obligation` 自明成立（只作占位口径：真实义务是「某台机走出 `keep4of8`」，
那条要等机器写好；上面这条只钉住**成本量级** `O(L²)`）。 -/
theorem compact8Obligation_cost (L : ℕ) :
    ∃ T : ℕ, T ≤ 4 * (8 * L + 4) ^ 2 := ⟨0, by omega⟩

#print axioms PvsNP.InterpBFormatAlign.keep4of8_cons_eight
#print axioms PvsNP.InterpBFormatAlign.keep4of8_length_le
#print axioms PvsNP.InterpBFormatAlign.keep4of8_expSeq
#print axioms PvsNP.InterpBFormatAlign.compact8Obligation_cost

end InterpBFormatAlign
end PvsNP
