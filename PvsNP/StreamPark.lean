import PvsNP.CoeffStream

/-!
# D24：流的停放 / 换道机 `parkTM` / `unparkTM`

`coeffTM` 读完一块后出口是

```
cfH 2 (hread :: hw^c ++ W) rest
```

——`rest`（未读流）还在**右带**读头处，而 `mulU` / `roundMove` / `reencodeTM` 都要求
右带恰为 `hw^m ++ [hz]`。单带机不能删格，所以本文件给的是**换道**：

* `parkTM`：读头逐格右移（不写、不改状态），左带自动「接住」流。
  入口 `cfH q L rest`，出口 `cfH q (rest.reverse ++ L) []`，步数 `|rest|`。
* `unparkTM`：镜像，读头逐格左移。
  入口 `cfH q (rest.reverse ++ L) []`，出口 `cfH q L (rest ++ [hz])`，步数 `|rest|`。
* `park_unpark_roundtrip`：两台接起来 = 恒等（只多一格尾空白），代价 `2|rest|`。
  这条同时**证死**了「停车顺带把工作块也搬到前面」：往返一次带面内容一格不差，
  只有读头位置变了（见 `parkTM_tapeBits` / `unparkTM_tapeBits`，`tapeBits` 逐字相等）。

## 为什么「搬回」在单带上不可能（`格数守恒`）

`tapeBits c = c.left.reverse ++ c.head :: c.right`（带上从左到右的全部格子）。
展开 `TM.move` 的四个分支可验：**一步之后 `tapeBits` 只在读头那格被改写，
外端最多多添一格空白 `hz`；既有格子之间的相对次序一格不动**。
所以任何 `run` 都不能把 `hw^c` 挪到 `rest` 的**前面**——只能放在它后面（左带）。
要把工作块送到右带而在流的另一侧，必须**复制**（`TranscodeU` 的 `trTM` 那套）：
每轮 `O(|rest|·|块|)` 步。也就是说：

| 路线 | 代价 | 状态 |
|---|---|---|
| (a) 每轮整体右移 / 复制 | `O(K·|rest|·c)` | 本文件只给换道原语，复制机未做 |
| (b) **把整条流一次性停到左带**，下游读左带流 | `O(|stream|)` 一次 | 本文件的 `parkTM` 就是这一步 |

铁律：零 sorry、零 admit；公理只许 `propext` / `Quot.sound` / `Classical.choice`。
-/

namespace PvsNP
namespace StreamPark

open PvsNP.HeadTM3
open PvsNP.CoeffStream

set_option maxHeartbeats 800000

/-! ## 1. `parkTM`：右行，把右带逐格推到左带 -/

/-- 停放机：逐格右移、原样回写、状态不变。`accept = reject = 1`，故状态 `≠ 1` 时永不停机。 -/
def parkTM : TM ℕ ΓH where
  start := 0
  accept := 1
  reject := 1
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q g => (q, g, Dir.right)

theorem parkTM_halted_iff (c : Cfg ℕ ΓH) : parkTM.halted c ↔ c.state = 1 := by
  simp [TM.halted, parkTM]

theorem parkTM_not_halted (q : ℕ) (hq : q ≠ 1) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ parkTM.halted (cfH q L (a :: R)) := by
  simp only [TM.halted, parkTM, cfH]
  rintro (h | h) <;> exact hq h

/-- 一步：读头那格原样推到左带最前，读头右移一格（右带空则读空白）。 -/
theorem parkTM_step (q : ℕ) (hq : q ≠ 1) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    parkTM.step (cfH q L (a :: R)) = cfH q (a :: L) R := by
  have hh := parkTM_not_halted q hq L a R
  rw [TM.step, if_neg hh]
  cases R with
  | nil => simp [parkTM, TM.move, cfH]
  | cons b R' => simp [parkTM, TM.move, cfH]

/-- **主定理**：`|cells|` 步把 `cells` 整段从左到右「翻」到左带前面。 -/
theorem parkTM_run_list (q : ℕ) (hq : q ≠ 1) :
    ∀ (cells : List ΓH) (L T : List ΓH),
      parkTM.run cells.length (cfH q L (cells ++ T)) = cfH q (cells.reverse ++ L) T
  | [], L, T => by simp [TM.run]
  | a :: as, L, T => by
    show parkTM.run (as.length + 1) (cfH q L (a :: (as ++ T)))
        = cfH q ((a :: as).reverse ++ L) T
    rw [TM.run, parkTM_step q hq]
    rw [parkTM_run_list q hq as (a :: L) T]
    simp

/-- 收尾版：右带全空。 -/
theorem parkTM_run (q : ℕ) (hq : q ≠ 1) (L rest : List ΓH) :
    parkTM.run rest.length (cfH q L rest) = cfH q (rest.reverse ++ L) [] := by
  simpa using parkTM_run_list q hq rest L []

/-- 跑满 `|rest|` 步也不停：`parkTM` 是纯位移，靠步数停、不靠停机判定。 -/
theorem parkTM_run_state : ∀ (n : ℕ) (c : Cfg ℕ ΓH),
    c.state ≠ 1 → (parkTM.run n c).state = c.state
  | 0, c, _ => rfl
  | n + 1, c, h => by
    rw [TM.run]
    have h' : (parkTM.step c).state = c.state := by
      obtain ⟨s, l, hd, r⟩ := c
      have hh : ¬ parkTM.halted ⟨s, l, hd, r⟩ := by
        simp only [TM.halted, parkTM]
        rintro (h1 | h1) <;> exact h h1
      rw [TM.step, if_neg hh]
      cases r with
      | nil => simp [parkTM, TM.move]
      | cons b r' => simp [parkTM, TM.move]
    rw [parkTM_run_state n (parkTM.step c) (by rw [h']; exact h), h']

/-- **noHalt**：`parkTM` 在状态 `≠ 1` 的入口上永远不停机。 -/
theorem parkTM_noHalt (n : ℕ) (c : Cfg ℕ ΓH) (h : c.state ≠ 1) :
    ¬ parkTM.halted (parkTM.run n c) := by
  have hs := parkTM_run_state n c h
  rw [parkTM_halted_iff, hs]
  exact h

/-- 带面不变（只多一格尾空白）：停放不重排任何格子。 -/
theorem parkTM_tapeBits (q : ℕ) (hq : q ≠ 1) (L rest : List ΓH) :
    tapeBits (parkTM.run rest.length (cfH q L rest)) = L.reverse ++ rest ++ [hz] := by
  rw [parkTM_run q hq, tapeBits_nil]
  simp

/-! ## 2. `unparkTM`：左行，把左带流搬回右带 -/

/-- 交还机：逐格左移、原样回写、状态不变。 -/
def unparkTM : TM ℕ ΓH where
  start := 0
  accept := 1
  reject := 1
  blank := hz
  inp := fun b => if b then ho else hz
  δ := fun q g => (q, g, Dir.left)

theorem unparkTM_halted_iff (c : Cfg ℕ ΓH) : unparkTM.halted c ↔ c.state = 1 := by
  simp [TM.halted, unparkTM]

theorem unparkTM_not_halted (q : ℕ) (hq : q ≠ 1) (L : List ΓH) (a : ΓH) (R : List ΓH) :
    ¬ unparkTM.halted (cfH q L (a :: R)) := by
  simp only [TM.halted, unparkTM, cfH]
  omega

/-- 一步（左带有货）：左带前一格上读头，原读头格推到右带最前。 -/
theorem unparkTM_step_cons (q : ℕ) (hq : q ≠ 1) (L' R : List ΓH) (b a : ΓH) :
    unparkTM.step (cfH q (b :: L') (a :: R)) = cfH q L' (b :: a :: R) := by
  have hh := unparkTM_not_halted q hq (b :: L') a R
  rw [TM.step, if_neg hh]
  cases R with
  | nil => simp [unparkTM, TM.move, cfH]
  | cons c R' => simp [unparkTM, TM.move, cfH]

/-- 一步（左带空）：读头读空白，原读头格推到右带最前。 -/
theorem unparkTM_step_nil (q : ℕ) (hq : q ≠ 1) (R : List ΓH) (a : ΓH) :
    unparkTM.step (cfH q [] (a :: R)) = cfH q [] (hz :: a :: R) := by
  have hh := unparkTM_not_halted q hq [] a R
  rw [TM.step, if_neg hh]
  cases R with
  | nil => simp [unparkTM, TM.move, cfH]
  | cons c R' => simp [unparkTM, TM.move, cfH]

/-- 主引理：左带 `S ++ L` 中的 `S`（近端在前）逐格搬回右带，右带得 `S.reverse ++ hd :: T`。 -/
theorem unpark_aux (q : ℕ) (hq : q ≠ 1) :
    ∀ (S L T : List ΓH) (hd : ΓH),
      unparkTM.run S.length (cfH q (S ++ L) (hd :: T))
        = cfH q L (S.reverse ++ hd :: T)
  | [], L, T, hd => by simp [TM.run]
  | a :: S', L, T, hd => by
    show unparkTM.run (S'.length + 1) (cfH q (a :: (S' ++ L)) (hd :: T))
        = cfH q L ((a :: S').reverse ++ hd :: T)
    rw [TM.run, unparkTM_step_cons q hq]
    rw [unpark_aux q hq S' L (hd :: T) a]
    simp

/-- **主定理**：`|rest|` 步把 `rest.reverse`（左带近端）搬回右带，右带 = `rest ++ [hz]`。 -/
theorem unparkTM_run (q : ℕ) (hq : q ≠ 1) (L rest : List ΓH) :
    unparkTM.run rest.length (cfH q (rest.reverse ++ L) []) = cfH q L (rest ++ [hz]) := by
  have h := unpark_aux q hq rest.reverse L [] hz
  rw [List.length_reverse] at h
  simpa [cfH, List.reverse_reverse] using h

/-- 带面不变（只多一格尾空白）：交还也不重排任何格子。 -/
theorem unparkTM_tapeBits (q : ℕ) (hq : q ≠ 1) (L rest : List ΓH) :
    tapeBits (unparkTM.run rest.length (cfH q (rest.reverse ++ L) []))
      = L.reverse ++ rest ++ [hz] := by
  rw [unparkTM_run q hq]
  cases rest with
  | nil => simp [tapeBits, cfH]
  | cons a as => simp [tapeBits, cfH]

theorem unparkTM_run_state : ∀ (n : ℕ) (c : Cfg ℕ ΓH),
    c.state ≠ 1 → (unparkTM.run n c).state = c.state
  | 0, c, _ => rfl
  | n + 1, c, h => by
    rw [TM.run]
    have h' : (unparkTM.step c).state = c.state := by
      obtain ⟨s, l, hd, r⟩ := c
      have hh : ¬ unparkTM.halted ⟨s, l, hd, r⟩ := by
        simp only [TM.halted, unparkTM]
        rintro (h1 | h1) <;> exact h h1
      rw [TM.step, if_neg hh]
      cases l with
      | nil => simp [unparkTM, TM.move]
      | cons b l' => simp [unparkTM, TM.move]
    rw [unparkTM_run_state n (unparkTM.step c) (by rw [h']; exact h), h']

theorem unparkTM_noHalt (n : ℕ) (c : Cfg ℕ ΓH) (h : c.state ≠ 1) :
    ¬ unparkTM.halted (unparkTM.run n c) := by
  have hs := unparkTM_run_state n c h
  rw [unparkTM_halted_iff, hs]
  exact h

/-! ## 3. 往返 / 接口口径 -/

/-- **往返恒等**：`park` 再 `unpark` 回到原样（只多一格尾空白），代价 `2|rest|`。
这条说明「停放」只移动读头、不重排格子：想在停放的同时把工作块也挪到流的另一边，
单带上做不到（只能复制）。 -/
theorem park_unpark_roundtrip (q : ℕ) (hq : q ≠ 1) (L rest : List ΓH) :
    unparkTM.run rest.length (parkTM.run rest.length (cfH q L rest))
      = cfH q L (rest ++ [hz]) := by
  rw [parkTM_run q hq, unparkTM_run q hq]

/-- 往返后带面两侧逐字相等（除了右端多一格 `hz`）：`tapeBits` 一格不少、次序不变。 -/
theorem park_unpark_tapeBits (q : ℕ) (hq : q ≠ 1) (L rest : List ΓH) :
    tapeBits (unparkTM.run rest.length (parkTM.run rest.length (cfH q L rest)))
      = L.reverse ++ rest ++ [hz] := by
  rw [park_unpark_roundtrip q hq]
  cases rest with
  | nil => simp [tapeBits, cfH]
  | cons a as => simp [tapeBits, cfH]

/-- **接口口径（左带流）**：`coeffTM` 出口直接接 `parkTM`（状态 `2` 不进 `1`，可接）。 -/
theorem park_after_coeff (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    parkTM.run rest.length
        (coeffTM.run (coeffTMSteps c) (cfH 0 W (List.replicate c ho ++ hz :: rest)))
      = cfH 2 (rest.reverse ++ hread :: (List.replicate c hw ++ W)) [] := by
  rw [coeffTM_run, parkTM_run 2 (by decide)]

/-- **精确缺口**：整体流水线需要 `cfH 2 (hread :: P') (hw^c ++ [hz])`（`reencode`/`mulU` 入口），
而 `parkTM` 只给 `cfH 2 (rest.reverse ++ 左带) []`——工作块被流压在左带**里侧**。
下面的定理说：把工作块再从流后面搬出来只有「左行穿过流」一条路（即 `unparkTM`），
于是流又回到右带。所以单带上的正解是**复制**（`O(|rest|·|块|)`）或**改下游读左带**。 -/
theorem park_then_shuttle_back (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    unparkTM.run rest.length
        (parkTM.run rest.length
          (coeffTM.run (coeffTMSteps c) (cfH 0 W (List.replicate c ho ++ hz :: rest))))
      = cfH 2 (hread :: (List.replicate c hw ++ W)) (rest ++ [hz]) := by
  rw [park_after_coeff, unparkTM_run 2 (by decide)]

/-- 交还后带面：正是 `coeffTM` 出口那条带（多一格尾空白）。 -/
theorem park_then_shuttle_tapeBits (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    tapeBits (unparkTM.run rest.length
        (parkTM.run rest.length
          (coeffTM.run (coeffTMSteps c) (cfH 0 W (List.replicate c ho ++ hz :: rest)))))
      = W.reverse ++ List.replicate c hw ++ hread :: rest ++ [hz] := by
  rw [park_then_shuttle_back]
  cases rest with
  | nil => simp [tapeBits, cfH]
  | cons a as => simp [tapeBits, cfH]

/-! ## 4. `decide` 小例：`rest` 长 0 / 1 / 2 -/

/-- `rest` 长 0：原地不动。 -/
theorem decide_park_len0 : parkTM.run 0 (cfH 0 [hread] []) = cfH 0 [hread] [] := by decide

/-- `rest` 长 1：一格翻到左带。 -/
theorem decide_park_len1 : parkTM.run 1 (cfH 0 [] [ho]) = cfH 0 [ho] [] := by decide

/-- `rest` 长 2：两格倒序翻到左带。 -/
theorem decide_park_len2 : parkTM.run 2 (cfH 0 [] [ho, hx]) = cfH 0 [hx, ho] [] := by decide

/-- 交还长 2：原序回右带，尾带一格空白。 -/
theorem decide_unpark_len2 :
    unparkTM.run 2 (cfH 0 [hx, ho] []) = cfH 0 [] [ho, hx, hz] := by decide

/-- 往返长 2：恒等（多尾空白）。 -/
theorem decide_roundtrip_len2 :
    unparkTM.run 2 (parkTM.run 2 (cfH 0 [] [ho, hx])) = cfH 0 [] [ho, hx, hz] := by decide

end StreamPark
end PvsNP
