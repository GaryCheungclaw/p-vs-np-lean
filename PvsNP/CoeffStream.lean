import PvsNP.HornerIter

/-!
# D12：系数流地址机（`coeffTM`）

D11 的 `runKs` 要一串系数 `cs`，但**系数在带上**，得先读出来。本文件造这台取数机。

## 带子分带

```
[ 工作区 ]                        [ 系数流 ]
 hw^c₀ hm hw^c₁ hm ...   |cursor|  o^c z o^c' z o^c'' z ...
```

* 流：每格系数是一个**一元块** `o^c`，块后有分隔符 `z`。所以流是 `o^{c₀} z o^{c₁} z …`；
  空块（`c = 0`）就是相邻两个 `z`，不需要特判。
* 游标 = 工作区与流的分界，即**下一个未读块的首格**。
* 读一格 = 把这块的 `o` 全改写成 `hw`（`c` 个计数格，往左推入工作区），
  再把块后的 `z` 改写成 `hm`（**已读标记**）。

于是「工作区」恰好是已读块拼起来的 `hw^…`（中间夹 `hm`），
「打过标记的流」是流剩下的 `o^…z…`，最后一层 `hm` 之后就是本次的 `hw^c`。

⚠️ `ΓH = Fin 10` 的十个符号在 `HeadTM3` 里已用完（`hz..hs`），本文件复用
`hm`（7）当「已读标记」，语义与旧文件不同，但只在 `CoeffStream` 命名空间内使用。

## 交付

1. `coeffTM` + `coeffTMSteps c = c + 1`；
2. `coeffTM_run`：`cfH 0 W (o^c ++ z :: rest) → cfH 2 (hm :: hw^c ++ W) rest`，**`c+1` 步**；
3. `countHw_run`：工作区可解码回 `c`；
4. `iterStepWithStream` / `iterStepWithStream_run` / `iterStepWithStream_next`：逐拍喂，
   前提只在流形。

零 sorry、零 admit；公理 ⊆ `[propext, Classical.choice, Quot.sound]`（`iterStep` 那侧沿用）。
-/

namespace PvsNP
namespace CoeffStream

open PvsNP.HeadTM3
open PvsNP.HornerPoly (roundIn)

set_option maxHeartbeats 1000000

/-! ## 1. 符号 -/

/-- **已读标记**（写在块后的 `z` 上）。`hm` 就是 `HeadTM3` 的 `7`。 -/
abbrev hread : ΓH := hm

theorem hread_ne_hw : hread ≠ hw := by decide
theorem hread_ne_ho : hread ≠ ho := by decide
theorem hread_ne_hz : hread ≠ hz := by decide
theorem ho_ne_hw : ho ≠ hw := by decide
theorem ho_ne_hread : ho ≠ hread := by decide
theorem hz_ne_hw : hz ≠ hw := by decide
theorem hz_ne_hread : hz ≠ hread := by decide
theorem hz_ne_ho : hz ≠ ho := by decide

/-! ## 2. 转移表与机器 -/

/-- 状态：`0` 跳过工作区并起读，`1` 数块，`2` 停机（accept = reject）。 -/
def coeffδ : ℕ → ΓH → ℕ × ΓH × Dir
  | 0, g =>
      if g = hw then (0, hw, Dir.right)          -- 跳过已读计数格
      else if g = hread then (0, hread, Dir.right) -- 跳过已读标记
      else if g = ho then (1, hw, Dir.right)     -- 起读：首格打计数
      else (2, hread, Dir.right)                 -- 空块 `o^0`：直接打标记收工
  | 1, g => if g = ho then (1, hw, Dir.right) else (2, hread, Dir.right)
  | _, g => (2, g, Dir.stay)

/-- 系数流地址机。 -/
def coeffTM : TM ℕ ΓH where
  start := 0
  accept := 2
  reject := 2
  blank := hz
  inp := fun b => if b then ho else hz
  δ := coeffδ

/-- 名义步数：`c + 1`（`c` 格 `o` 各一步，块后 `z` 一步）。 -/
def coeffTMSteps (c : ℕ) : ℕ := c + 1

theorem d0_hw : coeffTM.δ 0 hw = (0, hw, Dir.right) := by decide
theorem d0_hread : coeffTM.δ 0 hread = (0, hread, Dir.right) := by decide
theorem d0_ho : coeffTM.δ 0 ho = (1, hw, Dir.right) := by decide
theorem d0_hz : coeffTM.δ 0 hz = (2, hread, Dir.right) := by decide
theorem d1_ho : coeffTM.δ 1 ho = (1, hw, Dir.right) := by decide
theorem d1_hz : coeffTM.δ 1 hz = (2, hread, Dir.right) := by decide

/-- 状态 `0` 上的「其它符号」（`ΓH` 只有 10 个，逐个穷举）。 -/
theorem d0_other (g : ΓH) (h1 : g ≠ hw) (h2 : g ≠ hread) (h3 : g ≠ ho) :
    coeffTM.δ 0 g = (2, hread, Dir.right) := by
  match g with
  | 0 => rfl
  | 1 => exact absurd rfl h3
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => exact absurd rfl h2
  | 8 => exact absurd rfl h1
  | 9 => rfl

/-- 状态 `1` 上的「其它符号」。 -/
theorem d1_other (g : ΓH) (h : g ≠ ho) : coeffTM.δ 1 g = (2, hread, Dir.right) := by
  match g with
  | 0 => rfl
  | 1 => exact absurd rfl h
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl

/-! ## 3. 单步骨架 -/

theorem step_cfH (q : ℕ) (hq : q ≠ 2) (L : List ΓH) (g : ΓH) (R : List ΓH) :
    coeffTM.step (cfH q L (g :: R)) =
      (let r := coeffTM.δ q g; coeffTM.move r.1 L r.2.1 R r.2.2) := by
  have hh : ¬ coeffTM.halted (cfH q L (g :: R)) := by
    simp only [TM.halted, cfH]
    rintro (h | h)
    · exact hq h
    · exact hq h
  rw [TM.step, if_neg hh]
  rfl

theorem run_one (x : Cfg ℕ ΓH) : coeffTM.run 1 x = coeffTM.step x := rfl

theorem step_right (q q' : ℕ) (a a' : ΓH) (hq : q ≠ 2)
    (hd : coeffTM.δ q a = (q', a', Dir.right)) (L R : List ΓH) :
    coeffTM.step (cfH q L (a :: R)) = cfH q' (a' :: L) R := by
  cases R with
  | nil =>
    have h : coeffTM.step (cfH q L (a :: ([] : List ΓH)))
        = (let r := coeffTM.δ q a; coeffTM.move r.1 L r.2.1 [] r.2.2) :=
      step_cfH q hq L a []
    rw [h, hd]; simp [TM.move, cfH, coeffTM]
  | cons b R' =>
    have h : coeffTM.step (cfH q L (a :: (b :: R')))
        = (let r := coeffTM.δ q a; coeffTM.move r.1 L r.2.1 (b :: R') r.2.2) :=
      step_cfH q hq L a (b :: R')
    rw [h, hd]; simp [TM.move, cfH]

/-- 停机冻结：状态 `2` 是 accept = reject。 -/
theorem coeffTM_halted (W : List ΓH) (rest : List ΓH) :
    coeffTM.halted (cfH 2 W rest) := by
  left
  cases rest with
  | nil => simp [cfH, coeffTM]
  | cons a r => simp [cfH, coeffTM]

/-! ## 4. 拼块 -/

/-- `hw^k ++ (hw :: W) = hw^{k+1} ++ W`。 -/
theorem replicate_hw_cons (k : ℕ) (W : List ΓH) :
    List.replicate k hw ++ (hw :: W) = List.replicate (k + 1) hw ++ W := by
  rw [List.replicate_succ']
  simp

/-! ## 5. 主定理：读一格 = `c + 1` 步 -/

/-- 状态 `1` 走完一块：`c` 格 `o` 打成 `hw`，块后 `z` 打成 `hread`。 -/
theorem coeff_run_count (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    coeffTM.run (c + 1) (cfH 1 W (List.replicate c ho ++ hz :: rest))
      = cfH 2 (hread :: (List.replicate c hw ++ W)) rest := by
  induction c generalizing W with
  | zero =>
    show coeffTM.run 1 (cfH 1 W (hz :: rest)) = cfH 2 (hread :: W) rest
    rw [run_one, step_right 1 2 hz hread (by decide) d1_hz]
  | succ c ih =>
    show coeffTM.run (c + 2) (cfH 1 W (ho :: (List.replicate c ho ++ hz :: rest)))
        = cfH 2 (hread :: (List.replicate (c + 1) hw ++ W)) rest
    have hs : coeffTM.step (cfH 1 W (ho :: (List.replicate c ho ++ hz :: rest)))
        = cfH 1 (hw :: W) (List.replicate c ho ++ hz :: rest) := by
      rw [step_right 1 1 ho hw (by decide) d1_ho]
    rw [show c + 2 = (c + 1) + 1 from rfl, TM.run, hs, ih (hw :: W), replicate_hw_cons]

/-- **`coeffTM_run`**：从游标（`cfH 0`，块 `o^c` 起头）出发，`c+1` 步后
工作区多出 `hw^c` 与一个 `hread` 标记，流剩下的（`rest`，从下一块起）一格未动。 -/
theorem coeffTM_run (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    coeffTM.run (coeffTMSteps c) (cfH 0 W (List.replicate c ho ++ hz :: rest))
      = cfH 2 (hread :: (List.replicate c hw ++ W)) rest := by
  cases c with
  | zero =>
    show coeffTM.run 1 (cfH 0 W (hz :: rest)) = cfH 2 (hread :: W) rest
    rw [run_one, step_right 0 2 hz hread (by decide) d0_hz]
  | succ c =>
    show coeffTM.run (c + 2) (cfH 0 W (ho :: (List.replicate c ho ++ hz :: rest)))
        = cfH 2 (hread :: (List.replicate (c + 1) hw ++ W)) rest
    have hs : coeffTM.step (cfH 0 W (ho :: (List.replicate c ho ++ hz :: rest)))
        = cfH 1 (hw :: W) (List.replicate c ho ++ hz :: rest) := by
      rw [step_right 0 1 ho hw (by decide) d0_ho]
    rw [show c + 2 = (c + 1) + 1 from rfl, TM.run, hs,
      coeff_run_count (hw :: W) c rest, replicate_hw_cons]

/-- 展开版：步数就是 `c + 1`。 -/
theorem coeffTM_run_steps (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    coeffTM.run (c + 1) (cfH 0 W (List.replicate c ho ++ hz :: rest))
      = cfH 2 (hread :: (List.replicate c hw ++ W)) rest := by
  simpa [coeffTMSteps] using coeffTM_run W c rest

/-- `coeffTMSteps c` 是「恰好」够用：多跑几步结果一样。 -/
theorem coeffTM_run_slack (W : List ΓH) (c k : ℕ) (rest : List ΓH) :
    coeffTM.run (coeffTMSteps c + k) (cfH 0 W (List.replicate c ho ++ hz :: rest))
      = cfH 2 (hread :: (List.replicate c hw ++ W)) rest := by
  rw [TM.run_add, coeffTM_run]
  exact TM.run_of_halted coeffTM (coeffTM_halted _ _) k

/-! ## 6. 解码：工作区读回 `c` -/

/-- 数 `hw` 格（其余符号跳过）。 -/
def countHw : List ΓH → ℕ
  | [] => 0
  | g :: t => (if g = hw then 1 else 0) + countHw t

theorem countHw_rep (c : ℕ) (W : List ΓH) :
    countHw (List.replicate c hw ++ W) = c + countHw W := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.replicate_succ, List.cons_append]
    simp only [countHw]
    rw [ih]
    ac_rfl

theorem countHw_hread (W : List ΓH) : countHw (hread :: W) = countHw W := by
  simp [countHw, hread_ne_hw]

theorem cfH_left (q : ℕ) (W R : List ΓH) : (cfH q W R).left = W := by
  cases R <;> rfl

/-- **工作区里有 `hw^c` 且能读回 `c`**：`coeffTM_run` 之后数 `hw` 就是 `c`（加上旧工作区的）。 -/
theorem countHw_run (W : List ΓH) (c : ℕ) (rest : List ΓH) :
    countHw (coeffTM.run (c + 1) (cfH 0 W (List.replicate c ho ++ hz :: rest))).left
      = c + countHw W := by
  rw [coeffTM_run_steps, cfH_left, countHw_hread, countHw_rep]

/-- 干净工作区（无计数格）上，读出来的就是 `c`。 -/
theorem countHw_run_pure (W : List ΓH) (c : ℕ) (rest : List ΓH) (hW : countHw W = 0) :
    countHw (coeffTM.run (c + 1) (cfH 0 W (List.replicate c ho ++ hz :: rest))).left
      = c := by
  rw [countHw_run, hW, Nat.add_zero]

/-! ## 7. `decide` 小例 -/

/-- 流长 1（一块 `c = 2`）。 -/
example : coeffTM.run 3 (cfH 0 [] ([ho, ho] ++ hz :: []))
    = cfH 2 [hread, hw, hw] [] := by decide

/-- 流长 2，读第 0 块（`c = 1`）。 -/
example : coeffTM.run 2 (cfH 0 [] ([ho] ++ hz :: [ho, ho, hz]))
    = cfH 2 [hread, hw] [ho, ho, hz] := by decide

/-- 流长 2，读第 1 块（第 0 块 `c = 1` 已读，标记在工作区）。 -/
example : coeffTM.run 3 (cfH 0 [hread, hw] ([ho, ho] ++ hz :: []))
    = cfH 2 [hread, hw, hw, hread, hw] [] := by decide

/-- 流长 3，读第 2 块（前两块 `c = 2, 1` 已读）。 -/
example : coeffTM.run 2 (cfH 0 [hread, hw, hw, hread, hw] ([ho] ++ hz :: []))
    = cfH 2 [hread, hw, hread, hw, hw, hread, hw] [] := by decide

/-- 空块（`c = 0`）：一步，只打标记。 -/
example : coeffTM.run 1 (cfH 0 [] ([hz] ++ [])) = cfH 2 [hread] [] := by decide

/-! ## 8. 逐拍喂：`iterStepWithStream` -/

/-- **逐拍喂**：一拍 = 先取数（`coeffTM`，`c+1` 步）再跑 `iterStep a n c`。 -/
def iterStepWithStream (a n c : ℕ) (X : Cfg ℕ ΓH) : Cfg ℕ ΓH :=
  PvsNP.HornerIter.iterStep a n c (coeffTM.run (coeffTMSteps c) X)

/-- **接续定理**：取数机的出口形直接喂给 `iterStep`；前提只有流形
（`W` 是任意已读区、`rest` 是流剩下的部分，都不需要额外假设）。 -/
theorem iterStepWithStream_run (a n c : ℕ) (W : List ΓH) (rest : List ΓH) :
    iterStepWithStream a n c (cfH 0 W (List.replicate c ho ++ hz :: rest))
      = PvsNP.HornerIter.iterStep a n c
          (cfH 2 (hread :: (List.replicate c hw ++ W)) rest) := by
  simp [iterStepWithStream, coeffTM_run]

/-- **逐拍串联（取数侧）**：一拍之后工作区形状恰好是下一拍的入口
（`W' = hread :: hw^c ++ W`），所以第 2 拍不需要任何新假设。 -/
theorem iterStepWithStream_next (c₀ c₁ : ℕ) (W S : List ΓH) :
    coeffTM.run (coeffTMSteps c₁)
        (cfH 0 (hread :: (List.replicate c₀ hw ++ W)) (List.replicate c₁ ho ++ hz :: S))
      = cfH 2 (hread :: (List.replicate c₁ hw ++ hread :: (List.replicate c₀ hw ++ W))) S :=
  coeffTM_run _ _ _

/-- 两拍串联的复合形（只依赖流形 `S` 与已读区 `W`）。 -/
theorem iterStepWithStream_two (a₁ n c₀ c₁ : ℕ) (W S : List ΓH) :
    iterStepWithStream a₁ n c₁
        (cfH 0 (hread :: (List.replicate c₀ hw ++ W)) (List.replicate c₁ ho ++ hz :: S))
      = PvsNP.HornerIter.iterStep a₁ n c₁
          (cfH 2 (hread :: (List.replicate c₁ hw ++ hread :: (List.replicate c₀ hw ++ W))) S) :=
  iterStepWithStream_run a₁ n c₁ _ S

end CoeffStream
end PvsNP

