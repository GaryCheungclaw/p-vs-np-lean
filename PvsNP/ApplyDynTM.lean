import PvsNP.ApplyTMSafe

/-!
# D2b 写符号 + 挪头标（动态）：`applyDynTM`

`applyTM (W g' d)` 的缺点：目标符号 `g'` 是**机器参数**，机器随目标变。这里把它搬进
**控制状态**：`scanR/scanS/scanL g` 三个入口态（分别对应 `right/stay/left`），写相
`wr g d c` 自带目标值 `g`，于是 `applyDynTM W` 一台固定机器即可处理任意目标符号。

主规格照抄 `applyTM_right/stay/left`，只把 `g'` 换成状态里的 `g`；证明走**状态嵌入**
`emb`：`applyTM W g d` 的配置经 `emb` 嵌入后，与 `applyDynTM W` 的 `run` 逐位对齐
（`run_emb`）。安全引理同样由 `applyTM_safe_*` 沿 `run_emb` 搬运。

零 sorry、零 admit；公理只用 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace ApplyDyn

open PvsNP.HeadTM3
open PvsNP.ApplyTM

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. 状态与转移表 -/

/-- 状态：`halt`；三个入口态 `scanR/scanS/scanL g`（目标值 `g` 在状态里）；
写相 `wr g d c`（目标 `g`、方向 `d`、剩 `c` 位）；左行 `seekL c`；回墙 `home`。 -/
inductive StD : Type where
  | halt
  | scanR (g : ℕ)
  | scanS (g : ℕ)
  | scanL (g : ℕ)
  | wr (g : ℕ) (d : Dir) (c : ℕ)
  | seekL (c : ℕ)
  | home
  deriving DecidableEq

/-- 转移表。 -/
def bδ (W : ℕ) : StD → ΓH → StD × ΓH × Dir
  | .halt, g => (.halt, g, Dir.stay)
  | .scanR g, γ =>
      if γ = hhd then (.wr g Dir.right (W - 1), hz, Dir.right) else (.scanR g, γ, Dir.right)
  | .scanS g, γ =>
      if γ = hhd then (.wr g Dir.stay (W - 1), hhd, Dir.right) else (.scanS g, γ, Dir.right)
  | .scanL g, γ =>
      if γ = hhd then (.wr g Dir.left (W - 1), hz, Dir.right) else (.scanL g, γ, Dir.right)
  | .wr g d c, γ =>
      if c = 0 then
        (match d with
         | Dir.right => (.home, hhd, Dir.right)
         | Dir.stay => (.home, γ, Dir.stay)
         | Dir.left => (.seekL (2 * W), γ, Dir.stay))
      else (.wr g d (c - 1), wsym W g c, Dir.right)
  | .seekL c, γ => if c = 0 then (.home, hhd, Dir.left) else (.seekL (c - 1), γ, Dir.left)
  | .home, γ => if γ = hs then (.halt, hs, Dir.stay) else (.home, γ, Dir.left)

/-- 写符号 + 挪头标机（固定；目标值与方向都在控制状态里）。 -/
def applyDynTM (W : ℕ) : TM StD ΓH where
  start := .scanR 0
  accept := .halt
  reject := .halt
  blank := hz
  inp := inpB
  δ := bδ W

theorem applyDynTM_blank (W : ℕ) : (applyDynTM W).blank = hz := rfl

theorem applyDynTM_accept (W : ℕ) : (applyDynTM W).accept = StD.halt := rfl

/-! ## 2. 状态嵌入 -/

/-- `applyTM W g d` 的状态嵌入 `applyDynTM W`：`scan ↦ scan* g`、`wr c ↦ wr g d c`。 -/
def emb (d : Dir) (g : ℕ) : St → StD
  | St.halt => StD.halt
  | St.scan =>
      (match d with
       | Dir.right => StD.scanR g
       | Dir.stay => StD.scanS g
       | Dir.left => StD.scanL g)
  | St.wr c => StD.wr g d c
  | St.seekL c => StD.seekL c
  | St.home => StD.home

/-- 配置嵌入。 -/
def embCfg (d : Dir) (g : ℕ) (c : Cfg St ΓH) : Cfg StD ΓH :=
  ⟨emb d g c.state, c.left, c.head, c.right⟩

theorem emb_halt {d : Dir} {g : ℕ} {s : St} : emb d g s = StD.halt ↔ s = St.halt := by
  cases s with
  | halt => simp [emb]
  | scan => cases d <;> simp [emb]
  | wr c => simp [emb]
  | seekL c => simp [emb]
  | home => simp [emb]

/-! ## 3. 单步对齐 -/

/-- 转移表对齐（投影形式）：`aδ` 的输出经 `emb` 就是 `bδ` 的输出。 -/
theorem bδ_emb (W g : ℕ) (d : Dir) (s : St) (γ : ΓH) :
    bδ W (emb d g s) γ
      = (emb d g (aδ W g d s γ).1, (aδ W g d s γ).2.1, (aδ W g d s γ).2.2) := by
  cases s with
  | halt => simp [aδ, bδ, emb]
  | scan =>
    cases d with
    | right => by_cases hh : γ = hhd <;> simp [aδ, bδ, emb, aph, hh]
    | stay => by_cases hh : γ = hhd <;> simp [aδ, bδ, emb, aph, hh]
    | left => by_cases hh : γ = hhd <;> simp [aδ, bδ, emb, aph, hh]
  | wr c =>
    cases d with
    | right => by_cases hc : c = 0 <;> simp [aδ, bδ, emb, hc]
    | stay => by_cases hc : c = 0 <;> simp [aδ, bδ, emb, hc]
    | left => by_cases hc : c = 0 <;> simp [aδ, bδ, emb, hc]
  | seekL c => by_cases hc : c = 0 <;> simp [aδ, bδ, emb, hc]
  | home => by_cases hh : γ = hs <;> simp [aδ, bδ, emb, hh]

/-- 转移表对齐（三元组形式）。 -/
theorem bδ_emb' (W g : ℕ) (d : Dir) (s : St) (γ : ΓH) (s' : St) (γ' : ΓH) (m : Dir)
    (h : aδ W g d s γ = (s', γ', m)) :
    bδ W (emb d g s) γ = (emb d g s', γ', m) := by
  rw [bδ_emb, h]

/-- 移动对齐：`move` 只改状态，嵌入与 `move` 交换。 -/
theorem embCfg_move (W g : ℕ) (d : Dir) (s : St) (l : List ΓH) (a : ΓH) (r : List ΓH)
    (m : Dir) :
    embCfg d g ((applyTM W g d).move s l a r m) = (applyDynTM W).move (emb d g s) l a r m := by
  cases m with
  | stay => rfl
  | left => cases l <;> rfl
  | right => cases r <;> rfl

/-- 停机判定对齐。 -/
theorem halted_emb (W g : ℕ) (d : Dir) (c : Cfg St ΓH) :
    (applyDynTM W).halted (embCfg d g c) ↔ (applyTM W g d).halted c := by
  unfold TM.halted
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (emb_halt.mp h)
    · exact Or.inr (emb_halt.mp h)
  · intro h
    rcases h with h | h
    · exact Or.inl (by simp only [embCfg]; rw [h]; rfl)
    · exact Or.inr (by simp only [embCfg]; rw [h]; rfl)

/-- 单步对齐。 -/
theorem step_emb (W g : ℕ) (d : Dir) (c : Cfg St ΓH) :
    embCfg d g ((applyTM W g d).step c) = (applyDynTM W).step (embCfg d g c) := by
  by_cases h : (applyTM W g d).halted c
  · rw [TM.step_of_halted (applyTM W g d) h,
      TM.step_of_halted (applyDynTM W) ((halted_emb W g d c).mpr h)]
  · have h2 : ¬ (applyDynTM W).halted (embCfg d g c) :=
      fun hh => h ((halted_emb W g d c).mp hh)
    obtain ⟨s', γ', m, hδ⟩ :
        ∃ (s' : St) (γ' : ΓH) (m : Dir), aδ W g d c.state c.head = (s', γ', m) :=
      ⟨_, _, _, rfl⟩
    have hδv : (applyTM W g d).δ c.state c.head = (s', γ', m) := hδ
    have hbd : (applyDynTM W).δ (embCfg d g c).state (embCfg d g c).head
        = (emb d g s', γ', m) :=
      bδ_emb' W g d c.state c.head s' γ' m hδ
    unfold TM.step
    rw [if_neg h, if_neg h2, hδv, hbd]
    exact embCfg_move W g d s' c.left γ' c.right m

/-- **运行对齐**：`applyDynTM` 的 `n` 步 = `applyTM` 的 `n` 步经 `emb` 嵌入。 -/
theorem run_emb (W g : ℕ) (d : Dir) (n : ℕ) (c : Cfg St ΓH) :
    (applyDynTM W).run n (embCfg d g c) = embCfg d g ((applyTM W g d).run n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    show (applyDynTM W).run n ((applyDynTM W).step (embCfg d g c))
      = embCfg d g ((applyTM W g d).run n ((applyTM W g d).step c))
    rw [← step_emb]
    exact ih ((applyTM W g d).step c)

/-- `right` 入口的 `run_emb`（左端就是 `scanR g` 配置）。 -/
theorem run_emb_scanR (W g n : ℕ) (L1 : List ΓH) (h0 : ΓH) (R : List ΓH) :
    (applyDynTM W).run n ⟨StD.scanR g, L1, h0, R⟩
      = embCfg Dir.right g ((applyTM W g Dir.right).run n ⟨St.scan, L1, h0, R⟩) :=
  run_emb W g Dir.right n ⟨St.scan, L1, h0, R⟩

/-- `stay` 入口的 `run_emb`。 -/
theorem run_emb_scanS (W g n : ℕ) (L1 : List ΓH) (h0 : ΓH) (R : List ΓH) :
    (applyDynTM W).run n ⟨StD.scanS g, L1, h0, R⟩
      = embCfg Dir.stay g ((applyTM W g Dir.stay).run n ⟨St.scan, L1, h0, R⟩) :=
  run_emb W g Dir.stay n ⟨St.scan, L1, h0, R⟩

/-- `left` 入口的 `run_emb`。 -/
theorem run_emb_scanL (W g n : ℕ) (L1 : List ΓH) (h0 : ΓH) (R : List ΓH) :
    (applyDynTM W).run n ⟨StD.scanL g, L1, h0, R⟩
      = embCfg Dir.left g ((applyTM W g Dir.left).run n ⟨St.scan, L1, h0, R⟩) :=
  run_emb W g Dir.left n ⟨St.scan, L1, h0, R⟩

/-! ## 4. 主规格（三方向，陈述照抄 `applyTM_*`，`g'` 换成状态里的 `g`） -/

/-- `dir = right`：写新值到当前格、头标移到**右邻格**首符号、回 `hs`。步数 `2·|cellsL| + 2W + 5`。 -/
theorem applyDyn_right (W g v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g + 3 ≤ W) (hv : v + 2 ≤ W) :
    (applyDynTM W).run (2 * (cellsOf W vsL).length + 2 * W + 5)
      ⟨StD.scanR g, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨StD.halt, L1, hs,
        cellsOf W vsL ++ cell W g ++ headcell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  rw [run_emb_scanR, applyTM_right W g v u vsL vsR L1 rest hW hWg hv]
  rfl

/-- `dir = stay`：写新值、占位改成头标（位置不动）、回 `hs`。步数 `2·|cellsL| + 2W + 4`。 -/
theorem applyDyn_stay (W g v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g + 3 ≤ W) (hv : v + 2 ≤ W) :
    (applyDynTM W).run (2 * (cellsOf W vsL).length + 2 * W + 4)
      ⟨StD.scanS g, L1, hs,
        cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨StD.halt, L1, hs,
        cellsOf W vsL ++ headcell W g ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩ := by
  rw [run_emb_scanS, applyTM_stay W g v u vsL vsR L1 rest hW hWg hv]
  rfl

/-- `dir = left`：写新值到当前格、头标移到**左邻格**首符号、回 `hs`。步数 `2·|cellsL| + 2W + 4`。
（要求头格左边还有格：`vsL' ≠ []`。） -/
theorem applyDyn_left (W g v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    (applyDynTM W).run (2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4)
      ⟨StD.scanL g, L1, hs,
        cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩
      = ⟨StD.halt, L1, hs,
        cellsOf W vsL' ++ headcell W w ++ cell W g ++ cell W u ++ cellsOf W vsR
          ++ hm :: rest⟩ := by
  rw [run_emb_scanL, applyTM_left W g v u w vsL' vsR L1 rest hW hWg hv hw hne0]
  rfl

/-! ## 5. 安全（终点前不停机，照抄 `applyTM_safe_*` 沿 `run_emb` 搬运） -/

/-- **`right` 方向安全**：`2·|cellsL| + 2W + 5` 步之内（不含该步）状态一直没有进 `halt`。 -/
theorem applyDyn_safe_right (W g v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ j < 2 * (cellsOf W vsL).length + 2 * W + 5,
      ((applyDynTM W).run j
        ⟨StD.scanR g, L1, hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ StD.halt := by
  intro j hj
  have hsaf := applyTM_safe_right W g v u vsL vsR L1 rest hW hWg hv j hj
  intro hh
  rw [run_emb_scanR] at hh
  have hh' : emb Dir.right g ((applyTM W g Dir.right).run j
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = StD.halt := hh
  exact hsaf (emb_halt.mp hh')

/-- **`stay` 方向安全**。 -/
theorem applyDyn_safe_stay (W g v u : ℕ) (vsL vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g + 3 ≤ W) (hv : v + 2 ≤ W) :
    ∀ j < 2 * (cellsOf W vsL).length + 2 * W + 4,
      ((applyDynTM W).run j
        ⟨StD.scanS g, L1, hs,
          cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ StD.halt := by
  intro j hj
  have hsaf := applyTM_safe_stay W g v u vsL vsR L1 rest hW hWg hv j hj
  intro hh
  rw [run_emb_scanS] at hh
  have hh' : emb Dir.stay g ((applyTM W g Dir.stay).run j
      ⟨St.scan, L1, hs, cellsOf W vsL ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = StD.halt := hh
  exact hsaf (emb_halt.mp hh')

/-- **`left` 方向安全**。 -/
theorem applyDyn_safe_left (W g v u w : ℕ) (vsL' vsR : List ℕ) (L1 rest : List ΓH)
    (hW : 2 ≤ W) (hWg : g + 3 ≤ W) (hv : v + 2 ≤ W) (hw : w + 2 ≤ W) (hne0 : vsL' ≠ []) :
    ∀ j < 2 * (cellsOf W (vsL' ++ [w])).length + 2 * W + 4,
      ((applyDynTM W).run j
        ⟨StD.scanL g, L1, hs,
          cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR ++ hm :: rest⟩).state
        ≠ StD.halt := by
  intro j hj
  have hsaf := applyTM_safe_left W g v u w vsL' vsR L1 rest hW hWg hv hw hne0 j hj
  intro hh
  rw [run_emb_scanL] at hh
  have hh' : emb Dir.left g ((applyTM W g Dir.left).run j
      ⟨St.scan, L1, hs, cellsOf W (vsL' ++ [w]) ++ headcell W v ++ cell W u ++ cellsOf W vsR
        ++ hm :: rest⟩).state = StD.halt := hh
  exact hsaf (emb_halt.mp hh')

/-! ## 6. 具体小例（三方向各一，`decide`） -/

/-- `W=4, g=1, v=0`，`right`：一步到位的手算校验。 -/
theorem applyDyn_ex_right :
    (applyDynTM 4).run 13 ⟨StD.scanR 1, [], hs, headcell 4 0 ++ cell 4 0 ++ [hm]⟩
      = ⟨StD.halt, [], hs, cell 4 1 ++ headcell 4 0 ++ [hm]⟩ := by decide

/-- `W=4, g=1, v=0`，`stay`。 -/
theorem applyDyn_ex_stay :
    (applyDynTM 4).run 12 ⟨StD.scanS 1, [], hs, headcell 4 0 ++ cell 4 0 ++ [hm]⟩
      = ⟨StD.halt, [], hs, headcell 4 1 ++ cell 4 0 ++ [hm]⟩ := by decide

/-- `W=4, g=1, v=0, w=2`，`left`。 -/
theorem applyDyn_ex_left :
    (applyDynTM 4).run 20 ⟨StD.scanL 1, [], hs, cellsOf 4 [2] ++ headcell 4 0 ++ cell 4 0 ++ [hm]⟩
      = ⟨StD.halt, [], hs, headcell 4 2 ++ cell 4 1 ++ cell 4 0 ++ [hm]⟩ := by decide

end ApplyDyn
end PvsNP

#print axioms PvsNP.ApplyDyn.applyDynTM
#print axioms PvsNP.ApplyDyn.run_emb
#print axioms PvsNP.ApplyDyn.applyDyn_right
#print axioms PvsNP.ApplyDyn.applyDyn_stay
#print axioms PvsNP.ApplyDyn.applyDyn_left
#print axioms PvsNP.ApplyDyn.applyDyn_safe_right
#print axioms PvsNP.ApplyDyn.applyDyn_safe_stay
#print axioms PvsNP.ApplyDyn.applyDyn_safe_left
