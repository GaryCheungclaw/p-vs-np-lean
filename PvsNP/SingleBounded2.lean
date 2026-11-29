/-
# D34：`roundMove` 的有界 `hsafe`（δ 全域不产停机态 ⟹ 相内不误停）

`roundMove` 的转移函数 `rmδ` 的**每一条分支**（含所有兜底）输出的状态只有
`9`、`10..10+c`、`11+c`、`0`，**永远不会**输出 `accept = 1` / `reject = 2`。
因此 `rm_hsafe` 不需要任何带子形状不变量，只需一条机器无关引理：

* `step_state_of_not_halted`：未停机的配置走一步，状态 = `(δ state head).1`；
* `run_state_ne`：若 `δ` 从不输出 `accept`/`reject` 且起点状态不是停机态，
  则 `run j c` 的状态恒不是停机态（对 `j` 归纳）；
* `run_not_halted_of_δ`：推论 —— 全程不 halted；
* **`rm_hsafe`**：`roundMove c` 从 `cfH 9 (hz :: P') (hw^m ++ [hz])` 出发，
  **任意**步数 `j` 都未停机（比「有界」更强，因为本机全靠跑满计数结束）。

`mulU` 相反（兜底 `(9, g, stay)`），必须锁带子形状，见 `NOTES_D34_B2.md`。
零 sorry / 零 admit；不改任何已有 `.lean`。
-/
import PvsNP.CrossR
import PvsNP.MulU
import PvsNP.RoundMove

namespace PvsNP
namespace SingleBounded2

open PvsNP.HeadTM3

set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1000000

/-- `state` 不是停机态 ⟹ 未停机（`SingleBounded` 同款，此处独立以免依赖其 olean）。 -/
theorem not_halted_of_ne (M : TM ℕ ΓH) (c : Cfg ℕ ΓH)
    (h1 : c.state ≠ M.accept) (h2 : c.state ≠ M.reject) : ¬ M.halted c := by
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-! ## 1. 机器无关：δ 不产停机态 ⟹ 全程不停 -/

/-- `move` 不改状态。 -/
theorem move_state (M : TM ℕ ΓH) (s : ℕ) (l : List ΓH) (a : ΓH) (r : List ΓH) (d : Dir) :
    (M.move s l a r d).state = s := by
  cases d
  · cases l <;> rfl
  · cases r <;> rfl
  · rfl

/-- 未停机的配置走一步，状态就是转移函数给出的那个状态。 -/
theorem step_state_of_not_halted (M : TM ℕ ΓH) (c : Cfg ℕ ΓH) (hn : ¬ M.halted c) :
    (M.step c).state = (M.δ c.state c.head).1 := by
  rcases c with ⟨q, L, a, R⟩
  rw [TM.step, if_neg hn]
  obtain ⟨s, b, d⟩ := M.δ q a
  show (M.move s L b R d).state = s
  exact move_state M s L b R d

/-- 若 `δ` 永不输出 `accept`/`reject`，起点状态也不是停机态，
则 `run j c` 的状态永远不是停机态（强形式：两条一起给）。 -/
theorem run_state_ne (M : TM ℕ ΓH)
    (hδa : ∀ q g, (M.δ q g).1 ≠ M.accept)
    (hδr : ∀ q g, (M.δ q g).1 ≠ M.reject) :
    ∀ (j : ℕ) (c : Cfg ℕ ΓH), c.state ≠ M.accept → c.state ≠ M.reject →
      (M.run j c).state ≠ M.accept ∧ (M.run j c).state ≠ M.reject
  | 0, c, h1, h2 => ⟨h1, h2⟩
  | j + 1, c, h1, h2 => by
    obtain ⟨ha, hr⟩ := run_state_ne M hδa hδr j c h1 h2
    have hn : ¬ M.halted (M.run j c) := not_halted_of_ne M _ ha hr
    rw [TM.run_add (m := j) (n := 1)]
    show (M.step (M.run j c)).state ≠ M.accept ∧ (M.step (M.run j c)).state ≠ M.reject
    rw [step_state_of_not_halted M _ hn]
    exact ⟨hδa _ _, hδr _ _⟩

/-- 推论：全程未停机。 -/
theorem run_not_halted_of_δ (M : TM ℕ ΓH)
    (hδa : ∀ q g, (M.δ q g).1 ≠ M.accept)
    (hδr : ∀ q g, (M.δ q g).1 ≠ M.reject) :
    ∀ (c : Cfg ℕ ΓH), c.state ≠ M.accept → c.state ≠ M.reject →
      ∀ j, ¬ M.halted (M.run j c) := by
  intro c h1 h2 j
  obtain ⟨ha, hr⟩ := run_state_ne M hδa hδr j c h1 h2
  exact not_halted_of_ne M _ ha hr

/-! ## 2. `roundMove`：δ 输出状态永不撞 1 / 2 -/

theorem rmδ_snd_ne_accept (c q : ℕ) (g : ΓH) : (RoundMove.rmδ c q g).1 ≠ 1 := by
  unfold RoundMove.rmδ
  split_ifs <;> simp_all <;> omega

theorem rmδ_snd_ne_reject (c q : ℕ) (g : ΓH) : (RoundMove.rmδ c q g).1 ≠ 2 := by
  unfold RoundMove.rmδ
  split_ifs <;> simp_all <;> omega

/-- 两条给 `roundMove` 用（`δ` 的字段就是 `rmδ c`）。 -/
theorem rm_delta_ne_accept (c q : ℕ) (g : ΓH) : ((RoundMove.roundMove c).δ q g).1 ≠ 1 :=
  rmδ_snd_ne_accept c q g

theorem rm_delta_ne_reject (c q : ℕ) (g : ΓH) : ((RoundMove.roundMove c).δ q g).1 ≠ 2 :=
  rmδ_snd_ne_reject c q g

/-- **`rm_hsafe`**：`roundMove c` 从 `mulOut` 形入口出发，**任意** `j` 步都未停机。
（`accept = 1`、`reject = 2`，而 δ 全域不产 1/2，入口状态 `9` 也不是停机态。）
一条覆盖 rm1/rm2 两处实例化（只换 `c m P'`）。 -/
theorem rm_hsafe (c m : ℕ) (P' : List ΓH) :
    ∀ j, ¬ (RoundMove.roundMove c).halted
      ((RoundMove.roundMove c).run j (cfH 9 (hz :: P') (List.replicate m hw ++ [hz]))) := by
  refine run_not_halted_of_δ (RoundMove.roundMove c)
    (rm_delta_ne_accept c) (rm_delta_ne_reject c)
    (cfH 9 (hz :: P') (List.replicate m hw ++ [hz])) ?_ ?_
  · rw [RoundMove.cfH_state]; show (9 : ℕ) ≠ 1; decide
  · rw [RoundMove.cfH_state]; show (9 : ℕ) ≠ 2; decide

end SingleBounded2
end PvsNP
