import PvsNP.SpaceQuery2
import PvsNP.Pigeonhole
import PvsNP.Budget
import PvsNP.Counter

/-!
# 解释器的三层地基（`Interp`）

目标链条：`∃ A, OracleP A = OracleNP A`。缺口被 `SpaceQuery2` 压成两条
（`OraclePSimObligation tableOracle` + `TableNPInPSPACE`），两条都缺同一台机器：
**把带上的 `unary i` 解成机器数据、按 `stepData` 循环、并做空间账**。

本文件不造那台机器（§4 说明为什么、卡在哪），但把它的**三层地基**钉死，
让下一轮只剩「写机器」：

## §1 解码预算（新）

`SpaceQuery2` 的空间账里有一句**没证过的断言**：「`k, m, S ≤ n`」。
`S < |w|` 是 `parseQuery_budget_lt`；`k, m` 来自 `spaceDeciderOf i` 的两层
`Nat.unpair` + `Nat.pred`，这里补上：

* `spaceDeciderOf_k_le` / `spaceDeciderOf_m_le`：`k, m ≤ i + 1`
* `queryAnswer_configCount_le`：查询长度 `n` ⇒ 回答它所需步数 `configCount k m S`
  的**二进制位数** ≤ `3(n+1)²` —— 「计数器按位存」的完整数值账
  （`configCount_le_two_pow` 是骨架，这里把指数真的压成 `poly(n)`）。

## §2 `configCount` 步真的够（新，补 `Budget.lean` 只证了一半的那条）

`Budget.lean` 的 `acceptsInSpaceBound_mono_time` 只说：**在预算内停机**了，再多给步数
结果不变。反过来「跑满 `configCount` 步还没停机」会不会后来接受？**不会**：
空间 `S` 内的配置只有 `configCount` 个（`Pigeonhole.card_cfg_le`），跑 `configCount`
步必然撞重复配置，之后进入循环，永远到不了 accept。

* `runInSpace_run_of_some`：`runInSpace` 给出 `some c` 时，`c` 就是真轨迹的第 `t` 步，
  且前 `t` 步都没超空间。
* `acceptsInSpaceBound_configCount`：`configCount k m S` 步就是最终答案。
* `acceptsInSpace_eq_state`：**模拟器的接口** —— 只要你跑了 `T ≥ configCount` 步、
  且每步都没超空间，那么你看到的停机状态就直接是 `acceptsInSpace` 的答案。

## §3 字母表/状态表的「搬运」（新）

解释器要把 `incTM`（字母表 `Option Bool`）、`LenPrinter.lenPrinter`
（`Γ₃`）、`dupTM`（`Γ₄`，定义在 `DupTM.lean`）拼进**同一台**大机器。没有搬运引理，这一步无法下笔。

* `Retract`：有收缩的嵌入（`bwd ∘ fwd = id`）
* `mapTM`：沿 `Retract` 搬机器；`mapTM_run` / `mapTM_runInSpace` /
  `mapTM_acceptsInSpaceBound` 证明**轨迹、空间、接受判定全不变**
* `finPad` / `padTM`：`Fin k ↪ Fin K`、`Fin m ↪ Fin M` 的特例
* `padTM_acceptsInSpace` / `padSpaceDecider`：`PSPACE` 的证书可以在更大的
  `(K, M')` 里重写（这里用到 §2 的 `acceptsInSpaceBound_configCount`）

## §4 诚实结论

真正的缺口仍是**一台**机器：`Nat.unpair`/`decVec` 的带子算术 + 表驱动单步 + 循环。
本文件交付的是它周围的全部数学（预算闭合、步数闭合、字母表搬运），不是那台机器。
详见 `../pvsnp/notes_interpreter.md`。

判据：零报错、无 sorryAx，axioms ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP

open Polynomial

/-! ## §1 解码预算：`spaceDeciderOf` 的状态数/字母表数被编号卡住 -/

theorem spaceDeciderAt_k_le (K M d c : ℕ) : (spaceDeciderAt K M d c).k ≤ K + 1 := by
  unfold spaceDeciderAt
  split_ifs with hK hM
  · simp [spaceDeciderDefault]
  · simp [spaceDeciderDefault]
  · simp

theorem spaceDeciderAt_m_le (K M d c : ℕ) : (spaceDeciderAt K M d c).m ≤ M + 1 := by
  unfold spaceDeciderAt
  split_ifs with hK hM
  · simp [spaceDeciderDefault]
  · simp [spaceDeciderDefault]
  · simp

/-- `spaceDeciderOf` 的状态数 ≤ `i + 1`（兜底机是 `1`，正常情况是 `Nat.pred ≤ i`）。 -/
theorem spaceDeciderOf_k_le (i : ℕ) : (spaceDeciderOf i).k ≤ i + 1 := by
  have h := spaceDeciderAt_k_le (Nat.pred (Nat.unpair i).1) (Nat.pred (Nat.unpair i).2.unpair.1)
    (Nat.unpair i).2.unpair.2.unpair.1 (Nat.unpair i).2.unpair.2.unpair.2
  have h1 : Nat.pred (Nat.unpair i).1 ≤ i := le_trans (Nat.pred_le _) (Nat.unpair_left_le i)
  exact le_trans h (by omega)

/-- `spaceDeciderOf` 的字母表大小 ≤ `i + 1`。 -/
theorem spaceDeciderOf_m_le (i : ℕ) : (spaceDeciderOf i).m ≤ i + 1 := by
  have h := spaceDeciderAt_m_le (Nat.pred (Nat.unpair i).1) (Nat.pred (Nat.unpair i).2.unpair.1)
    (Nat.unpair i).2.unpair.2.unpair.1 (Nat.unpair i).2.unpair.2.unpair.2
  have h1 : Nat.pred (Nat.unpair i).2.unpair.1 ≤ i :=
    le_trans (Nat.pred_le _) (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le i))
  exact le_trans h (by omega)

/-- **「按位存」的完整数值账**：长度 `n` 的查询，回答它最多需要 `3(n+1)²` 位的计数器。 -/
theorem queryAnswer_configCount_le {w : List Bool} {i S : ℕ} {z : List Bool}
    (h : parseQuery w = some (i, S, z)) :
    configCount (spaceDeciderOf i).k (spaceDeciderOf i).m S
      ≤ 2 ^ (3 * (w.length + 1) ^ 2) := by
  have hk := spaceDeciderOf_k_le i
  have hm := spaceDeciderOf_m_le i
  have hi : i ≤ w.length := parseQuery_index_le h
  have hS : S < w.length := parseQuery_budget_lt h
  refine le_trans (configCount_le_two_pow _ _ _) (Nat.pow_le_pow_right (by decide) ?_)
  have hmul : S * ((spaceDeciderOf i).m + 1) ≤ w.length * (i + 2) :=
    Nat.mul_le_mul hS.le (by omega)
  have h1 : (spaceDeciderOf i).k + S + S * ((spaceDeciderOf i).m + 1) + 2
      ≤ (i + 1) + w.length + w.length * (i + 2) + 2 := by omega
  have h2 : (i + 1) + w.length + w.length * (i + 2) + 2
      ≤ 3 * (w.length + 1) ^ 2 := by nlinarith
  exact le_trans h1 h2

/-! ## §2 `configCount` 步是最终答案 -/

/-- `runInSpace` 给出 `some c'` 时，`c'` 就是真轨迹的第 `t` 步，且前 `t` 步都没超空间。 -/
theorem runInSpace_run_of_some {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) (S : ℕ) :
    ∀ (t : ℕ) (c : Cfg Q Γ) {c' : Cfg Q Γ}, M.runInSpace S t c = some c' →
      M.run t c = c' ∧ ∀ i ≤ t, (M.run i c).space ≤ S
  | 0, c, c', h => by
      have hc : c.space ≤ S := by
        by_contra hc
        rw [runInSpace_zero, if_neg hc] at h
        exact absurd h (by simp)
      rw [runInSpace_zero, if_pos hc] at h
      obtain rfl := Option.some.inj h
      refine ⟨rfl, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact hc
  | t + 1, c, c', h => by
      rw [runInSpace_succ] at h
      by_cases hc : c.space ≤ S
      · rw [if_pos hc] at h
        by_cases hh : M.halted c
        · rw [if_pos hh] at h
          obtain rfl := Option.some.inj h
          refine ⟨TM.run_of_halted M hh (t + 1), fun i hi => ?_⟩
          rw [TM.run_of_halted M hh]; exact hc
        · rw [if_neg hh] at h
          obtain ⟨h1, h2⟩ := runInSpace_run_of_some M S t (M.step c) h
          refine ⟨h1, fun i hi => ?_⟩
          cases i with
          | zero => exact hc
          | succ k => exact h2 k (by omega)
      · rw [if_neg hc] at h
        exact absurd h (by simp)

/-- 没停机就一定没有「更早的停机」：空间够的话，早停机会被 `runInSpace` 记住。 -/
theorem not_halted_of_runInSpace_some {k m : ℕ} (M : TM (Fin k) (Fin m))
    (x : List Bool) (S N : ℕ) {c' : Cfg (Fin k) (Fin m)}
    (h : M.runInSpace S N (M.init x) = some c') (hh : ¬ M.halted c') :
    ∀ i ≤ N, ¬ M.halted (M.run i (M.init x)) := by
  obtain ⟨-, hspace⟩ := runInSpace_run_of_some M S N (M.init x) h
  intro i hi hhalt
  have hspace' : ∀ j ≤ i, (M.run j (M.init x)).space ≤ S := fun j hj => hspace j (by omega)
  have hi_run : M.runInSpace S i (M.init x) = some (M.run i (M.init x)) :=
    TM.runInSpace_eq_run M S i (M.init x) hspace'
  have hmono := runInSpace_some_mono M hi_run hhalt hi
  rw [h] at hmono
  exact hh (Option.some.inj hmono ▸ hhalt)

/-- 鸽笼：空间 `S` 内跑 `configCount k m S` 步，必有重复配置。 -/
theorem exists_repeat_run {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ)
    (hspace : ∀ i ≤ configCount k m S, (M.run i (M.init x)).space ≤ S) :
    ∃ i j : ℕ, i < j ∧ j ≤ configCount k m S ∧ M.run i (M.init x) = M.run j (M.init x) := by
  by_contra hno
  push_neg at hno
  have hinj : Function.Injective (fun i : Fin (configCount k m S + 1) =>
      (⟨M.run (i:ℕ) (M.init x), hspace i (by omega)⟩ :
        {c : Cfg (Fin k) (Fin m) // c.space ≤ S})) := by
    intro i j hij
    by_contra hne
    have hval : (i:ℕ) ≠ (j:ℕ) := fun hv => hne (Fin.ext hv)
    have himg : M.run (i:ℕ) (M.init x) = M.run (j:ℕ) (M.init x) := congrArg Subtype.val hij
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hno i.val j.val hlt (by omega) himg
    · exact hno j.val i.val hgt (by omega) himg.symm
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  have := card_cfg_le (k := k) (m := m) (S := S)
  omega

/-- 周期：`run p` 固定 `c`，则 `run (s*p)` 也固定。 -/
theorem run_mul_period {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ) {c : Cfg Q Γ} {p : ℕ}
    (hp : M.run p c = c) : ∀ s : ℕ, M.run (s * p) c = c
  | 0 => by simp [TM.run]
  | s + 1 => by
      have h : (s + 1) * p = s * p + p := by ring
      rw [h, TM.run_add, run_mul_period M hp s, hp]

/-- **`configCount` 步是最终答案**：跑满空间 `S` 的配置总数还没停机，那就永远不会接受。 -/
theorem acceptsInSpaceBound_configCount {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    (S : ℕ) : ∀ t', configCount k m S ≤ t' →
      M.acceptsInSpaceBound x S t' = M.acceptsInSpaceBound x S (configCount k m S) := by
  intro t' ht'
  rcases hcase : M.runInSpace S (configCount k m S) (M.init x) with _ | c'
  · unfold TM.acceptsInSpaceBound
    rw [hcase, runInSpace_none_mono M hcase ht']
  · by_cases hhalt : M.halted c'
    · exact acceptsInSpaceBound_mono_time M x hcase hhalt ht'
    · obtain ⟨-, hspaceN⟩ := runInSpace_run_of_some M S _ (M.init x) hcase
      have hnonhalt := not_halted_of_runInSpace_some M x S _ hcase hhalt
      obtain ⟨i, j, hij, hjN, heq⟩ := exists_repeat_run M x S hspaceN
      set p := j - i with hp_def
      have hp_pos : 0 < p := by omega
      have hper : M.run p (M.run i (M.init x)) = M.run i (M.init x) := by
        rw [← TM.run_add]
        exact heq ▸ (show M.run (i + p) (M.init x) = M.run j (M.init x) by rw [show i + p = j by omega])
      set q := (t' - i) / p with hq_def
      set r := (t' - i) % p with hr_def
      have hd : p * q + r = t' - i := Nat.div_add_mod (t' - i) p
      have hrp : r < p := Nat.mod_lt _ hp_pos
      have hkey : M.run t' (M.init x) = M.run (i + r) (M.init x) := by
        conv_lhs => rw [show t' = i + (p * q + r) by omega]
        rw [TM.run_add, TM.run_add]
        rw [show p * q = q * p by ring, run_mul_period M hper q]
        exact (TM.run_add M i r (M.init x)).symm
      have hnotacc : (M.run (i + r) (M.init x)).state ≠ M.accept := by
        have := hnonhalt (i + r) (by omega)
        intro hc
        exact this (Or.inl hc)
      have hfalseN : M.acceptsInSpaceBound x S (configCount k m S) = false := by
        unfold TM.acceptsInSpaceBound
        rw [hcase]
        exact decide_eq_false (fun hc => hhalt (Or.inl hc))
      have hfalseT : M.acceptsInSpaceBound x S t' = false := by
        unfold TM.acceptsInSpaceBound
        rcases hc2 : M.runInSpace S t' (M.init x) with _ | c''
        · rfl
        · obtain ⟨hrunT, -⟩ := runInSpace_run_of_some M S t' (M.init x) hc2
          have hc'' : c'' = M.run (i + r) (M.init x) := by rw [← hrunT, hkey]
          rw [hc'']
          exact decide_eq_false hnotacc
      rw [hfalseT, hfalseN]

/-- **模拟器的接口**：跑够 `configCount` 步、且每步都不超空间 ⇒ 你看到的停机状态就是答案。 -/
theorem acceptsInSpace_eq_state {k m : ℕ} (M : TM (Fin k) (Fin m)) (x : List Bool)
    (S T : ℕ) (hT : configCount k m S ≤ T)
    (hspace : ∀ i ≤ T, (M.run i (M.init x)).space ≤ S) :
    acceptsInSpace M x S = decide ((M.run T (M.init x)).state = M.accept) := by
  unfold acceptsInSpace
  rw [← acceptsInSpaceBound_configCount M x S T hT]
  unfold TM.acceptsInSpaceBound
  rw [TM.runInSpace_eq_run M S T (M.init x) hspace]

/-! ## §3 字母表 / 状态表的搬运 -/

/-- 有收缩的嵌入：`bwd ∘ fwd = id`。 -/
structure Retract (α β : Type) where
  fwd : α → β
  bwd : β → α
  bwd_fwd : ∀ a, bwd (fwd a) = a

namespace Retract

/-- 恒等。 -/
def refl (α : Type) : Retract α α where
  fwd := fun a => a
  bwd := fun a => a
  bwd_fwd := fun _ => rfl

/-- 复合。 -/
def comp {α β γ : Type} (g : Retract β γ) (f : Retract α β) : Retract α γ where
  fwd := fun a => g.fwd (f.fwd a)
  bwd := fun c => f.bwd (g.bwd c)
  bwd_fwd := fun a => by simp [f.bwd_fwd, g.bwd_fwd]

end Retract

section MapTM

variable {Q Γ Q' Γ' : Type} [DecidableEq Q] [DecidableEq Q']
  (rq : Retract Q Q') (rg : Retract Γ Γ')

/-- 搬配置：状态、带上每个符号都沿嵌入走。 -/
def mapCfg (c : Cfg Q Γ) : Cfg Q' Γ' :=
  ⟨rq.fwd c.state, c.left.map rg.fwd, rg.fwd c.head, c.right.map rg.fwd⟩

/-- 搬机器：状态表/字母表沿嵌入走，`δ` 先解回原机器再算。 -/
def mapTM (M : TM Q Γ) : TM Q' Γ' where
  start := rq.fwd M.start
  accept := rq.fwd M.accept
  reject := rq.fwd M.reject
  blank := rg.fwd M.blank
  inp := fun b => rg.fwd (M.inp b)
  δ := fun q g =>
    let e := M.δ (rq.bwd q) (rg.bwd g)
    (rq.fwd e.1, rg.fwd e.2.1, e.2.2)

theorem mapCfg_state (c : Cfg Q Γ) : (mapCfg rq rg c).state = rq.fwd c.state := rfl

theorem mapTM_halted (M : TM Q Γ) (c : Cfg Q Γ) :
    (mapTM rq rg M).halted (mapCfg rq rg c) ↔ M.halted c := by
  unfold TM.halted
  constructor
  · rintro (h | h)
    · have hh : rq.bwd (rq.fwd c.state) = rq.bwd (rq.fwd M.accept) := congrArg rq.bwd h
      rw [rq.bwd_fwd, rq.bwd_fwd] at hh
      exact Or.inl hh
    · have hh : rq.bwd (rq.fwd c.state) = rq.bwd (rq.fwd M.reject) := congrArg rq.bwd h
      rw [rq.bwd_fwd, rq.bwd_fwd] at hh
      exact Or.inr hh
  · rintro (h | h) <;> simp [mapCfg_state, mapTM, h]

theorem mapCfg_move (M : TM Q Γ) (s : Q) (l : List Γ) (a : Γ) (r : List Γ) (d : Dir) :
    (mapTM rq rg M).move (rq.fwd s) (l.map rg.fwd) (rg.fwd a) (r.map rg.fwd) d
      = mapCfg rq rg (M.move s l a r d) := by
  cases d with
  | stay => rfl
  | left =>
    cases l with
    | nil => simp [TM.move, mapCfg, mapTM]
    | cons b l' => simp [TM.move, mapCfg]
  | right =>
    cases r with
    | nil => simp [TM.move, mapCfg, mapTM]
    | cons b r' => simp [TM.move, mapCfg]

theorem step_eq_move {M : TM Q Γ} {c : Cfg Q Γ} (h : ¬ M.halted c) :
    M.step c = M.move (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
      (M.δ c.state c.head).2.2 := by
  simp [TM.step, h]

theorem mapTM_step (M : TM Q Γ) (c : Cfg Q Γ) :
    (mapTM rq rg M).step (mapCfg rq rg c) = mapCfg rq rg (M.step c) := by
  by_cases h : M.halted c
  · rw [TM.step_of_halted _ ((mapTM_halted rq rg M c).mpr h), TM.step_of_halted _ h]
  · have h' : ¬ (mapTM rq rg M).halted (mapCfg rq rg c) :=
      fun hh => h ((mapTM_halted rq rg M c).mp hh)
    rw [step_eq_move h', step_eq_move h]
    simp only [mapTM, mapCfg, rq.bwd_fwd, rg.bwd_fwd]
    exact mapCfg_move rq rg M (M.δ c.state c.head).1 c.left (M.δ c.state c.head).2.1 c.right
      (M.δ c.state c.head).2.2

/-- **轨迹不变**。 -/
theorem mapTM_run (M : TM Q Γ) (t : ℕ) (c : Cfg Q Γ) :
    (mapTM rq rg M).run t (mapCfg rq rg c) = mapCfg rq rg (M.run t c) := by
  induction t generalizing c with
  | zero => simp [TM.run]
  | succ t ih =>
    show (mapTM rq rg M).run t ((mapTM rq rg M).step (mapCfg rq rg c)) = _
    rw [mapTM_step, ih]
    rw [show M.run (t + 1) c = M.run t (M.step c) from rfl]

/-- **空间占用不变**。 -/
theorem mapCfg_space (c : Cfg Q Γ) : (mapCfg rq rg c).space = c.space := by
  simp [Cfg.space, mapCfg]

/-- **`runInSpace` 不变**（含超空间分支）。 -/
theorem mapTM_runInSpace (M : TM Q Γ) (S t : ℕ) (c : Cfg Q Γ) :
    (mapTM rq rg M).runInSpace S t (mapCfg rq rg c)
      = (M.runInSpace S t c).map (mapCfg rq rg) := by
  induction t generalizing c with
  | zero =>
    rw [runInSpace_zero, runInSpace_zero, mapCfg_space]
    by_cases h : c.space ≤ S <;> simp [h]
  | succ t ih =>
    by_cases h : c.space ≤ S
    · have h' : (mapCfg rq rg c).space ≤ S := by rw [mapCfg_space]; exact h
      by_cases hh : M.halted c
      · have hh' : (mapTM rq rg M).halted (mapCfg rq rg c) := (mapTM_halted rq rg M c).mpr hh
        rw [runInSpace_succ, runInSpace_succ, if_pos h, if_pos h', if_pos hh, if_pos hh']
        rfl
      · have hh' : ¬ (mapTM rq rg M).halted (mapCfg rq rg c) :=
          fun x => hh ((mapTM_halted rq rg M c).mp x)
        rw [runInSpace_succ, runInSpace_succ, if_pos h, if_pos h', if_neg hh, if_neg hh',
          mapTM_step, ih]
    · have h' : ¬ (mapCfg rq rg c).space ≤ S := by rw [mapCfg_space]; exact h
      rw [runInSpace_succ, runInSpace_succ, if_neg h, if_neg h']
      rfl

theorem mapTM_init (M : TM Q Γ) (x : List Bool) :
    (mapTM rq rg M).init x = mapCfg rq rg (M.init x) := by
  cases x with
  | nil => rfl
  | cons b bs => simp [TM.init, mapCfg, mapTM, List.map_map]

/-- **接受判定不变**（同一个步数上限 `t`）。 -/
theorem mapTM_acceptsInSpaceBound (M : TM Q Γ) (x : List Bool) (S t : ℕ) :
    (mapTM rq rg M).acceptsInSpaceBound x S t = M.acceptsInSpaceBound x S t := by
  unfold TM.acceptsInSpaceBound
  rw [mapTM_init, mapTM_runInSpace]
  cases h : M.runInSpace S t (M.init x) with
  | none => rfl
  | some c =>
    simp only [Option.map_some]
    have key : ((mapCfg rq rg c).state = (mapTM rq rg M).accept) ↔ c.state = M.accept := by
      constructor
      · intro hh
        have : rq.bwd (rq.fwd c.state) = rq.bwd (rq.fwd M.accept) := congrArg rq.bwd hh
        rwa [rq.bwd_fwd, rq.bwd_fwd] at this
      · intro hh; simp [mapCfg_state, mapTM, hh]
    by_cases hacc : c.state = M.accept
    · simp [hacc, key.mpr hacc]
    · have h2 : ¬ (mapCfg rq rg c).state = (mapTM rq rg M).accept := fun hh => hacc (key.mp hh)
      simp [hacc, h2]

end MapTM

/-! ## §3′ `Fin` 特例：往更大的状态表/字母表里搬 -/

/-- `Fin k` 搬进 `Fin K`（`k ≤ K`）。`bwd` 越界时随便取一个元素。 -/
def finPad {k K : ℕ} (h : k ≤ K) (hk : 0 < k) : Retract (Fin k) (Fin K) where
  fwd := Fin.castLE h
  bwd := fun q => if hq : q.val < k then ⟨q.val, hq⟩ else ⟨0, hk⟩
  bwd_fwd := fun a => by
    show (if hq : (Fin.castLE h a).val < k then ⟨(Fin.castLE h a).val, hq⟩ else ⟨0, hk⟩) = a
    have hlt : (Fin.castLE h a).val < k := by simpa using a.isLt
    rw [dif_pos hlt]
    exact Fin.ext (by simp)

/-- 把一台机器搬进 `(Fin K, Fin M')`。 -/
def padTM {k m K M' : ℕ} (M : TM (Fin k) (Fin m)) (hK : k ≤ K) (hM : m ≤ M') :
    TM (Fin K) (Fin M') :=
  mapTM (finPad hK (Nat.zero_lt_of_lt M.start.isLt))
    (finPad hM (Nat.zero_lt_of_lt M.blank.isLt)) M

theorem configCount_le_configCount {k m K M' S : ℕ} (hK : k ≤ K) (hM : m ≤ M') :
    configCount k m S ≤ configCount K M' S := by
  unfold configCount
  have h2 : (m + 1) ^ S ≤ (M' + 1) ^ S := Nat.pow_le_pow_left (by omega) S
  have h3 : k * (S + 1) * (m + 1) ^ S ≤ K * (S + 1) * (M' + 1) ^ S :=
    Nat.mul_le_mul (Nat.mul_le_mul hK (le_refl _)) h2
  exact Nat.add_le_add_right h3 1

theorem padTM_acceptsInSpaceBound {k m K M' : ℕ} (M : TM (Fin k) (Fin m))
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) (S t : ℕ) :
    (padTM M hK hM).acceptsInSpaceBound x S t = M.acceptsInSpaceBound x S t :=
  mapTM_acceptsInSpaceBound _ _ M x S t

/-- **`acceptsInSpace` 在搬运下不变**（这里要用 §2 的「`configCount` 够用」）。 -/
theorem padTM_acceptsInSpace {k m K M' : ℕ} (M : TM (Fin k) (Fin m))
    (hK : k ≤ K) (hM : m ≤ M') (x : List Bool) (S : ℕ) :
    acceptsInSpace (padTM M hK hM) x S = acceptsInSpace M x S := by
  unfold acceptsInSpace
  rw [padTM_acceptsInSpaceBound]
  exact acceptsInSpaceBound_configCount M x S (configCount K M' S)
    (configCount_le_configCount hK hM)

/-- 一台 `SpaceDecider` 的机器搬进更大的 `(K, M')`，空间指数 `d` 不变。 -/
def padSpaceDecider (s : SpaceDecider) (K M' : ℕ) (hK : s.k ≤ K) (hM : s.m ≤ M') :
    SpaceDecider :=
  ⟨K, M', padTM s.M hK hM, s.d⟩

theorem padSpaceDecider_accepts (s : SpaceDecider) (K M' : ℕ) (hK : s.k ≤ K) (hM : s.m ≤ M')
    (x : List Bool) :
    acceptsInSpace (padSpaceDecider s K M' hK hM).M x (x.length ^ s.d + s.d)
      = acceptsInSpace s.M x (x.length ^ s.d + s.d) :=
  padTM_acceptsInSpace s.M hK hM x _

/-- 搬运不改变 `SpaceDecider` 决定的语言。 -/
theorem padSpaceDecider_same (s : SpaceDecider) (K M' : ℕ) (hK : s.k ≤ K) (hM : s.m ≤ M') :
    {x : List Bool | acceptsInSpace s.M x (x.length ^ s.d + s.d) = true}
      = {x : List Bool | acceptsInSpace (padSpaceDecider s K M' hK hM).M x
          (x.length ^ s.d + s.d) = true} := by
  ext x
  show (acceptsInSpace s.M x (x.length ^ s.d + s.d) = true) ↔
    (acceptsInSpace (padSpaceDecider s K M' hK hM).M x (x.length ^ s.d + s.d) = true)
  rw [padSpaceDecider_accepts s K M' hK hM x]

/-- `acceptsInSpace` 在搬运下不变（当两边的 `configCount` 恰好相同时）。 -/
theorem mapTM_acceptsInSpace {k m k' m' : ℕ} (rq : Retract (Fin k) (Fin k'))
    (rg : Retract (Fin m) (Fin m')) (M : TM (Fin k) (Fin m)) (x : List Bool) (S : ℕ)
    (hk : configCount k m S = configCount k' m' S) :
    acceptsInSpace (mapTM rq rg M) x S = acceptsInSpace M x S := by
  unfold acceptsInSpace
  rw [mapTM_acceptsInSpaceBound, hk]

/-! ### 例：把 `incTM` 搬进 `Γ₃` 世界（验收搬运工具） -/

/-- `Option Bool`（空白 + 两个符号）与 `Γ₃` 之间的有收缩嵌入。 -/
def optBoolΓ₃ : Retract (Option Bool) Γ₃ where
  fwd := fun
    | none => ⟨0, by decide⟩
    | some false => ⟨1, by decide⟩
    | some true => ⟨2, by decide⟩
  bwd := fun g =>
    if g.val = 0 then none else if g.val = 1 then some false else some true
  bwd_fwd := by
    intro x
    cases x with
    | none => rfl
    | some b => cases b <;> rfl

/-- `incTM_carry` 搬到 `Γ₃` 字母表后**一字不变**：搬运工具确实能用。 -/
theorem incTM_carry_Γ₃ (L R : List (Option Bool)) (j : ℕ) :
    (mapTM (Retract.refl (Fin 3)) optBoolΓ₃ incTM).run (j + 2)
        (mapCfg (Retract.refl (Fin 3)) optBoolΓ₃
          ⟨0, L, some true, List.replicate j (some true) ++ some false :: R⟩) =
      mapCfg (Retract.refl (Fin 3)) optBoolΓ₃
        ⟨1, List.replicate (j + 1) (some false) ++ L, some true, R⟩ := by
  rw [mapTM_run (rq := Retract.refl (Fin 3)) (rg := optBoolΓ₃) (M := incTM) (t := j + 2)
    (c := ⟨0, L, some true, List.replicate j (some true) ++ some false :: R⟩)]
  rw [incTM_carry]

end PvsNP

#print axioms PvsNP.mapTM_acceptsInSpace
#print axioms PvsNP.incTM_carry_Γ₃
#print axioms PvsNP.spaceDeciderOf_k_le
#print axioms PvsNP.spaceDeciderOf_m_le
#print axioms PvsNP.queryAnswer_configCount_le
#print axioms PvsNP.runInSpace_run_of_some
#print axioms PvsNP.not_halted_of_runInSpace_some
#print axioms PvsNP.exists_repeat_run
#print axioms PvsNP.acceptsInSpaceBound_configCount
#print axioms PvsNP.acceptsInSpace_eq_state
#print axioms PvsNP.mapTM_run
#print axioms PvsNP.mapTM_runInSpace
#print axioms PvsNP.mapTM_acceptsInSpaceBound
#print axioms PvsNP.padTM_acceptsInSpace
#print axioms PvsNP.padSpaceDecider_same
