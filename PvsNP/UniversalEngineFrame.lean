/-
# L117 · G1 帧引理：`deltaEngine6` 在「任意 `Sym6` 左帧 + 任意右尾」上的 run

新文件，不改任何已存在 `.lean`。**零 sorry / 零假定理**。

## 本轮结论（先给判词）

| 问题 | 答 |
|---|---|
| L115 的 `EngineFrame`（`UniversalStep6Final.lean:263`）形对吗？ | ❌ **两处错**（§0），改正形见 `EngineFrame'`（§3） |
| 引擎的 `proj6` 落点（相位分解）证了吗？ | ✅ `engineFrame_proj`：`7w+3` 步后**状态、头（模 `dec6`）、左右帧（模 `dec6`）**全给出 |
| 通用 `mapTM` 帧引理证了吗？ | ✅ `mapTM_step_frame` / `mapTM_run_frame`：**任意字母表、任意 `M`、任意帧**成立 |
| `EngineFrame'` 证了吗？ | ⚠️ **降到「禁闭」条件**（`engineFrame'`）：只差 §4 的 `EngineConfined`（投影机上头不出窗口） |
| 卡在哪一相？ | 左边界卡在 **`back` 相**（唯一左移相，计数器 `r: 2w → 0`）；右边界卡在 **`wr` 末步**（`t = 3w`，唯一踩哨兵格的一步，`dir = stay` 不越界） |

## §0 L115 `EngineFrame` 的两处错

L115 写的是

```
run (7w+3) ⟨go1 0, L, f6 (some true), (bitsList w e).tail.map f6 ++ rest⟩
  = ⟨haltAccept, ((bitsList w e').map f6).reverse ++ L, f6 none, rest⟩
```

1. **少了哨兵格 `f6 none`**。窗口是 `3w` 格；末相 `wr q a t` 要 `t = 3w` 才结束，而它那一步
   **踩在窗口右侧相邻那一格上**（`Option Bool` 版里就是 `none :: post` 的那个 `none`）。
   所以输入右侧必须是 `(bitsList w e).tail.map f6 ++ f6 none :: rest`（窗口 + 哨兵 + 尾巴）。
   按 L115 的形：输入带长 `|L|+3w+|rest|`、输出带长 `|L|+3w+1+|rest|`，
   而 `TM.move` 只在**两端**补空白、从不中间插入；带长只多 1 ⇒ 只能是「整条带子前面或后面多一个空白」，
   与「中间多一格」矛盾。取 `L = [mkA]`、`rest = [mkA]` 即结构上不可能相等（与任何引擎实现无关）。
2. **少了前提**（`EntFits w e`、`EntFits w e'`、`q+2 < w`、`a+2 < w`）。
   缺了它们 `w` 小时引擎直接 `haltReject`，等式不成立。

## §1 相位分解（模 `dec6`）：这一半**已证**

`proj6 = cfgSym dec6`；`mapTM_run_proj` 让投影与 `run` 交换（**不需要**带子全像），
再把 `deltaEngine_run`（它的 `pre`/`post` 在 `Option Bool` 上本来就任意）抄下来即可。
⇒ 状态、头的 `dec6`、左右帧的 `dec6` 全精确；缺的只是「锚本身没被抹」。
-/
import PvsNP.UniversalStep6
import PvsNP.UniversalEngineLift

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PvsNP
namespace UnivEngineFrame

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2
open PvsNP.UnivFinS4
open PvsNP.UnivFinS5b
open PvsNP.UnivFinS6
open PvsNP.UnivFinS10
open PvsNP.UnivDelta
open PvsNP.UnivStep6
open PvsNP.UnivStep6Full
open PvsNP.UnivEngineLift

/-! ## §1 `dec6 ∘ f6` 簿记 -/

theorem map_dec6_f6 (l : List (Option Bool)) : (l.map f6).map dec6 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, dec6_f6, ih]

/-- **★ 相位分解（模 `dec6`）**：`7w+3` 步后状态 = 接受、头 = `none`（模 `dec6`）、
左帧 = `win'.reverse ++ L.map dec6`、右尾 = `rest.map dec6`。**不假设任何帧形状**。 -/
theorem engineFrame_proj {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ)
    (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a))
    (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) (L rest : List Sym6) :
    proj6 ((deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ f6 none :: rest⟩)
      = ⟨DSt.haltAccept,
          (bitsList w (entryOf U q a)).reverse ++ L.map dec6, none, rest.map dec6⟩ := by
  rw [deltaEngine6_run_proj]
  have hc : proj6 (⟨DSt.go1 0, L, f6 (some true),
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ f6 none :: rest⟩
        : Cfg (DSt k) Sym6)
      = (⟨DSt.go1 0, L.map dec6, some true,
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ none :: rest.map dec6⟩
        : Cfg (DSt k) (Option Bool)) := by
    simp only [proj6, PvsNP.UnivFinS5b.cfgSym, List.map_append, List.map_cons, dec6_f6,
      map_dec6_f6]
  rw [hc]
  rw [deltaEngine_run U q a d0 he he' hq ha (L.map dec6) (rest.map dec6)]

/-! ## §2 通用 `mapTM` 帧引理（任意字母表、任意 `M`、任意帧）

对称形：Sym6 侧 `⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩`，
投影侧 `⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩`；一步后 `(X, Y) ↦ (X₁, Y₁)`。
只要**左右窗口格没被走穿**（`X = [] → Lp = []`、`Y = [] → Rp = []`），两边同步、帧一字不动。

`Lp`/`Rp` 是 `Γ'`（`Sym6`）侧帧，**可以含锚**：它们全程只被「挪到旁边」，从不被写。 -/

/-- **一步**：帧两侧同步一步。 -/
theorem mapTM_step_frame {Q Γ Γ' : Type} [DecidableEq Q]
    (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (hg : ∀ x, g (f x) = x)
    (s : Q) (X Y : List Γ) (a : Γ) (Lp Rp : List Γ')
    (hh : ¬ M.halted ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩)
    (hX : X = [] → Lp = []) (hY : Y = [] → Rp = []) :
    ∃ (X₁ Y₁ : List Γ),
      (PvsNP.UnivFinS6.mapTM f g M).step ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩
        = ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state, X₁.map f ++ Lp,
           f (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head, Y₁.map f ++ Rp⟩
      ∧ (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left = X₁ ++ Lp.map g
      ∧ (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right = Y₁ ++ Rp.map g := by
  have hh' : ¬ (PvsNP.UnivFinS6.mapTM f g M).halted
      ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩ := hh
  cases hδ : M.δ s a with
  | mk s' p =>
    obtain ⟨a₀, d⟩ := p
    have hδ' : (PvsNP.UnivFinS6.mapTM f g M).δ s (f a) = (s', f a₀, d) := by
      show (let r := M.δ s (g (f a)); (r.1, f r.2.1, r.2.2)) = (s', f a₀, d)
      rw [hg a, hδ]
    simp only [TM.step, if_neg hh, if_neg hh', hδ, hδ']
    cases d with
    | stay => exact ⟨X, Y, by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩
    | left =>
      cases X with
      | nil =>
        have hL : Lp = [] := hX rfl
        subst hL
        exact ⟨[], a₀ :: Y, by simp [TM.move, PvsNP.UnivFinS6.mapTM],
          by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩
      | cons x X' =>
        exact ⟨X', a₀ :: Y, by simp [TM.move, PvsNP.UnivFinS6.mapTM],
          by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩
    | right =>
      cases Y with
      | nil =>
        have hR : Rp = [] := hY rfl
        subst hR
        exact ⟨a₀ :: X, [], by simp [TM.move, PvsNP.UnivFinS6.mapTM],
          by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩
      | cons y Y' =>
        exact ⟨a₀ :: X, Y', by simp [TM.move, PvsNP.UnivFinS6.mapTM],
          by simp [TM.move, PvsNP.UnivFinS6.mapTM], by simp [TM.move, PvsNP.UnivFinS6.mapTM]⟩

/-- **★ 帧引理（`n` 步）**：`(X, Y)` 全程不出窗口 ⇒ Sym6 侧的第 `n` 步配置
= 投影侧配置换 `f`，且帧 `Lp`/`Rp` 一字不动。 -/
theorem mapTM_run_frame {Q Γ Γ' : Type} [DecidableEq Q]
    (f : Γ → Γ') (g : Γ' → Γ) (M : TM Q Γ) (hg : ∀ x, g (f x) = x)
    (Lp Rp : List Γ') :
    ∀ (n : ℕ) (s : Q) (X Y : List Γ) (a : Γ),
      (∀ i, i ≤ n → ((M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left.length > Lp.length
        ∨ Lp = [])) →
      (∀ i, i ≤ n → ((M.run i ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right.length > Rp.length
        ∨ Rp = [])) →
      ∃ (X' Y' : List Γ),
        (PvsNP.UnivFinS6.mapTM f g M).run n ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩
          = ⟨(M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state, X'.map f ++ Lp,
             f (M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head, Y'.map f ++ Rp⟩
        ∧ (M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left = X' ++ Lp.map g
        ∧ (M.run n ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right = Y' ++ Rp.map g := by
  intro n
  induction n with
  | zero =>
    intro s X Y a hL hR
    exact ⟨X, Y, rfl, rfl, rfl⟩
  | succ n ih =>
    intro s X Y a hL hR
    have hX0 : X = [] → Lp = [] := by
      intro hXnil
      have h0 : ((⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩ : Cfg Q Γ)).left.length > Lp.length
          ∨ Lp = [] := hL 0 (Nat.zero_le _)
      rcases h0 with h | h
      · rw [hXnil] at h
        simp only [List.nil_append, List.length_map] at h
        omega
      · exact h
    have hY0 : Y = [] → Rp = [] := by
      intro hYnil
      have h0 : ((⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩ : Cfg Q Γ)).right.length > Rp.length
          ∨ Rp = [] := hR 0 (Nat.zero_le _)
      rcases h0 with h | h
      · rw [hYnil] at h
        simp only [List.nil_append, List.length_map] at h
        omega
      · exact h
    by_cases hh : M.halted ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩
    · -- 已停机：两侧都不动
      have hc' : (PvsNP.UnivFinS6.mapTM f g M).halted
          ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩ := hh
      refine ⟨X, Y, ?_, ?_, ?_⟩
      · rw [(PvsNP.UnivFinS6.mapTM f g M).run_of_halted hc' (n + 1),
          M.run_of_halted hh (n + 1)]
      · rw [M.run_of_halted hh (n + 1)]
      · rw [M.run_of_halted hh (n + 1)]
    · -- 未停机：走一步，再用归纳假设
      obtain ⟨X₁, Y₁, hA, hB, hC⟩ := mapTM_step_frame f g M hg s X Y a Lp Rp hh hX0 hY0
      have hcfg : (⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩ : Cfg Q Γ)
          = M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩ := by
        rw [← hB, ← hC]
      have hL' : ∀ i, i ≤ n →
          ((M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).left.length > Lp.length ∨ Lp = []) := by
        intro i hi
        have h1 : ((M.run (i + 1) ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).left.length > Lp.length
            ∨ Lp = []) := hL (i + 1) (by omega)
        rw [hcfg]
        exact h1
      have hR' : ∀ i, i ≤ n →
          ((M.run i ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state,
            X₁ ++ Lp.map g, (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head,
            Y₁ ++ Rp.map g⟩).right.length > Rp.length ∨ Rp = []) := by
        intro i hi
        have h1 : ((M.run (i + 1) ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).right.length > Rp.length
            ∨ Rp = []) := hR (i + 1) (by omega)
        rw [hcfg]
        exact h1
      obtain ⟨X₂, Y₂, h2a, h2b, h2c⟩ :=
        ih (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state X₁ Y₁
          (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head hL' hR'
      have hgoal : M.run (n + 1) ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩
          = M.run n ⟨(M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).state, X₁ ++ Lp.map g,
              (M.step ⟨s, X ++ Lp.map g, a, Y ++ Rp.map g⟩).head, Y₁ ++ Rp.map g⟩ :=
        congrArg (fun c => M.run n c) hcfg.symm
      refine ⟨X₂, Y₂, ?_, ?_, ?_⟩
      · show (PvsNP.UnivFinS6.mapTM f g M).run n
            ((PvsNP.UnivFinS6.mapTM f g M).step ⟨s, X.map f ++ Lp, f a, Y.map f ++ Rp⟩) = _
        rw [hA, h2a, ← hgoal]
      · rw [hgoal]
        exact h2b
      · rw [hgoal]
        exact h2c

/-! ## §3 `EngineFrame'`（改正形）与「禁闭 ⇒ 帧引理」的归约

**改正形**：`L` 是**存储序**左帧（`tapeOf` 里要 `reverse` 的那段），右侧带哨兵格 `f6 none`，
并把 `deltaEngine_run` 的前提抄全。`tapeOf` 层等价于「块 `3w` 格改写为
`bitsList w (entryOf U q a)`、锚与右尾一字不动」。 -/

/-- **L115 `EngineFrame` 的改正形**（未证/已归约，见 `engineFrame'_of_confined`）。 -/
def EngineFrame' (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ) : Prop :=
  ∀ (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) (L rest : List Sym6),
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ f6 none :: rest⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 none, rest⟩

/- **锚吃没吃**：末步（`wr q a (3w)`，`dir = stay`）写回 `f6 (dec6 头格)`。
头格是**窗口格或哨兵格**（全在 `f6` 像里）⇒ 写回 = 原值，**锚不被吃**；
若头格真是锚（走穿到左帧/右尾），则被抹成 `f6 none`（`deltaEngine6_step_wr_done_mkA`）。
⇒ 帧引理 = 「头不出窗口」，没有别的。 -/

/-- **★ 归约**：只要投影机上头**不出窗口**（左 `> |L|`、右 `> |rest|`，两条长度条件），
`EngineFrame'` 成立。剩下的唯一义务就是 §4 的 `EngineConfined`。 -/
theorem engineFrame'_of_confined {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent))
    (he' : EntFits w (entryOf U q a)) (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w)
    (L rest : List Sym6)
    (hLc : ∀ i, i ≤ 7 * w + 3 →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩).left.length
          > L.length ∨ L = [])
    (hRc : ∀ i, i ≤ 7 * w + 3 →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩).right.length
          > rest.length ∨ rest = []) :
    (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6) ++ f6 none :: rest⟩
      = ⟨DSt.haltAccept, ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 none, rest⟩ := by
  obtain ⟨X', Y', h1, h2, h3⟩ :=
    mapTM_run_frame f6 dec6 (deltaEngineTM U w) dec6_f6 L rest (7 * w + 3) (DSt.go1 0)
      [] ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) (some true) hLc hRc
  simp only [List.nil_append, List.map_nil, List.singleton_append, List.append_assoc] at h1 h2 h3
  rw [deltaEngine_run U q a d0 he he' hq ha (L.map dec6) (rest.map dec6)] at h1 h2 h3
  have h2s : (bitsList w (entryOf U q a)).reverse ++ L.map dec6 = X' ++ L.map dec6 := h2
  have h3s : rest.map dec6 = Y' ++ rest.map dec6 := h3
  have hX' : X' = (bitsList w (entryOf U q a)).reverse := (List.append_cancel_right h2s).symm
  have hY' : Y' = [] := List.append_cancel_right h3s.symm
  rw [show (deltaEngine6 U w).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          (bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail.map f6 ++ f6 none :: rest⟩
      = (PvsNP.UnivFinS6.mapTM f6 dec6 (deltaEngineTM U w)).run (7 * w + 3)
        ⟨DSt.go1 0, L, f6 (some true),
          (List.map f6 ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none])) ++ rest⟩ from by
    simp only [deltaEngine6, List.map_append, List.map_cons, List.map_nil, List.append_assoc] <;> rfl]
  rw [h1, hX', hY']
  simp only [List.map_nil, List.nil_append, List.map_reverse]

/-! ## §4 剩下的唯一义务：`EngineConfined`（头不出窗口）

`EngineConfined` = 投影机（`deltaEngineTM U w`）跑 `7w+3` 步期间，头的左右**都不出窗口**：
左 ≥ `|L|`（不穿左帧）、右 ≥ `|rest|`（不穿右尾，即最多踩到哨兵格）。
由 §3，`EngineConfined → EngineFrame'`，**没有别的缺口**。

卡在哪一相（人工分析，未机检）：
* **左**：唯一左移相是 `back q a r`，进入时 `r = 2w`、位置 = `2w`，每步 `r -= 1`、位置 `-= 1`，
  不变量「位置 = `r`」⇒ 恰好回到位置 `0`（窗口首格）就转 `wr`，**不会到 `-1`**。
  需要机检的是「`back` 相：位置 = `r`」（含 `r = 0 → wr`）与 `go1/go2` 相里 `c < w` 的计数器界。
* **右**：唯一可能越界的是 `wr q a t` 的末步 `t = 3w`，它 `dir = stay`（`delta_wr_done`），
  位置恰在哨兵格 `3w` 上、**不前进**；`wr` 相其余步 `t < 3w` 都右移且 `t` 递增，位置 = `t ≤ 3w`。
* 两相都只需要**位置 = 计数器**这一条不变量（相位引理里已隐式用过），
  这就是 L115 NOTES §4 里写的「窗口位置由相位引理给」的确切含义。 -/

/-- **禁闭条件**（未证；本卡只把它精确写下来，供下一卡证）。 -/
def EngineConfined (k w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3) (d0 : ℕ) : Prop :=
  ∀ (he : EntFits w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)) (he' : EntFits w (entryOf U q a))
    (hq : (q : ℕ) + 2 < w) (ha : (a : ℕ) + 2 < w) (L rest : List Sym6),
    (∀ i, i ≤ 7 * w + 3 →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩).left.length
          > L.length ∨ L = []) ∧
    (∀ i, i ≤ 7 * w + 3 →
      ((deltaEngineTM U w).run i ⟨DSt.go1 0, L.map dec6, some true,
        ((bitsList w (⟨(q : ℕ), (a : ℕ), d0⟩ : Ent)).tail ++ [none]) ++ rest.map dec6⟩).right.length
          > rest.length ∨ rest = [])

/-- **`EngineConfined → EngineFrame'`**（本卡的主交付：缺口只剩禁闭）。 -/
theorem engineFrame'_of_engineConfined {k w : ℕ} (U : TM (Fin k) (Fin 3)) (q : Fin k)
    (a : Fin 3) (d0 : ℕ) (h : EngineConfined k w U q a d0) : EngineFrame' k w U q a d0 := by
  intro he he' hq ha L rest
  exact engineFrame'_of_confined U q a d0 he he' hq ha L rest (h he he' hq ha L rest).1
    (h he he' hq ha L rest).2

end UnivEngineFrame
end PvsNP

#print axioms PvsNP.UnivEngineFrame.engineFrame_proj
#print axioms PvsNP.UnivEngineFrame.mapTM_step_frame
#print axioms PvsNP.UnivEngineFrame.mapTM_run_frame
#print axioms PvsNP.UnivEngineFrame.engineFrame'_of_confined
#print axioms PvsNP.UnivEngineFrame.engineFrame'_of_engineConfined
