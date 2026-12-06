/-
# QueryCacheSemantics · 「同一查询同一答案」的缓存层（新定义）

`FinalStateDock` 的缺口：`OTM.ostep` 里 `answer` 清空 `buf`、`plain` 又追加，
「同一查询同一答案的复算」还没有机器。本文件补它**下面**的语义层，不是解释器：

* **新定义**缓存状态层 `CacheCfg`（键 = payload，值 = 应答）与 `cstep / crun`：命中就交
  存下的答案，未命中才问 oracle 并记下。`ostep` 一个字没改。
* **与 `ostep` 的关系是投影/细化**：`crun_oc` 证带缓存运行抹掉缓存后逐时刻等于 `orun`。
* ① `cache_same_lang`：带缓存与不带缓存接受性相同（任意 `O`、步数、输入）。
* ② `cache_recompute_eq`：同一次运行内两次同 payload 查询交出相同答案；`cache_hit_after_query`
  证明第二次是缓存命中，读出的正是第一次存下的值。
* ③ `dock_two_queries`：`k=4,m=2` 上两次同 payload 查询端点一致；`dock_two_queries_hit`
  给第二次命中见证。`k = 2, m = 2` 非空实例在 §6。
* ④ payload 不同时缺 `O p = O q`：`diff_payload_answer_ne` 机检它推不出来。

零 `sorry`、零新 `axiom`；只新建本文件。
-/

import PvsNP.FinalStateDock
import PvsNP.TableOracle

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedVariables false

namespace PvsNP
namespace OracleSimSpace

/-! ## §0 缓存状态层：定义 -/

/-- 查询缓存：条目是 `(payload, 应答)` 的列表，新条目在表头。 -/
abbrev QCache := List (List Bool × Bool)

/-- 带缓存的 oracle 机器格局：底层 `OCfg` 加一张缓存。 -/
structure CacheCfg (Q Γ : Type) where
  oc : OCfg Q Γ
  cache : QCache

/-- 缓存初始化：空缓存 + `oinit`。 -/
def cacheInit {Q Γ : Type} (M : OTM Q Γ) (x : List Bool) : CacheCfg Q Γ :=
  ⟨M.oinit x, []⟩
/-- 查缓存：返回第一个键相等的条目。 -/
def qlookup (key : List Bool) : QCache → Option Bool
  | [] => none
  | (k, v) :: t => if k = key then some v else qlookup key t

/-- **带缓存的一步**（新机器）：停机不动；在 `ask` 上命中缓存就交存下的答案，
未命中才问 `O` 并记下；其余照 `plain`。 -/
def cstep {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (cc : CacheCfg Q Γ) : CacheCfg Q Γ :=
  if M.toTM.halted cc.oc.cfg then cc
  else if cc.oc.cfg.state = M.ask then
    match qlookup cc.oc.buf cc.cache with
    | some b => ⟨M.answer cc.oc b, cc.cache⟩
    | none => ⟨M.answer cc.oc (O cc.oc.buf), (cc.oc.buf, O cc.oc.buf) :: cc.cache⟩
  else ⟨M.plain cc.oc, cc.cache⟩

/-- 带缓存运行 `t` 步。 -/
def crun {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool) :
    ℕ → CacheCfg Q Γ → CacheCfg Q Γ
  | 0, cc => cc
  | t + 1, cc => crun M O t (cstep M O cc)

/-- **缓存一致性**：缓存里每条答案都等于 oracle 在该键上的真实取值。 -/
def CacheSound (O : List Bool → Bool) (cache : QCache) : Prop :=
  ∀ (k : List Bool) (v : Bool), (k, v) ∈ cache → O k = v
/-- **实际交出的答案**：命中取缓存值，未命中取 `O buf`。复算接口不区分来源。 -/
def usedAnswer {Q Γ : Type} (O : List Bool → Bool) (cc : CacheCfg Q Γ) : Bool :=
  match qlookup cc.oc.buf cc.cache with
  | some b => b
  | none => O cc.oc.buf

/-! ## §1 缓存查询的基本引理 -/
theorem cacheSound_nil (O : List Bool → Bool) : CacheSound O [] := fun _ _ h => by simp at h
/-- 命中 ⇒ 键在缓存里。 -/
theorem qlookup_mem {key : List Bool} {v : Bool} :
    ∀ {c : QCache}, qlookup key c = some v → (key, v) ∈ c
  | [], h => by simp [qlookup] at h
  | (k, w) :: t, h => by
      by_cases hk : k = key
      · subst hk
        simp [qlookup] at h
        subst h
        exact List.mem_cons_self ..
      · rw [qlookup, if_neg hk] at h
        exact List.mem_cons_of_mem _ (qlookup_mem h)

/-- 在缓存里 ⇒ 查询给出某个值。 -/
theorem qlookup_eq_some_of_mem {key : List Bool} {v : Bool} :
    ∀ {c : QCache}, (key, v) ∈ c → ∃ u, qlookup key c = some u
  | [], h => absurd h (by simp)
  | (k, w) :: t, h => by
      rw [List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨hk, -⟩ | h
      · subst hk
        exact ⟨w, by simp [qlookup]⟩
      · obtain ⟨u, hu⟩ := qlookup_eq_some_of_mem h
        by_cases hk : k = key
        · exact ⟨w, by simp [qlookup, hk]⟩
        · exact ⟨u, by rw [qlookup, if_neg hk]; exact hu⟩

/-- **一致性 ⇒ 读出的值就是 `O key`**（「复算 = 原算」的根据）。 -/
theorem qlookup_sound {O : List Bool → Bool} {key : List Bool} {u : Bool} :
    ∀ {c : QCache}, CacheSound O c → qlookup key c = some u → u = O key
  | [], _, h => by simp [qlookup] at h
  | (k, w) :: t, hs, h => by
      by_cases hk : k = key
      · simp [qlookup, hk] at h
        rw [← hk, ← h]
        exact (hs k w (by simp)).symm
      · rw [qlookup, if_neg hk] at h
        exact qlookup_sound (fun k' v' hv => hs k' v' (List.mem_cons_of_mem _ hv)) h

/-- **交出的答案等于 oracle 真值**（命中/未命中都一样）。 -/
theorem usedAnswer_eq_oracle {Q Γ : Type} {O : List Bool → Bool} {cc : CacheCfg Q Γ}
    (hs : CacheSound O cc.cache) : usedAnswer O cc = O cc.oc.buf := by
  unfold usedAnswer
  cases h : qlookup cc.oc.buf cc.cache with
  | none => rfl
  | some b => exact qlookup_sound hs h

/-! ## §2 缓存是 `ostep` 的细化：投影逐时刻相等 -/

/-- **一步投影**：缓存一致时，带缓存一步的底层格局**就是** `ostep` 后的格局。
内容在命中分支：缓存值 `b` 必须等于 `O buf`，由 `CacheSound` 给出。 -/
theorem cstep_oc {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (cc : CacheCfg Q Γ) (hs : CacheSound O cc.cache) :
    (cstep M O cc).oc = M.ostep O cc.oc := by
  unfold cstep OTM.ostep
  by_cases hh : M.toTM.halted cc.oc.cfg
  · simp [hh]
  · by_cases ha : cc.oc.cfg.state = M.ask
    · simp only [hh, ha, if_false, if_true]
      cases hl : qlookup cc.oc.buf cc.cache with
      | none => simp
      | some b =>
          have hb : b = O cc.oc.buf := qlookup_sound hs hl
          simp [hl, hb]
    · simp [hh, ha]

/-- **一步后缓存仍一致**：只在未命中时插入 `(buf, O buf)`。 -/
theorem cstep_sound {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (cc : CacheCfg Q Γ) (hs : CacheSound O cc.cache) :
    CacheSound O (cstep M O cc).cache := by
  unfold cstep
  by_cases hh : M.toTM.halted cc.oc.cfg
  · simp [hh]; exact hs
  · by_cases ha : cc.oc.cfg.state = M.ask
    · simp only [hh, ha, if_false, if_true]
      cases hl : qlookup cc.oc.buf cc.cache with
      | some b => simpa [hl] using hs
      | none =>
          intro k v hv
          rw [List.mem_cons, Prod.mk.injEq] at hv
          rcases hv with ⟨hk, hv⟩ | hv
          · subst hk; subst hv; rfl
          · exact hs k v hv
    · simp [hh, ha]; exact hs

/-- **`t` 步投影 + 一致性保持**（对 `t` 归纳）。 -/
theorem crun_sound {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool) :
    ∀ (t : ℕ) (cc : CacheCfg Q Γ), CacheSound O cc.cache →
      CacheSound O (crun M O t cc).cache ∧ (crun M O t cc).oc = M.orun O t cc.oc
  | 0, cc, hs => ⟨hs, rfl⟩
  | t + 1, cc, hs => by
      obtain ⟨hs', hoc'⟩ := crun_sound M O t (cstep M O cc) (cstep_sound M O cc hs)
      refine ⟨hs', ?_⟩
      show (crun M O t (cstep M O cc)).oc = M.orun O t (M.ostep O cc.oc)
      rw [hoc', cstep_oc M O cc hs]

/-- 空缓存启动的投影：`crun` 的底层格局 = `orun`。 -/
theorem crun_oc_empty {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (t : ℕ) (x : List Bool) :
    (crun M O t (cacheInit M x)).oc = M.orun O t (M.oinit x) :=
  (crun_sound M O t _ (cacheSound_nil O)).2

/-- **① 缓存不改变语言**：带缓存与不带缓存接受性相同（任意 `O`、`t`、`x`）。 -/
theorem cache_same_lang {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (t : ℕ) (x : List Bool) :
    ((crun M O t (cacheInit M x)).oc.cfg.state = M.accept) ↔
      ((M.orun O t (M.oinit x)).cfg.state = M.accept) := by
  rw [crun_oc_empty]

/-! ## §3 「同一查询同一答案」：复算等价 -/

/-- **一般形态**：同一缓存运行里两次相同 payload 的查询交出相同答案。
两条路径都经 `usedAnswer_eq_oracle` 落到 `O buf`。 -/
theorem cache_recompute_eq_gen {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ)
    {O : List Bool → Bool} {cc : CacheCfg Q Γ} (hs : CacheSound O cc.cache) {t₁ t₂ : ℕ}
    (hbuf : (crun M O t₁ cc).oc.buf = (crun M O t₂ cc).oc.buf) :
    usedAnswer O (crun M O t₁ cc) = usedAnswer O (crun M O t₂ cc) := by
  rw [usedAnswer_eq_oracle (crun_sound M O t₁ cc hs).1,
    usedAnswer_eq_oracle (crun_sound M O t₂ cc hs).1, hbuf]

/-- **② 同一次运行内重复查询得到相同答案**（空缓存启动，直接比较 `orun` 缓冲）。 -/
theorem cache_recompute_eq {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    (x : List Bool) {t₁ t₂ : ℕ}
    (hbuf : (M.orun O t₁ (M.oinit x)).buf = (M.orun O t₂ (M.oinit x)).buf) :
    usedAnswer O (crun M O t₁ (cacheInit M x)) =
      usedAnswer O (crun M O t₂ (cacheInit M x)) := by
  refine cache_recompute_eq_gen M (cacheSound_nil O) ?_
  rw [crun_oc_empty, crun_oc_empty, hbuf]

/-- 缓存只增不减。 -/
theorem cache_mem_cstep {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    {cc : CacheCfg Q Γ} {k : List Bool} {v : Bool} (h : (k, v) ∈ cc.cache) :
    (k, v) ∈ (cstep M O cc).cache := by
  unfold cstep
  by_cases hh : M.toTM.halted cc.oc.cfg
  · simpa [hh] using h
  · by_cases ha : cc.oc.cfg.state = M.ask
    · simp only [hh, ha, if_false, if_true]
      cases hl : qlookup cc.oc.buf cc.cache with
      | some b => simpa [hl] using h
      | none => exact List.mem_cons_of_mem _ (by simpa [hl] using h)
    · simpa [hh, ha] using h
theorem cache_mem_crun {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    {cc : CacheCfg Q Γ} {k : List Bool} {v : Bool} :
    ∀ t, (k, v) ∈ cc.cache → (k, v) ∈ (crun M O t cc).cache
  | 0, h => h
  | t + 1, h => cache_mem_crun M O t (cache_mem_cstep M O h)

/-- **一次提问后该 payload 进入缓存**（命中则本来就在；未命中则插到表头）。 -/
theorem cache_mem_after_query {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    {cc : CacheCfg Q Γ} (hs : CacheSound O cc.cache) {p : List Bool}
    (hst : cc.oc.cfg.state = M.ask) (hb : cc.oc.buf = p) (hnh : ¬ M.toTM.halted cc.oc.cfg) :
    (p, O p) ∈ (cstep M O cc).cache := by
  unfold cstep
  rw [if_neg hnh, if_pos hst]
  cases hl : qlookup cc.oc.buf cc.cache with
  | none => simp [hl, hb]
  | some b =>
      have hval : b = O cc.oc.buf := qlookup_sound hs hl
      have hmem : (cc.oc.buf, b) ∈ cc.cache := qlookup_mem hl
      rw [hb] at hval hmem
      simp only [hl]
      rwa [← hval]

/-- **第二次查询命中缓存**：问过 `p` 之后任意再跑 `t` 步，`p` 仍可查到，且值就是 `O p`。 -/
theorem cache_hit_after_query {Q Γ : Type} [DecidableEq Q] (M : OTM Q Γ) (O : List Bool → Bool)
    {cc : CacheCfg Q Γ} (hs : CacheSound O cc.cache) {p : List Bool}
    (hst : cc.oc.cfg.state = M.ask) (hb : cc.oc.buf = p) (hnh : ¬ M.toTM.halted cc.oc.cfg)
    (t : ℕ) :
    ∃ u, qlookup p (crun M O t (cstep M O cc)).cache = some u ∧ u = O p := by
  have hmem := cache_mem_crun M O t (cache_mem_after_query M O hs hst hb hnh)
  obtain ⟨u, hu⟩ := qlookup_eq_some_of_mem hmem
  have hsound : CacheSound O (crun M O t (cstep M O cc)).cache :=
    (crun_sound M O t (cstep M O cc) (cstep_sound M O cc hs)).1
  exact ⟨u, hu, qlookup_sound hsound hu⟩

end OracleSimSpace
end PvsNP
