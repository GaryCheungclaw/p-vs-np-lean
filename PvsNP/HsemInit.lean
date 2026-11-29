import PvsNP.HSemAssembly

/-!
# T31 · `hsem` 装配到底用到 `hflip` 的哪一部分？（答案：只要「跑到 `reject` 态」，不要带子形状）

## 1. 审账（`hflip` 在装配里的实际用处）

`HSemAssembly.hsem_of_device` 把 `hflip` 整条 `↔` 交给 `SelfRefSem.hsem_of_loop_layer`，
后者只在一处消费它：`SelfRefSem.loopSem_iff_exists_otm`（`SelfRefSem.lean:141-161`）。

| 方向 | 代码 | 用到的内容 |
|---|---|---|
| `LoopSem → OtmAccept` | `(hflip s hlen).1 ⟨t, hbody⟩` | 由**逐字** `B.run t (homeAt B.start s) = homeAt B.reject s` **只取状态** `= B.reject` |
| `OtmAccept → LoopSem` | `obtain ⟨t, ht⟩ := (hflip y hy).2 hacc` | 由 `OtmAccept` 得到**一次真实的 `reject` 停机**（`ht` 是逐字等式，但后续 `loop_*` 引理只用 `ht` 喂 `loop_head_run_reject`，那里确实要逐字等式） |

所以：**没有任何一处需要「带子逐字回到 `homeAt`」这个内容本身**——需要的是
「存在一次停在 `B.reject` 的运行」。而 `DeviceLayer` 自带 `hD.1 : ∀ m, InnerOK B m (bb m)`，
`InnerOK.clean : CleanHaltsB` 已经保证「首次干净停机时带子逐字回原位」。于是：

> **状态级 `reject` ⟹ 逐字 `homeAt B.reject`**（`config_of_state_reject`，本文件 §2）。

结论：`hflip` 可以整体换成**状态级**版本 `hS`（本文件 `MinimalFlipState`），
即 `hsem` 的语义前提只剩「内层机跑到 `reject` 态 ⟺ OTM 接受」，
**既不需要带子形状，也不需要 `¬OtmAccept`（「永不到 accept」）那种弱写法**。

顺带钉死一个坑：`UniversalSim.ComplementDeciderInit`（`accept` 态 ⟺ `¬OtmAccept`）
**不能**直接替换 `hflip`。因为 `OtmAccept → LoopSem` 那一步要的是「真的停在 `reject`」，
而「从不到 `accept`」允许机器**永远跑下去**（不停在 `reject`）。这就是缺口的精确内容：
不是带子形状（那是 T30 已证死的伪桥），而是**补判定器必须停在 `reject` 而不是「永不 accept」**。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace HsemInit

open TM
open Polynomial
open PvsNP.CandZone

variable {Qb : Type} [DecidableEq Qb]

/-! ## 2. 状态级 `reject` ⟹ 逐字 `homeAt B.reject`（`InnerOK` 把「首次干净停机」的带子形状送给我们）

`InnerOK.clean` 给：某个 `t₁ ≤ b`，`B.run t₁ = homeAt accept s ∨ = homeAt reject s`，且此前不停。
若某刻 `t` 状态已是 `reject`：

* `t₁ ≤ t`：`t₁` 已停机 ⇒ 轨迹冻结；若 `t₁` 落在 `accept`，则 `t` 也是 `accept`，与 `reject` 冲突，
  故落在 `reject`，冻结即得；
* `t < t₁`：`t` 停在 `reject` ⇒ 也停机 ⇒ 轨迹从 `t` 冻结到 `t₁`，反推 `run t = run t₁`。 -/
theorem config_of_state_reject (B : TM Qb (Option Bool)) {m b : ℕ}
    (h : EnumLoop.InnerOK B m b) {s : List Bool} (hs : s.length = m) {t : ℕ}
    (ht : (B.run t (EnumLoop.homeAt B.start s)).state = B.reject) :
    B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s := by
  obtain ⟨t₁, -, hdisj, -⟩ := h.clean s hs
  have hhalt₁ : B.halted (B.run t₁ (EnumLoop.homeAt B.start s)) := by
    rcases hdisj with h' | h'
    · exact Or.inl (by rw [h']; exact EnumLoop.homeAt_state_self B.accept s)
    · exact Or.inr (by rw [h']; exact EnumLoop.homeAt_state_self B.reject s)
  rcases le_total t₁ t with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have hst : B.run (t₁ + k) (EnumLoop.homeAt B.start s)
        = B.run t₁ (EnumLoop.homeAt B.start s) := by
      rw [TM.run_add, TM.run_of_halted B hhalt₁]
    rw [hst] at ht
    rcases hdisj with h' | h'
    · exfalso
      rw [h', EnumLoop.homeAt_state_self] at ht
      exact h.ne ht
    · exact hst.trans h'
  · -- 本支目标不含 `t₁`（`t` 与 `t₁` 互换的那支），只需把 `t₁` 一侧的 `hdisj` 拉回 `t`
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    subst hk
    have hhalt : B.halted (B.run t (EnumLoop.homeAt B.start s)) := Or.inr ht
    have hst : B.run (t + k) (EnumLoop.homeAt B.start s)
        = B.run t (EnumLoop.homeAt B.start s) := by
      rw [TM.run_add, TM.run_of_halted B hhalt]
    rw [hst] at hdisj
    rcases hdisj with h' | h'
    · exfalso
      rw [h', EnumLoop.homeAt_state_self] at ht
      exact h.ne ht
    · exact h'

/-! ## 3. 状态级翻转下的环语义

`SelfRefSem.loopSem_iff_exists_otm` 的逐字复制，但把 `hflip` 换成 `hS`：
唯一新增的两步都是 §2 与 `homeAt_state_self`。 -/

/-- **`LoopSem` ⟺ 存在长度 `m` 的 OTM 接受证书**（前提：每候选 `InnerOK` + **状态级**翻转 `hS`）。 -/
theorem loopSem_iff_exists_otm_state (B : TM Qb (Option Bool)) (j m : ℕ)
    (hb : ∃ b : ℕ, EnumLoop.InnerOK B m b)
    (hS : ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
        ↔ SelfRefSem.OtmAccept j s)) :
    SelfRefSem.LoopSem B m ↔ ∃ y : List Bool, y.length = m ∧ SelfRefSem.OtmAccept j y := by
  obtain ⟨b, h⟩ := hb
  rw [SelfRefSem.loopSem_iff_exists_reject_candidate B h]
  constructor
  · rintro ⟨k, t, s, hk, hinc, hbody⟩
    have hlen : s.length = m := by
      have := Count.incN_length k (List.replicate m false) s hinc
      simpa using this
    exact ⟨s, hlen, (hS s hlen).1
      ⟨t, by rw [hbody]; exact EnumLoop.homeAt_state_self B.reject s⟩⟩
  · rintro ⟨y, hy, hacc⟩
    obtain ⟨t, ht⟩ := (hS y hy).2 hacc
    obtain ⟨k, hk, hinc⟩ := SelfRefSem.incN_complete hy
    exact ⟨k, t, y, hk, hinc, config_of_state_reject B h hy ht⟩

/-! ## 4. 主定理：`DeviceLayer` + **状态级**翻转 ⇒ `HSem`（无 `FlipAccept`） -/

/-- **`hsem`（状态级版本）**：`DeviceLayer` + `hS`（跑到 `reject` 态 ⟺ OTM 接受）⇒ `HSem`。
`hS` 只谈状态，不谈带子；`FlipAccept`（逐字 `homeAt` 返回）不再需要。 -/
theorem hsem_of_device_init {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (bb : ℕ → ℕ)
    (hS : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
        ↔ SelfRefSem.OtmAccept j s))
    (hD : PvsNP.HSemAssembly.DeviceLayer M T B q bb) :
    SelfRefSem.HSem j q M T := by
  rw [SelfRefSem.hsem_iff_enumSem]
  intro x
  rw [PvsNP.HSemAssembly.hdev_of_device_layer M T B bb hD x]
  exact loopSem_iff_exists_otm_state B j (q.eval x.length)
    ⟨bb (q.eval x.length), hD.1 (q.eval x.length)⟩ (hS (q.eval x.length))

/-- **推论（逐字版 ⟹ 状态版）**：在 `InnerOK` 下，`hflip`（逐字 `homeAt` 返回）是 `hS` 的特例，
所以 `hsem_of_device_init` 严格推广了 `HSemAssembly.hsem_of_device`。 -/
theorem hstate_of_hflip {j : ℕ} {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept j s)) :
    ∀ m b : ℕ, EnumLoop.InnerOK B m b → ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, (B.run t (EnumLoop.homeAt B.start s)).state = B.reject)
        ↔ SelfRefSem.OtmAccept j s) := by
  intro m b h s hs
  constructor
  · rintro ⟨t, ht⟩
    exact (hflip m s hs).1 ⟨t, config_of_state_reject B h hs ht⟩
  · intro hacc
    obtain ⟨t, ht⟩ := (hflip m s hs).2 hacc
    exact ⟨t, by rw [ht]; exact EnumLoop.homeAt_state_self B.reject s⟩

/-- **同一条装配线的两种前提**：`hflip ⇒ hS`，故新定理覆盖旧的 `hsem_of_device`。 -/
theorem hsem_of_device_via_hflip {j : ℕ} {q : ℕ[X]} {k K : ℕ} (M : TM (Fin k) (Fin K))
    (T : List Bool → ℕ) {Qb : Type} [DecidableEq Qb] (B : TM Qb (Option Bool))
    (bb : ℕ → ℕ)
    (hflip : ∀ m : ℕ, ∀ s : List Bool, s.length = m →
      ((∃ t : ℕ, B.run t (EnumLoop.homeAt B.start s) = EnumLoop.homeAt B.reject s)
        ↔ SelfRefSem.OtmAccept j s))
    (hD : PvsNP.HSemAssembly.DeviceLayer M T B q bb) :
    SelfRefSem.HSem j q M T := by
  refine hsem_of_device_init M T B bb ?_ hD
  intro m s hs
  exact hstate_of_hflip B hflip m (bb m) (hD.1 m) s hs

end HsemInit
end PvsNP

/-! ## 5. 公理审计 -/
#print axioms PvsNP.HsemInit.config_of_state_reject
#print axioms PvsNP.HsemInit.loopSem_iff_exists_otm_state
#print axioms PvsNP.HsemInit.hsem_of_device_init
#print axioms PvsNP.HsemInit.hstate_of_hflip
#print axioms PvsNP.HsemInit.hsem_of_device_via_hflip
