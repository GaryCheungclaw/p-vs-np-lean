/-
# S2-N121 · 带步数预算的二分谓词（Savitch 抬升的第 (b) 件）

本文件**只新建**，不改任何已存在文件。零 `sorry` / `admit` / 新 `axiom`；
公理只 `propext` / `Classical.choice` / `Quot.sound`（文末 `#print axioms` 自证）。

## 0. 诚实登记（先读这一段）

本文件只做 Savitch 抬升三件里的 **(b)「带时间的二分谓词」**，具体是：

1. 一个**带预算**的游走谓词 `DblT adj k u v`，语义是
   「存在一条长度 **≤ `2^k`** 的游走从 `u` 到 `v`」，并机检它与
   `SavitchCore.WalkLen` 的精确对应 `dblT_iff_walkLen_le`（双向）。
2. 与 `NondetTM.NAccepts` 的接线：`t` 步内接受 ⇒ 存在一个接受格局编码 `v` 使
   `DblT (log₂ (t+1) + 1) … v` 成立；并给出**恰在预算 `2^k` 上**的完整 `↔`。
3. 预算单调性 `dblT_mono`（后面做空间账要用）。

**没有**的东西（别拿它吹）：

- **没有那台真机（(c)）**：本文件不含「递归枚举中点」的 `TM` 转移表，
  也不证明「这台机器只花 `O(k · log n)` 空间」。§7 只是把图论谓词接上语法层。
- **没有逐格局的空间账**：不含 `Cfg.space` 的逐步记账，不含 `doublingSpace` 到真机的翻译。
- **没有格局编码的构造**：`enc` / `dec` 仍是 `NondetTM` 里的参数；`hdec` 是前提。
- 因此**不能**据此声称 Savitch 定理的机器版或 `NP ⊆ PSPACE`。

## 1. 形状勘察（先把「≤ 还是恰」算清楚）

交接卡里的递归定义是

```
DblT 0       u v = (u = v) ∨ (v ∈ adj u)
DblT (k + 1) u v = ∃ w, DblT k u w ∧ DblT k w v
```

`k = 0` 覆盖长度 `{0, 1}`，`k + 1` 把两个 `k` 层游走拼起来，最长 `2^k + 2^k = 2^(k+1)`。
**它不是「恰 `2^k`」，而是「≤ `2^k`」**：底层有长度 `0` 的空游走，拼接后长度可以「填不满」。

在 `/tmp` 用穷举验证过（2、3 个顶点的**全部**有向图 × `k = 0..3` × 全部 `(u, v)`，
共 18,688 个用例）：`DblT k u v ↔ (存在长度 ≤ 2^k 的游走 u → v)` **0 处不符**。
所以卡里的定义是**对的**，本文件照用。

⚠️ 一个额外事实：`DblT` 与 `SavitchCore.Dbl` 是**同一个递归定义**（只是换了个名字）。
本文件仍**独立**证明 `DblT ↔ (∃ L ≤ 2^k, WalkLen)`（不靠 `Dbl` 的现成定理），
同时留一条 `dblT_iff_dbl` 的桥，方便下游复用老定理。

## 2. 结论清单

| 定理 | 内容 |
|---|---|
| `dblT_iff_walkWithin` | `DblT adj k u v ↔ ∃ L ≤ 2^k, WalkLen adj u v L`（核心，双向） |
| `dblT_iff_walkLen_le` | 同上（卡里要求的形状，去掉中间谓词） |
| `dblT_refl` | `DblT adj k u u`（空游走，任意 `k`） |
| `dblT_succ` / `dblT_mono` | 预算单调：`k ≤ k'` ⇒ `DblT k ⊆ DblT k'` |
| `naccepts_within_budget` | `M.NAccepts x t` ⇒ 存在接受编码 `v`，`DblT (log₂(t+1)+1)` 命中 |
| `naccepts_budget_iff` | `M.NAccepts x (2^k) ↔ ∃ v, DblT k init v ∧ AcceptVertex v`（完整 `↔`） |

## 3. 边界约定（§8 逐条 `example` 钉住）

- `k = 0`：`DblT 0 u v` 只到「自己或邻居」（长度 ≤ `1 = 2^0`）。
- `u = v`：长度 `0` 的空游走算，所以 `DblT k u u` 恒真。
- `adj u = []`：`DblT 0 u v ↔ u = v`（孤立点出不去）。
- `2^0 = 1`：`dblT_iff_walkLen_le` 在 `k = 0` 时退化为 `L ≤ 1`。
-/

import PvsNP.NondetTM
import Mathlib.Tactic

namespace PvsNP

/-! ## §1 两个谓词：语义版 `WalkWithin` 与递归版 `DblT` -/

/-- **语义版预算谓词**：存在长度 `≤ B` 的游走从 `u` 到 `v`。
这就是「`B` 步预算内可达」的字面意思，后面所有对应都归到它。 -/
abbrev WalkWithin (adj : ℕ → List ℕ) (B u v : ℕ) : Prop :=
  ∃ L : ℕ, L ≤ B ∧ WalkLen adj u v L

/-- **递归版二分谓词（带预算）**：`DblT adj k u v` 表示 `u → v` 有长度 `≤ 2^k` 的游走。
`k = 0` 退化成「`u = v` 或一条边」；每上一层把长度预算翻倍。
（与 `SavitchCore.Dbl` 同一定义；本文件独立证明对应。） -/
def DblT (adj : ℕ → List ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v ∨ v ∈ adj u
  | k + 1, u, v => ∃ w, DblT adj k u w ∧ DblT adj k w v

/-! ### §1.1 语义版的即时性质（边界 + 单调） -/

/-- `WalkWithin` 展开形式（`abbrev` 下定义等价，这里留个命名入口）。 -/
theorem walkWithin_iff (adj : ℕ → List ℕ) (B u v : ℕ) :
    WalkWithin adj B u v ↔ ∃ L : ℕ, L ≤ B ∧ WalkLen adj u v L := Iff.rfl

/-- 预算变大，可达集合变大。 -/
theorem walkWithin_mono (adj : ℕ → List ℕ) {B B' u v : ℕ} (h : B ≤ B')
    (hw : WalkWithin adj B u v) : WalkWithin adj B' u v := by
  obtain ⟨L, hL, hLw⟩ := hw
  exact ⟨L, le_trans hL h, hLw⟩

/-- **`B = 0` 的边界**：只有长度 `0` 的游走，即 `u = v`。 -/
theorem walkWithin_zero_iff (adj : ℕ → List ℕ) (u v : ℕ) :
    WalkWithin adj 0 u v ↔ u = v := by
  constructor
  · rintro ⟨L, hL, hw⟩
    have hL0 : L = 0 := Nat.le_zero.1 hL
    subst hL0
    exact ((walkLen_zero_iff adj u v).1 hw).symm
  · intro h
    subst h
    exact ⟨0, le_rfl, [], rfl, rfl⟩

/-! ## §2 递归版的基本结构 -/

/-- **`k = 0` 的边界**：`DblT 0` 就是长度 ≤ 1 的游走。 -/
theorem dblT_zero_iff (adj : ℕ → List ℕ) (u v : ℕ) :
    DblT adj 0 u v ↔ u = v ∨ v ∈ adj u := Iff.rfl

/-- **`k + 1` 的展开**：两个 `k` 层游走在中间点 `w` 拼接。 -/
theorem dblT_succ_iff (adj : ℕ → List ℕ) (k u v : ℕ) :
    DblT adj (k + 1) u v ↔ ∃ w, DblT adj k u w ∧ DblT adj k w v := Iff.rfl

/-- **自反**：空游走，`DblT k u u` 对任意 `k`。 -/
theorem dblT_refl (adj : ℕ → List ℕ) (u : ℕ) : ∀ k : ℕ, DblT adj k u u
  | 0 => Or.inl rfl
  | k + 1 => ⟨u, dblT_refl adj u k, dblT_refl adj u k⟩

/-- **预算加一层**：`DblT k` ⇒ `DblT (k+1)`（用终点 `v` 自己当拼接点）。 -/
theorem dblT_succ (adj : ℕ → List ℕ) {k u v : ℕ} (h : DblT adj k u v) :
    DblT adj (k + 1) u v :=
  ⟨v, h, dblT_refl adj v k⟩

/-! ## §3 二分 ⇒ 预算游走（`DblT` 给出长度 ≤ `2^k` 的游走） -/

/-- **前向**：`DblT k u v` ⇒ 存在长度 `≤ 2^k` 的游走。用 `walkTo_append` 拼两段。 -/
theorem walkWithin_of_dblT (adj : ℕ → List ℕ) :
    ∀ (k u v : ℕ), DblT adj k u v → WalkWithin adj (2 ^ k) u v
  | 0, u, v, h => by
      rcases h with h | hv
      · -- `u = v`：长度 0 的空游走
        subst h
        exact ⟨0, by norm_num, [], rfl, rfl⟩
      · -- `v ∈ adj u`：长度 1 的一步
        exact ⟨1, by norm_num, [v], rfl, ⟨hv, rfl⟩⟩
  | k + 1, u, v, h => by
      obtain ⟨w, h1, h2⟩ := h
      obtain ⟨L1, hL1, r1, hr1, hw1⟩ := walkWithin_of_dblT adj k u w h1
      obtain ⟨L2, hL2, r2, hr2, hw2⟩ := walkWithin_of_dblT adj k w v h2
      refine ⟨L1 + L2, ?_, r1 ++ r2, by rw [List.length_append, hr1, hr2], ?_⟩
      · have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
        omega
      · exact (walkTo_append adj u r1 r2 v).2 ⟨w, hw1, hw2⟩

/-! ## §4 预算游走 ⇒ 二分（长度 ≤ `2^k` 的游走可判为 `DblT`） -/

/-- **后向**：长度 `≤ 2^k` 的游走 ⇒ `DblT k u v`。
超出半预算就 `walkLen_split` 在 `2^k` 处劈开；否则把整段塞进一侧、另一侧取空游走。 -/
theorem dblT_of_walkWithin (adj : ℕ → List ℕ) :
    ∀ (k u v : ℕ), WalkWithin adj (2 ^ k) u v → DblT adj k u v
  | 0, u, v, h => by
      obtain ⟨L, hL, hw⟩ := h
      have hL1 : L ≤ 1 := by simpa using hL
      interval_cases L
      · exact Or.inl ((walkLen_zero_iff adj u v).1 hw).symm
      · exact Or.inr ((walkLen_one_iff adj u v).1 hw)
  | k + 1, u, v, h => by
      obtain ⟨L, hL, hw⟩ := h
      by_cases hLk : L ≤ 2 ^ k
      · -- 整段落在半预算内：终点当拼接点，另一段走空游走
        exact ⟨v, dblT_of_walkWithin adj k u v ⟨L, hLk, hw⟩, dblT_refl adj v k⟩
      · -- 超出半预算：在 `2^k` 处劈开
        have hLk' : 2 ^ k ≤ L := le_of_lt (Nat.lt_of_not_le hLk)
        obtain ⟨w, ha, hb⟩ := walkLen_split adj u v L (2 ^ k) hLk' hw
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
        have hL2 : L - 2 ^ k ≤ 2 ^ k := by omega
        exact ⟨w, dblT_of_walkWithin adj k u w ⟨2 ^ k, le_rfl, ha⟩,
                   dblT_of_walkWithin adj k w v ⟨L - 2 ^ k, hL2, hb⟩⟩

/-! ## §5 主对应（双向） -/

/-- **核心对应**：`DblT adj k u v ↔ 存在长度 ≤ 2^k 的游走`。两个方向都机检。 -/
theorem dblT_iff_walkWithin (adj : ℕ → List ℕ) (k u v : ℕ) :
    DblT adj k u v ↔ WalkWithin adj (2 ^ k) u v :=
  ⟨walkWithin_of_dblT adj k u v, dblT_of_walkWithin adj k u v⟩

/-- **交接卡要求的形状**：`DblT adj k u v ↔ ∃ L, L ≤ 2^k ∧ WalkLen adj u v L`。 -/
theorem dblT_iff_walkLen_le (adj : ℕ → List ℕ) (k u v : ℕ) :
    DblT adj k u v ↔ ∃ L : ℕ, L ≤ 2 ^ k ∧ WalkLen adj u v L :=
  dblT_iff_walkWithin adj k u v

/-- **与既有 `Dbl` 的桥**：`DblT` 与 `SavitchCore.Dbl` 是同一个递归谓词
（定义上相等），下游可以拿它把 `Dbl` 的老定理直接搬过来用。 -/
theorem dblT_iff_dbl (adj : ℕ → List ℕ) (k u v : ℕ) :
    DblT adj k u v ↔ Dbl adj k u v := by
  induction k generalizing u v with
  | zero => exact Iff.rfl
  | succ k ih =>
      constructor
      · rintro ⟨w, h1, h2⟩
        exact ⟨w, (ih u w).1 h1, (ih w v).1 h2⟩
      · rintro ⟨w, h1, h2⟩
        exact ⟨w, (ih u w).2 h1, (ih w v).2 h2⟩

/-! ## §6 单调性（后面算空间要用） -/

/-- **预算单调**：`k ≤ k'` ⇒ `DblT k u v` ⇒ `DblT k' u v`。
证法走语义版：`2^k ≤ 2^k'`，同一条 `L ≤ 2^k` 的游走仍满足 `L ≤ 2^k'`。 -/
theorem dblT_mono (adj : ℕ → List ℕ) {k k' u v : ℕ} (h : k ≤ k')
    (hd : DblT adj k u v) : DblT adj k' u v := by
  obtain ⟨L, hL, hLw⟩ := (dblT_iff_walkWithin adj k u v).1 hd
  have hp : 2 ^ k ≤ 2 ^ k' := pow_le_pow_right' (by norm_num : (1 : ℕ) ≤ 2) h
  exact (dblT_iff_walkWithin adj k' u v).2 ⟨L, le_trans hL hp, hLw⟩

/-- **按层递推**的单调（`k` 直接 +1 的特例，写法更轻）。 -/
theorem dblT_mono_succ (adj : ℕ → List ℕ) {k u v : ℕ} (hd : DblT adj k u v) :
    DblT adj (k + 1) u v :=
  dblT_succ adj hd

/-! ## §7 与 `NondetTM.NAccepts` 接上

`enc` / `dec` 是 `NondetTM` 的格局编码参数；`hdec : ∀ c, dec (enc c) = some c` 是唯一前提。
本节给两件事：
1. `t` 步内接受 ⇒ 存在接受格局编码 `v`，在第 `log₂ (t+1) + 1` 层预算里被 `DblT` 命中。
2. **恰在预算 `2^k` 上**的完整 `↔`（时间上界 `t` 与预算 `2^k` 不是一回事，见 §7.3 说明）。 -/

namespace NTM

variable {Q Γ : Type} [DecidableEq Q]
variable (M : NTM Q Γ)
variable {enc : Cfg Q Γ → ℕ} {dec : ℕ → Option (Cfg Q Γ)}

/-- **`NAccepts` 对时间单调**：`t ≤ t'` ⇒ `t` 步内接受仍是 `t'` 步内接受
（见证的 `s ≤ t ≤ t'`）。 -/
theorem naccepts_mono {x : List Bool} {t t' : ℕ} (h : t ≤ t')
    (hacc : M.NAccepts x t) : M.NAccepts x t' := by
  obtain ⟨s, hs, c, hc, ha⟩ := hacc
  exact ⟨s, le_trans hs h, c, hc, ha⟩

/-- **`NAccepts` ⇒ 预算游走（语义版）**：`t` 步内接受 ⇒ 存在接受格局编码 `v`，
从 `enc (init x)` 有长度 `≤ t` 的游走到 `v`。 -/
theorem naccepts_iff_walkWithin (hdec : ∀ c, dec (enc c) = some c)
    (x : List Bool) (t : ℕ) :
    M.NAccepts x t ↔
      ∃ v : ℕ, WalkWithin (cfgAdj M enc dec) t (enc (M.init x)) v ∧
        AcceptVertex M dec v := by
  constructor
  · intro hacc
    obtain ⟨L, hL, c, hacc', hw⟩ := (naccepts_iff_reachable M hdec x t).1 hacc
    exact ⟨enc c, ⟨L, hL, hw⟩, c, hdec c, hacc'⟩
  · rintro ⟨v, ⟨L, hL, hw⟩, c, hvc, hacc⟩
    obtain ⟨c', hv, hc'⟩ := nrun_of_walkLen M hdec (M.init x) hw
    have hcc : c' = c := by
      have h1 : dec v = some c' := by rw [hv]; exact hdec c'
      rw [hvc] at h1
      exact Option.some.inj h1.symm
    rw [hcc] at hc'
    exact naccepts_mono M hL ⟨L, le_rfl, c, hc', hacc⟩

/-- **预算版完整等价（时间上界 = `2^k`）**：
`M` 在 `2^k` 步内接受 `x` ⟺ 存在接受格局编码 `v`，使第 `k` 层 `DblT` 命中 `v`。

⚠️ 为什么不是 `t`：`DblT k` 只保证「存在长度 `≤ 2^k` 的游走」，不保证这条游走
不超过某个更小的 `t`。所以与 `NAccepts` 能做**完整 `↔`** 的，是 `t = 2^k` 这一档。 -/
theorem naccepts_budget_iff (hdec : ∀ c, dec (enc c) = some c)
    (x : List Bool) (k : ℕ) :
    M.NAccepts x (2 ^ k) ↔
      ∃ v : ℕ, DblT (cfgAdj M enc dec) k (enc (M.init x)) v ∧
        AcceptVertex M dec v := by
  rw [naccepts_iff_walkWithin M hdec x (2 ^ k)]
  constructor
  · rintro ⟨v, hw, ha⟩
    exact ⟨v, (dblT_iff_walkWithin (cfgAdj M enc dec) k _ v).2 hw, ha⟩
  · rintro ⟨v, hd, ha⟩
    exact ⟨v, (dblT_iff_walkWithin (cfgAdj M enc dec) k _ v).1 hd, ha⟩

/-- **带 `t` 的前推（交接卡 ③ 的形状）**：`t` 步内接受 ⇒
在第 `log₂ (t+1) + 1` 层（其预算 `2^(log₂(t+1)+1) > t`）里，`DblT` 命中某个接受编码。

只写 `→`：反向会放宽到 `2^k` 步，不是同一个 `t`（见 `naccepts_budget_iff` 的说明）。 -/
theorem naccepts_within_budget (hdec : ∀ c, dec (enc c) = some c)
    (x : List Bool) (t : ℕ) (hacc : M.NAccepts x t) :
    ∃ v : ℕ, DblT (cfgAdj M enc dec) (Nat.log2 (t + 1) + 1) (enc (M.init x)) v ∧
      AcceptVertex M dec v := by
  have hle : t ≤ 2 ^ (Nat.log2 (t + 1) + 1) :=
    le_of_lt (lt_trans (Nat.lt_succ_self t) (lt_pow_log2_succ (t + 1)))
  exact (naccepts_budget_iff M hdec x (Nat.log2 (t + 1) + 1)).1
    (naccepts_mono M hle hacc)

/-- **反向（预算 → 接受）**：若第 `k` 层 `DblT` 命中一个接受格局编码，
则 `M` 在 `2^k` 步内接受。它是 `naccepts_budget_iff` 的一半，单独命名方便调用。 -/
theorem naccepts_of_dblT (hdec : ∀ c, dec (enc c) = some c)
    (x : List Bool) (k : ℕ) {v : ℕ}
    (hd : DblT (cfgAdj M enc dec) k (enc (M.init x)) v)
    (ha : AcceptVertex M dec v) :
    M.NAccepts x (2 ^ k) :=
  (naccepts_budget_iff M hdec x k).2 ⟨v, hd, ha⟩

end NTM

/-! ## §8 边界自检（逐条 `example` 钉住） -/

-- `u = v`：空游走，任意层都真
example (adj : ℕ → List ℕ) (u : ℕ) (k : ℕ) : DblT adj k u u := dblT_refl adj u k

-- `k = 0`：只到「自己或邻居」（长度 ≤ 1 = `2^0`）
example (adj : ℕ → List ℕ) (u v : ℕ) : DblT adj 0 u v ↔ u = v ∨ v ∈ adj u :=
  dblT_zero_iff adj u v

-- `adj u = []`：孤立点出不去，`DblT 0 u v ↔ u = v`
example (adj : ℕ → List ℕ) (u v : ℕ) (h : adj u = []) :
    DblT adj 0 u v ↔ u = v := by
  rw [dblT_zero_iff]; simp [h]

-- `2^0 = 1`：`k = 0` 时对应就是 `L ≤ 1`
example (adj : ℕ → List ℕ) (u v : ℕ) :
    DblT adj 0 u v ↔ ∃ L : ℕ, L ≤ 1 ∧ WalkLen adj u v L := by
  simpa using dblT_iff_walkLen_le adj 0 u v

-- 具体图（复用 `SavitchCore.adjCycle3`：`0 → 1 → 2 → 0`）上真算：
-- `0 → 1 → 2` 是长度 2 的游走，`2 ≤ 2^1 = 2`，故 `DblT 1 0 2` 成立
example : DblT adjCycle3 1 0 2 :=
  ⟨1, by simp [DblT, adjCycle3], by simp [DblT, adjCycle3]⟩

-- 同一图上 `k = 0` 走不到 `0 →* 2`（长度 1 只能到 `1`）
example : ¬ DblT adjCycle3 0 0 2 := by
  simp [DblT, adjCycle3]

-- 语义版与递归版在具体图上对齐：长度 2 的游走确实存在
example : ∃ L : ℕ, L ≤ 2 ^ 1 ∧ WalkLen adjCycle3 0 2 L :=
  ⟨2, by norm_num, [1, 2], rfl, by simp [WalkTo, adjCycle3]⟩

-- 单调性在具体层上的样子：`DblT 1` ⇒ `DblT 2`
example : DblT adjCycle3 2 0 2 :=
  dblT_mono adjCycle3 (by norm_num : (1 : ℕ) ≤ 2) (by
    exact ⟨1, by simp [DblT, adjCycle3], by simp [DblT, adjCycle3]⟩)

-- NAccepts 接线（抽象机上验签名可实例化）
namespace NTM

variable {Q Γ : Type} [DecidableEq Q]

example (M : NTM Q Γ) {enc : Cfg Q Γ → ℕ} {dec : ℕ → Option (Cfg Q Γ)}
    (hdec : ∀ c, dec (enc c) = some c) (x : List Bool) (t : ℕ)
    (hacc : M.NAccepts x t) :
    ∃ v : ℕ, DblT (cfgAdj M enc dec) (Nat.log2 (t + 1) + 1) (enc (M.init x)) v ∧
      AcceptVertex M dec v :=
  naccepts_within_budget M hdec x t hacc

end NTM

/-! ## §9 公理自证 -/

#print axioms walkWithin_mono
#print axioms dblT_refl
#print axioms dblT_succ
#print axioms walkWithin_of_dblT
#print axioms dblT_of_walkWithin
#print axioms dblT_iff_walkWithin
#print axioms dblT_iff_walkLen_le
#print axioms dblT_iff_dbl
#print axioms dblT_mono
#print axioms NTM.naccepts_mono
#print axioms NTM.naccepts_iff_walkWithin
#print axioms NTM.naccepts_budget_iff
#print axioms NTM.naccepts_within_budget
#print axioms NTM.naccepts_of_dblT

end PvsNP
