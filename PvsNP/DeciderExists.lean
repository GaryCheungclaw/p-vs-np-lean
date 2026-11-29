import PvsNP.SpaceEnum
import PvsNP.SpaceBasics
import PvsNP.HFlipReal

/-!
# T21 · 那台判定器 `B` 的存在性：先把「oracle 是哪个函数」钉住

## 0. 判断（先说结论）

**方向选 1（可构造），但存在一个前置的规格问题，本文件把它证成了真定理。**

`hsem` 要的 `B`（`FlipAccept`，`HFlipReal.lean:76`）是「`OtmAccept j` 之补」的全判定器。
`FlipAccept` 的自由参数只有一台普通 `TM`，没有 oracle 槽、没有空间上界，所以
`query_space_unbounded`（只打固定指数子机）管不到它 —— 这点 T19 已说清。
数学上 `B` **是存在的**：`OtmAccept j` 展开是「OTM 在 `p(|s|)` 步内跑完」，每次 oracle 查询
`w ↦ upspaceOracle w` 只需「解 tag → 跑那台机（时间/空间都不设限）」—— 一台通用解释器就能做，
`∃ t` 把天文数字的步数全部吸收。缺的**不是逻辑，是仓库里没有的通用模拟机**（标准定理，不是开放问题）。

但在写「`B` 存在」之前，必须先回答：**`upspaceOracle` 到底是哪个函数？** 本文件给出：

| 定理 | 内容 |
|---|---|
| `upspaceOracle_eq_tagOracle` | 框架的 `upspaceOracle` = `enumSpaceDecider` 那条**任意**枚举诱导的 tag oracle（`rfl`）|
| `upspaceOracleC_eq_tagOracle` | `SpaceEnum` 的**可计算** `upspaceOracleC` = `spaceDeciderOf` 那条枚举的 tag oracle |
| **`tagOracle_enum_dependent`** | **存在两条都满射的枚举，其 tag oracle 是两个不同函数** ✅ |
| **`tagOracle_not_canonical`** | **「PSPACE 的 tag oracle」不是被『满射』这个条件唯一确定的** ✅ |

后果（判断）：`upspaceOracle` 用的是 `Classical.choose` 从「存在满射」里挑出的一支，
仓库没有任何定理说它挑了哪支、也没证它可计算；而唯一可证「由可计算 def 给出」的那支是
`upspaceOracleC`。所以「`B` 对 `upspaceOracle` 存在吗」在这套定义下**不是良定的机器问题**，
能良定地问的是「对 `upspaceOracleC`（= `spaceDeciderOf` 那支）存在吗」。

**正面残留义务（`UniversalSpaceSim`，可验收 `Prop`，不是定理）**：
一台普通 TM 在 tag 上忠实复现 `upspaceOracleC`。它有标准证明（UTM 存在性，图灵 1936），
本仓库尚无形式化。补上它 + 一条「OTM 的 oracle 调用替换成跑 `U`」的组合引理，
即得 `∀ j, ∃ B, FlipAccept B j`。**两条都不与任何已有定理冲突**（T7/T19 都不在射程内）。

判据：零 sorry / admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`（文末 `#print axioms`）。
本文件不改任何已存在 `.lean`。
-/

set_option synthInstance.maxSize 4000
set_option linter.unusedSectionVars false

namespace PvsNP
namespace DeciderExists

open Function
open PvsNP.HFlipReal (FlipAccept)

/-! ## 1. tag oracle：枚举 → 布尔函数 -/

/-- 任意枚举 `e` 诱导的 tag oracle：`tagEncode i x` 上答
「`e i` 在 `x` 上、空间 `|x|^{(e i).d} + (e i).d` 内接受」。
与 `SpaceSim.upspaceOracle` 逐字同款（`@decide` + `Classical.propDecidable`）。 -/
noncomputable def tagOracle (e : ℕ → SpaceDecider) (w : List Bool) : Bool :=
  @decide (∃ i : ℕ, ∃ x : List Bool, w = tagEncode i x ∧
      acceptsInSpace (e i).M x (x.length ^ (e i).d + (e i).d) = true)
    (Classical.propDecidable _)

/-- `tagOracle` 的 `true` 形态（展开）。 -/
theorem tagOracle_true_iff {e : ℕ → SpaceDecider} {w : List Bool} :
    tagOracle e w = true ↔
      ∃ i : ℕ, ∃ x : List Bool, w = tagEncode i x ∧
        acceptsInSpace (e i).M x (x.length ^ (e i).d + (e i).d) = true := by
  classical
  constructor
  · intro h; exact of_decide_eq_true (by simpa [tagOracle] using h)
  · intro h; exact decide_eq_true (by simpa [tagOracle] using h)

/-- **框架的 `upspaceOracle` 就是 `enumSpaceDecider`（`Classical.choose` 挑的**任意**满射）
那条枚举的 tag oracle** —— 逐字相等（`rfl`）。 -/
theorem upspaceOracle_eq_tagOracle :
    upspaceOracle = tagOracle enumSpaceDecider := rfl

/-- Bool 相等 ⟸ 「同真」。 -/
theorem bool_eq_of_true_iff {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- **`upspaceOracleC` = `spaceDeciderOf` 那条可计算枚举的 tag oracle**。
两边由 `SpaceEnum.upspaceOracleC_iff` 给出同一个 `∃` 形式。 -/
theorem upspaceOracleC_eq_tagOracle :
    upspaceOracleC = tagOracle spaceDeciderOf := by
  funext w
  refine bool_eq_of_true_iff ?_
  rw [tagOracle_true_iff, upspaceOracleC_iff]

/-! ## 2. 枚举相对性（真定理）

两条都满射的枚举，其 tag oracle 能不一样：只要它们在第 0 号放了「输入 `[]` 上接受」与
「输入 `[]` 上拒绝」两台不同机器（`tagEncode 0 []` 这个 tag 只能解出 `(0, [])`，
见 `tagEncode_injective`），答案就分叉。 -/

/-- 全收机打包成 `SpaceDecider`（指数 0）。 -/
def accAllSD : SpaceDecider := ⟨2, 2, acceptAllTM, 0⟩

/-- 全拒机打包成 `SpaceDecider`（指数 0）。 -/
def rejAllSD : SpaceDecider := ⟨2, 2, rejectAllTM, 0⟩

/-- 全收机在空输入、预算 `|[]|^0 + 0 = 1` 下答 `true`。 -/
theorem accAllSD_accepts_nil :
    acceptsInSpace accAllSD.M ([] : List Bool) (([] : List Bool).length ^ accAllSD.d + accAllSD.d)
      = true := by
  have hb : ((([] : List Bool).length) ^ accAllSD.d + accAllSD.d) = 1 := by simp [accAllSD]
  rw [hb]
  show TM.acceptsInSpaceBound acceptAllTM ([] : List Bool) 1 (configCount 2 2 1) = true
  refine acceptsInSpaceBound_true_of_halted_accept acceptAllTM [] 1 ?_ ?_ ?_ (configCount 2 2 1)
  · simp [TM.halted, acceptAllTM, TM.init]
  · simp [acceptAllTM, TM.init]
  · simp [TM.init, Cfg.space]

/-- 全拒机在任何输入、任何预算下答 `false`（`SpaceBasics.rejectsAll` 重打包）。 -/
theorem rejAllSD_rejects (x : List Bool) (S : ℕ) :
    acceptsInSpace rejAllSD.M x S = false := by
  simpa [rejAllSD] using rejectsAll x S

/-- 把一台机器塞到 0 号、其后接 `spaceDeciderOf` 的枚举。仍然满射。 -/
def shiftEnum (s₀ : SpaceDecider) : ℕ → SpaceDecider
  | 0 => s₀
  | (n + 1) => spaceDeciderOf n

theorem shiftEnum_surjective (s₀ : SpaceDecider) : Surjective (shiftEnum s₀) := by
  intro s
  obtain ⟨j, hj⟩ := spaceDeciderOf_surjective s
  exact ⟨j + 1, by simp [shiftEnum, hj]⟩

theorem tagOracle_shift_acc_nil :
    tagOracle (shiftEnum accAllSD) (tagEncode 0 []) = true := by
  refine tagOracle_true_iff.mpr ⟨0, [], rfl, ?_⟩
  simpa [shiftEnum, accAllSD] using accAllSD_accepts_nil

theorem tagOracle_shift_rej_nil :
    tagOracle (shiftEnum rejAllSD) (tagEncode 0 []) = false := by
  classical
  have hne : tagOracle (shiftEnum rejAllSD) (tagEncode 0 []) ≠ true := by
    intro h
    rw [tagOracle_true_iff] at h
    obtain ⟨i, x, heq, hacc⟩ := h
    obtain ⟨rfl, rfl⟩ := tagEncode_injective heq.symm
    simpa [shiftEnum, rejAllSD, rejectsAll] using hacc
  exact Bool.eq_false_iff.mpr hne

/-- **枚举相对性（真定理）**：两条满射枚举，其 tag oracle 不同。 -/
theorem tagOracle_enum_dependent :
    ∃ e₁ e₂ : ℕ → SpaceDecider,
      Surjective e₁ ∧ Surjective e₂ ∧ tagOracle e₁ ≠ tagOracle e₂ := by
  refine ⟨shiftEnum accAllSD, shiftEnum rejAllSD,
    shiftEnum_surjective _, shiftEnum_surjective _, ?_⟩
  intro h
  have hw := congrFun h (tagEncode 0 [])
  rw [tagOracle_shift_acc_nil, tagOracle_shift_rej_nil] at hw
  exact Bool.noConfusion hw

/-- **「PSPACE 的 tag oracle」不是被『满射』唯一确定的**：
并非所有满射枚举都给出 `spaceDeciderOf` 那一支（即可计算的那一支）。 -/
theorem tagOracle_not_canonical :
    ¬ ∀ e : ℕ → SpaceDecider, Surjective e → tagOracle e = tagOracle spaceDeciderOf := by
  intro hall
  obtain ⟨e₁, e₂, h1, h2, hne⟩ := tagOracle_enum_dependent
  exact hne ((hall e₁ h1).trans (hall e₂ h2).symm)

/-! ## 3. 残留义务：一台通用模拟机（`Prop` 规格，不是定理） -/

/-- **`hsem`/`FlipAccept` 缺的那台机器**，写成可验收的 `Prop`：

一台普通 TM `U`（带子符号 `Option Bool`，与 `HFlipReal` 同款），在**每个**输入 `w` 上
跑到接受态 ⟺ `upspaceOracleC w = true`。注意：**没有步数上界**（`∃ t` 吸收一切），
也**没有空间上界** —— 这正是 T7/T19 打不到它的原因。

它有标准证明（通用图灵机；`w` 是 tag 时解码后跑对应机器），本仓库无形式化。
补上它 + 「OTM 的 oracle 调用替换成跑 `U`」的组合引理 ⇒ 对任何 `j` 都有 `∃ B, FlipAccept B j`。 -/
def UniversalSpaceSim : Prop :=
  ∃ (U : TM Bool (Option Bool)),
    ∀ w : List Bool,
      ((∃ t : ℕ, (U.run t (U.init w)).state = U.accept) ↔ upspaceOracleC w = true)

/-- `hsem` 真正需要的语义义务，逐字（`FlipAccept` 来自 `HFlipReal.lean:76`）。
T19 的 `FlipAcceptSat.flipAccept_satisfiable` 已给出一个非空实例（`∃ j B, FlipAccept B j`），
所以这个义务不是空集；对**自指构造给出的那个 `j`** 是否成立，才是本文件 §3 的残留问题。 -/
def DeciderExistsFor (j : ℕ) : Prop :=
  ∃ (B : TM Bool (Option Bool)), FlipAccept B j

end DeciderExists
end PvsNP

#print axioms PvsNP.DeciderExists.upspaceOracle_eq_tagOracle
#print axioms PvsNP.DeciderExists.upspaceOracleC_eq_tagOracle
#print axioms PvsNP.DeciderExists.tagOracle_enum_dependent
#print axioms PvsNP.DeciderExists.tagOracle_not_canonical
