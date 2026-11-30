import PvsNP.InterpBSeg2
import PvsNP.MulVarBlockSim

/-!
# L211 · 转写可行性判定：单带模型能做 1→4 转写吗？扩状态空间破接口吗？

**只做判定，不施工。** 不改任何已存在 `.lean`。详见 `NOTES_L211_FEASIBILITY.md`。

三条判定（本文件给出可 `#print axioms` 的支撑小引理）：

1. **障碍是真的、但不空泛**：单带、单轨、`δ` 只看当前格的模型里，
   若要在**一个固定的读格符号 `c`**（如空白）处按「携带的符号 `a`」写下去，
   则「把 `a` 装进状态」的映射 `carrier : Γ → Q` 必须单射 ⇒ `|Γ| ≤ |Q|`
   （§2 `carrier_requires_card`）。这是 L206 障碍的精确内核。
2. **障碍靠「状态携带符号」就够了**：把状态扩成 `Q × Γ`，载体 `a ↦ (q₀,a)` 立刻单射
   （§3 `prod_carrier_injective`），且乘积状态数 `≥ |Γ|`。本仓库的 `blockSim` 的
   `BState` 里那个 `a : Γ` 字段**就是**这个构造（已在 `addU_blockSim_full` 中真用）。
3. **接口不钉死状态数**：`SpaceDecider` 只要求 `M : TM (Fin s.k) (Fin s.m)`，
   `s.k / s.m / s.d` 全自由（§4 `spaceDecider_state_free`、`pspace_state_free`）。
   因此「扩状态空间」**不破接口**，L206 的 `stateCount` 是**自选设计**而非接口约束。
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PvsNP
namespace InterpBTranscribeFeasibility

/-! ## §1 鸽笼核心：`Fin m → Fin k` 在 `k < m` 时必不可单射 -/

theorem not_injective_fin_of_lt {k m : ℕ} (h : k < m) (f : Fin m → Fin k) :
    ¬ Function.Injective f := by
  intro hf
  have hcard : m ≤ k := by simpa using Fintype.card_le_of_injective f hf
  omega

theorem exists_collision_of_lt {k m : ℕ} (h : k < m) (f : Fin m → Fin k) :
    ∃ a b : Fin m, a ≠ b ∧ f a = f b := by
  by_contra hc
  push Not at hc
  exact not_injective_fin_of_lt h f (fun a b hab => by
    by_contra hne
    exact hc a b hne hab)

/-! ## §2 模型障碍：状态必须担任符号载体 ⇒ `|Q| ≥ |Γ|`

设字母表 `Γ = Fin m`、状态集 `Q = Fin k`。`δ : Q → Γ → Q × Γ × Dir` 一步只读**当前格**、
写**当前格**。若在某个**固定**的读格符号 `c` 下（例如目标格的空白），机器要按「它携带的符号 `a`」
把 `a` 写到这一格，那么写值 `(δ q c).2.1` 只由状态 `q` 决定 —— 于是必须存在 `carrier : Γ → Q`
把符号编码进状态、且**单射**，否则两个不同符号会落到同一状态、写出同一个格值。单射入 `Fin k`
迫使 `m ≤ k`。 -/

/-- **模型障碍（精确版）**：若固定读格 `c`、写值由状态决定的搬运存在载体 `carrier`，
即 `∀ a, (M.δ (carrier a) c).2.1 = a`，则必有 `|Γ| ≤ |Q|`（即 `m ≤ k`）。 -/
theorem carrier_requires_card {k m : ℕ}
    (M : TM (Fin k) (Fin m)) (c : Fin m) (carrier : Fin m → Fin k)
    (hwrite : ∀ a : Fin m, (M.δ (carrier a) c).2.1 = a) :
    m ≤ k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, b, hne, heq⟩ := exists_collision_of_lt hlt carrier
  have hsame : (M.δ (carrier a) c).2.1 = (M.δ (carrier b) c).2.1 := by rw [heq]
  rw [hwrite a, hwrite b] at hsame
  exact hne hsame

/-! ## §3 逃逸：状态扩成 `Q × Γ`，载体单射立刻可得

这本仓库的 `blockSim` 用的正是这个形状：`BState Q Γ` 里带一个 `a : Γ` 字段
（外加 `c0 c1 c2 : Option Bool` 缓冲、相位 `ph`、方向 `d`），状态基数 `≥ |Γ|`。 -/

/-- `Q × Γ` 状态下的载体 `a ↦ (q₀, a)`：对任意起点 `q₀` 单射。 -/
theorem prod_carrier_injective {k m : ℕ} (q₀ : Fin k) :
    Function.Injective (fun a : Fin m => (q₀, a) : Fin m → Fin k × Fin m) := by
  intro a b h
  exact congrArg Prod.snd h

/-- 乘积状态数 ≤ 字母表规模：`|Γ| ≤ |Q × Γ|`（`|Q| ≥ 1` 时），即扩状态后有足够「格子」装下 `Γ`。 -/
theorem le_prod_card {k m : ℕ} (hk : 0 < k) : m ≤ k * m := by
  calc m = 1 * m := by rw [one_mul]
    _ ≤ k * m := Nat.mul_le_mul_right m hk

/-! ## §3′ 结构事实：`blockSim` 的 4 格块编码确实「每符号 4 格」

这是方案 (B)（改 1 格/符号，`Blk4 → Blk1`）的改造面刻度：现编码是 `4 *` 带长。 -/

theorem blk4_toList_length (b : PvsNP.BlockSim.Blk4) : b.toList.length = 4 := by
  simp [PvsNP.BlockSim.Blk4.toList]

theorem encList4_length {Γ : Type} (e : Γ → PvsNP.BlockSim.Blk4) :
    ∀ l : List Γ, (PvsNP.BlockSim.encList4 e l).length = 4 * l.length
  | [] => rfl
  | g :: gs => by
      simp only [PvsNP.BlockSim.encList4, List.length_cons,
        encList4_length e gs]
      omega

/-! ## §4 接口核查：`SpaceDecider` / `PSPACE` 不钉死状态数与字母表 -/

/-- `SpaceDecider` 只把状态类型记成 `Fin s.k`，且 `s.k` 是构造方自由选的字段。 -/
theorem spaceDecider_state_free (k m : ℕ) (M : TM (Fin k) (Fin m)) (d : ℕ) :
    (SpaceDecider.mk k m M d).M = M
      ∧ (SpaceDecider.mk k m M d).k = k
      ∧ (SpaceDecider.mk k m M d).m = m :=
  ⟨rfl, rfl, rfl⟩

/-- **接口不约束状态数**：任意 `k, m, d` 与任意 `M : TM (Fin k) (Fin m)` 都能装成 `SpaceDecider`。
所以转写机可以自选 `k = |Q₀|·|Γ|·c`（状态携带符号），**不会破接口**。 -/
theorem pspace_state_free (k m : ℕ) (M : TM (Fin k) (Fin m)) (d : ℕ) :
    ∃ s : SpaceDecider, s.k = k ∧ s.m = m ∧ s.d = d ∧ HEq s.M M :=
  ⟨SpaceDecider.mk k m M d, rfl, rfl, rfl, HEq.rfl⟩

/-- **逃逸实例（把 §2 的障碍直接绕过）**：给定基线状态数 `k₀` 与字母表 `altCount m B`，
存在一台 `SpaceDecider`，其状态数取 `k₀ * altCount m B * 5`（够装 `altCount m B` 个符号 +
块内相位，仿 `BState`），字母表仍是 `altCount m B`。接口照样收。 -/
theorem escape_wide_state {k₀ m B : ℕ}
    (Mbig : TM (Fin (k₀ * PvsNP.InterpBSeg2.altCount m B * 5))
      (Fin (PvsNP.InterpBSeg2.altCount m B))) (d : ℕ) :
    ∃ s : SpaceDecider,
      s.k = k₀ * PvsNP.InterpBSeg2.altCount m B * 5
        ∧ s.m = PvsNP.InterpBSeg2.altCount m B ∧ HEq s.M Mbig :=
  ⟨SpaceDecider.mk _ _ Mbig d, rfl, rfl, HEq.rfl⟩

/-! ## §5 判据用 `#print axioms` -/

#print axioms PvsNP.InterpBTranscribeFeasibility.carrier_requires_card
#print axioms PvsNP.InterpBTranscribeFeasibility.prod_carrier_injective
#print axioms PvsNP.InterpBTranscribeFeasibility.le_prod_card
#print axioms PvsNP.InterpBTranscribeFeasibility.encList4_length
#print axioms PvsNP.InterpBTranscribeFeasibility.pspace_state_free
#print axioms PvsNP.InterpBTranscribeFeasibility.escape_wide_state

end InterpBTranscribeFeasibility
end PvsNP
