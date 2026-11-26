import PvsNP.HaltBound
import PvsNP.Instantiate
import PvsNP.Reindex

/-!
# T9 收尾：把内层枚举整链包成 `SpaceDecider` 实例

`HaltBound` 把「跑满 `configCount` 步落接受态」和「全程空间 `≤ n^dT5+dT5`」证到了整机实数
（`k = l.length + 23`、`m = 3`）。本文件补最后那层**接口**，三块：

1. **字母表并成 `Fin 3`**（§1）：状态集换成 `Fin (l.length+23)`（`Fintype.equivFinOfCardEq`
   送 `HaltBound.chainTM_state_card`，不是自造编号），符号集用既有的 `optBoolToFin`。
   「判定逐字不变」靠 `TM.acceptsInSpaceBound_reindex` + `acceptsInSpaceBound_toFin`
   （与 `CollapseFinal.exists_fin_form` 同一套零件；区别只在对象是 `chainTM` 不是 `loopTM`）。
2. **`SpaceDecider` 的四个字段**（§2）：`k := l.length + 23`、`m := 3`、`M := chainFinTM l`、
   `d := T5.dT5`（真值 `16417`）。全是整机真值，没有占位。
3. **语义那一条**（§3–§4）：`chainDecider_acceptsInSpace_eq` 对**任意** `x`、`S` 给出
   「包装机的 `acceptsInSpace` = 整链的 `acceptsInSpaceBound`」；再落到真输入族
   `encInput m tab 0^m` 上：`chainDecider_acceptsInSpace` 说它在 `|x|^dT5+dT5` 空间里**接受**。

## 一个必须说清的口径（不是笔误）

`acceptsInSpace M x S` 的时间上限是 `configCount k m S`，而整链要**先花 `shift` 步剥段**
（`shift = |x| - m + 1`）才进枚举段。所以「第 `shift + Kc` 步接受」（`Kc ≤ 8m+15`）
不等于「第 `configCount` 步接受」。两头差距用 `halt_within_configCount` 补：
`shift + Kc ≤ 2S ≤ configCount k 3 S`（`4^S ≥ S+1`，`k ≥ 1`），于是停机是吸收态
（`HaltBound.run_eq_of_halted_run`）把那一步**外推**到 `configCount`。

判据：零 sorry / 零 admit；公理只有 `propext` / `Classical.choice` / `Quot.sound`。
-/

namespace PvsNP
namespace SDInst

open PvsNP.EnumChain PvsNP.EnumLoop PvsNP.Count

/-! ## 0. 机器层小引理 -/

/-- **机器层小引理**（与具体机器无关）：「全程装得进 `S`」+「第 `t` 步是接受态」
⇒ `acceptsInSpaceBound x S t = true`。拆开 `acceptsInSpaceBound` 后就是
`runInSpace_eq_run` 与一次状态改写。 -/
theorem acceptsInSpaceBound_of_run {Q Γ : Type} [DecidableEq Q] (M : TM Q Γ)
    (x : List Bool) (S t : ℕ)
    (hsp : ∀ i ≤ t, (M.run i (M.init x)).space ≤ S)
    (hst : (M.run t (M.init x)).state = M.accept) :
    M.acceptsInSpaceBound x S t = true := by
  unfold TM.acceptsInSpaceBound
  rw [TM.runInSpace_eq_run M S t (M.init x) hsp]
  simp only [hst]
  rfl

/-! ## 1. 状态集标签 + 符号集 `Fin 3` -/

/-- 链机状态集 → `Fin (l.length+23)`：状态数由 `HaltBound.chainTM_state_card` 供给。 -/
noncomputable def chainStateEquiv (l : List ℕ) :
    (Fin (l.length + 6) ⊕ (Fin 4 ⊕ (Fin 7 ⊕ Fin 6))) ≃ Fin (l.length + 23) :=
  Fintype.equivFinOfCardEq (HaltBound.chainTM_state_card l.length)

/-- 整链的 `Fin 3` 版本（状态换标签 + 符号走 `optBoolToFin`）。 -/
noncomputable def chainFinTM (l : List ℕ) : TM (Fin (l.length + 23)) (Fin 3) :=
  ((EnumChain.chainTM Bpar l.length).reindex (chainStateEquiv l)).mapSym
    (optBoolToFin (le_refl 3))

/-- **换字母表不改判定**（步数上限同一个 `configCount (l.length+23) 3 S`）。 -/
theorem chainFinTM_acceptsInSpaceBound (l : List ℕ) (x : List Bool) (S : ℕ) :
    (chainFinTM l).acceptsInSpaceBound x S (configCount (l.length + 23) 3 S)
      = (EnumChain.chainTM Bpar l.length).acceptsInSpaceBound x S
          (configCount (l.length + 23) 3 S) := by
  unfold chainFinTM
  rw [acceptsInSpaceBound_toFin (le_refl 3)
    ((EnumChain.chainTM Bpar l.length).reindex (chainStateEquiv l)) x S
    (configCount (l.length + 23) 3 S)]
  exact TM.acceptsInSpaceBound_reindex (chainStateEquiv l) (EnumChain.chainTM Bpar l.length)
    x S (configCount (l.length + 23) 3 S)

/-! ## 2. `SpaceDecider` 的四个字段（全是整机真值） -/

/-- **整链包成的 `SpaceDecider`**：`k = l.length+23`（真实状态数）、`m = 3`（`Option Bool`
三符号）、`M` 是 `chainFinTM l`、`d = T5.dT5`（真值 16417）。 -/
noncomputable def chainDecider (l : List ℕ) : SpaceDecider where
  k := l.length + 23
  m := 3
  M := chainFinTM l
  d := T5.dT5

@[simp] theorem chainDecider_k (l : List ℕ) : (chainDecider l).k = l.length + 23 := rfl
@[simp] theorem chainDecider_m (l : List ℕ) : (chainDecider l).m = 3 := rfl
@[simp] theorem chainDecider_d (l : List ℕ) : (chainDecider l).d = T5.dT5 := rfl
@[simp] theorem chainDecider_M (l : List ℕ) : (chainDecider l).M = chainFinTM l := rfl

/-- **语义（一般形式）**：对**任意** `x`、`S`，`chainDecider l` 的 `acceptsInSpace` 就是
整链在同一个 `S`、`configCount (l.length+23) 3 S` 步上的判定。没有弱化成分。 -/
theorem chainDecider_acceptsInSpace_eq (l : List ℕ) (x : List Bool) (S : ℕ) :
    acceptsInSpace (chainDecider l).M x S
      = (EnumChain.chainTM Bpar l.length).acceptsInSpaceBound x S
          (configCount (l.length + 23) 3 S) :=
  chainFinTM_acceptsInSpaceBound l x S

/-! ## 3. 预算账：`configCount` 装得下「剥段 + 交接 + 停机」 -/

/-- `n ≤ n^dT5 + dT5`（`n ≥ 1`）。 -/
theorem le_budget (n : ℕ) (hn : 1 ≤ n) : n ≤ n ^ T5.dT5 + T5.dT5 := by
  have h0 : T5.dT5 ≠ 0 := by rw [T5.dT5_val]; norm_num
  have h := Nat.le_self_pow h0 n
  omega

/-- `2S ≤ configCount k 3 S`（`k ≥ 1`）：`4^S ≥ 2^S > S`。 -/
theorem two_mul_le_configCount {k S : ℕ} (hk : 1 ≤ k) : 2 * S ≤ configCount k 3 S := by
  unfold configCount
  have h4 : S + 1 ≤ 4 ^ S := by
    have h1 : S + 1 ≤ 2 ^ S := by
      have h := Nat.lt_two_pow_self (n := S)
      omega
    have h2 : 2 ^ S ≤ 4 ^ S := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h5 : 2 * S ≤ (S + 1) * (S + 1) := by nlinarith
  have h6 : (S + 1) * (S + 1) ≤ (S + 1) * 4 ^ S := Nat.mul_le_mul_left (S + 1) h4
  have h7 : (S + 1) * 4 ^ S ≤ k * ((S + 1) * 4 ^ S) := by
    simpa using Nat.mul_le_mul_right ((S + 1) * 4 ^ S) hk
  have h8 : k * ((S + 1) * 4 ^ S) = k * (S + 1) * 4 ^ S := by ring
  have hpow : (3 + 1 : ℕ) ^ S = 4 ^ S := by norm_num
  rw [hpow]
  omega

/-- **`configCount` 装得下「剥段 + 交接 + 停机」**：`shift + Kc ≤ configCount k 3 S`，
其中 `n = |x|`、`shift = (m+1)+L` 是剥段段长（`((m+1)+L)+1` 步含交接）、`S = n^dT5+dT5`。 -/
theorem halt_within_configCount {m L n S Kc k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hn : (m + 1) + L + m = n) (hS : S = n ^ T5.dT5 + T5.dT5) (hKc : Kc ≤ 8 * m + 15) :
    ((m + 1) + L) + 1 + Kc ≤ configCount k 3 S := by
  have hn1 : 1 ≤ n := by omega
  have h1 : n ≤ S := by rw [hS]; exact le_budget n hn1
  have h2 : 8 * m + 15 ≤ S := by
    rw [hS]
    exact HaltBound.eight_m_add_fifteen_le_pow hm (by omega)
  have h3 : ((m + 1) + L) + 1 ≤ n := by omega
  have h4 : 2 * S ≤ configCount k 3 S := two_mul_le_configCount hk
  omega

/-! ## 4. 把「第 `shift+Kc` 步接受」外推到「第 `configCount` 步接受」 -/

/-- **整链在 `shift + Kc` 步就停在接受态**（`Kc ≤ 8m+15` 是 `closeTM` 那半段的停机时刻）。
证明是 `HaltBound.chainTM_run_accept_Bpar_configCount` 的前半段，只是 `N` 取 `Kc` 而不是
`configCount`。 -/
theorem chainTM_run_accept_at_halt (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ∃ Kc, Kc ≤ 8 * m + 15 ∧
      ((EnumChain.chainTM Bpar l.length).run
        (((m + 1) + (l.sum + l.length)) + 1 + Kc)
        ((EnumChain.chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = (EnumChain.chainTM Bpar l.length).accept := by
  obtain ⟨Kc, hKc, -, hacc, -⟩ := HaltBound.closeTM_Bpar_run_accept m hm
  refine ⟨Kc, hKc, ?_⟩
  have hbl : (closeTM Bpar).blank = none := by simp [closeTM, TM.seq, padBlankTM]
  have hrep : List.replicate m false = false :: List.replicate (m - 1) false :=
    replicate_false_cons hm
  have hpad : Padded ((closeTM Bpar).init (List.replicate m false))
      (⟨(closeTM Bpar).start, List.replicate ((m + 1) + (l.sum + l.length)) none, some false,
        pack (List.replicate (m - 1) false)⟩ :
          Cfg (Fin 4 ⊕ (Fin 7 ⊕ Fin 6)) (Option Bool)) := by
    rw [hrep]
    exact strip_handoff_padded Bpar m l false (List.replicate (m - 1) false)
  have hxeq : encInput m (l.flatMap CodeBits.unary) (List.replicate m false)
      = encInput m (l.flatMap CodeBits.unary) (false :: List.replicate (m - 1) false) := by
    rw [hrep]
  rw [show (EnumChain.chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
      = (EnumChain.chainTM Bpar l.length).init
        (encInput m (l.flatMap CodeBits.unary) (false :: List.replicate (m - 1) false)) from by
    rw [hxeq],
    stripClose_run Bpar m hm l hl a as false (List.replicate (m - 1) false) htab Kc,
    padded_run_state (closeTM Bpar) hbl hpad Kc, hacc,
    closeTM_accept_eq, chainTM_accept]

/-- **整链在 `configCount (l.length+23) 3 S` 步就是接受态**（`S = |x|^dT5+dT5`）。
这是 `acceptsInSpace` 要的那一格：`shift + Kc ≤ configCount` 由
`halt_within_configCount` 供给，再靠停机吸收态外推。 -/
theorem chainTM_run_state_configCount (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    ((EnumChain.chainTM Bpar l.length).run
        (configCount (l.length + 23) 3
          ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
            + T5.dT5))
        ((EnumChain.chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))).state
      = (EnumChain.chainTM Bpar l.length).accept := by
  obtain ⟨Kc, hKc, hst⟩ := chainTM_run_accept_at_halt m hm l hl a as htab
  have hlen : (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length
      = ((m + 1) + (l.sum + l.length)) + m := by
    rw [encInput_length]
    have htab' : (l.flatMap CodeBits.unary).length = l.sum + l.length := by
      rw [← encNats_eq_flatMap]
      exact encNats_length l
    rw [htab']
    simp only [List.length_replicate]
  have hle : ((m + 1) + (l.sum + l.length)) + 1 + Kc ≤
      configCount (l.length + 23) 3
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
          + T5.dT5) := by
    refine halt_within_configCount (m := m) (L := l.sum + l.length) (n := _) (S := _)
      (Kc := Kc) (k := l.length + 23) hm (by omega) ?_ rfl hKc
    omega
  have hhalt : (EnumChain.chainTM Bpar l.length).halted
      ((EnumChain.chainTM Bpar l.length).run
        (((m + 1) + (l.sum + l.length)) + 1 + Kc)
        ((EnumChain.chainTM Bpar l.length).init
          (encInput m (l.flatMap CodeBits.unary) (List.replicate m false)))) :=
    Or.inl hst
  have hrun := HaltBound.run_eq_of_halted_run (EnumChain.chainTM Bpar l.length) hhalt hle
  exact Eq.trans (congrArg Cfg.state hrun) hst

/-- **接受侧落地**：整链在 `|x|^dT5+dT5` 空间、`configCount` 步内接受 ⇒
`acceptsInSpaceBound = true`。 -/
theorem chainTM_acceptsInSpaceBound_accept (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    (EnumChain.chainTM Bpar l.length).acceptsInSpaceBound
      (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5 + T5.dT5)
      (configCount (l.length + 23) 3
        ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
          + T5.dT5)) = true := by
  refine acceptsInSpaceBound_of_run (EnumChain.chainTM Bpar l.length) _ _ _ ?_ ?_
  · intro i hi
    exact HaltBound.chainTM_space_le_accept_Bpar_configCount_S m hm l hl a as htab i
      (le_trans hi (Nat.le_add_left _ _))
  · exact chainTM_run_state_configCount m hm l hl a as htab

/-- **端到端语义（接受侧）**：真输入 `x = encInput m tab 0^m`，
`chainDecider l` 在 `|x|^dT5 + dT5` 空间内**接受**。 -/
theorem chainDecider_acceptsInSpace (m : ℕ) (hm : 1 ≤ m)
    (l : List ℕ) (hl : l ≠ []) (a : Bool) (as : List Bool)
    (htab : l.flatMap CodeBits.unary = a :: as) :
    acceptsInSpace (chainDecider l).M
      (encInput m (l.flatMap CodeBits.unary) (List.replicate m false))
      ((encInput m (l.flatMap CodeBits.unary) (List.replicate m false)).length ^ T5.dT5
        + T5.dT5) = true := by
  rw [chainDecider_acceptsInSpace_eq]
  exact chainTM_acceptsInSpaceBound_accept m hm l hl a as htab

/-! ## 5. 端到端演示（一个具体输入）

下面这台是真机器、真参数（`m = 2`、表 `l = [0]`）跑出来的那条链；`demo_acceptsInSpace`
是 `chainDecider_acceptsInSpace` 在它上面的实例化，**由内核检查**。

同一输入的 `#eval` 实测（`lake env lean` 单跑探针文件，结果抄在这里）：

| 量 | 值 |
|---|---|
| 输入 `x` | `[true, true, false, false, false, false]`（长 6） |
| 状态数 `k` | 24 = `l.length + 23` |
| 符号数 `m` | 3 = `Fintype.card (Option Bool)` |
| `d` | `T5.dT5` = 16417 |
| 第一次落接受态的步数 | **30** |
| 第 30 步的格局空间 | **7** 格 |
| 0..30 步空间最大值 | **7** 格 |
| 判定 | **接受**（`decide (state = accept) = true`；0..29 步都还没接受） |

`chainDecider` 本身是 `Classical` 定义的（`Fintype.equivFinOfCardEq`），所以
`#eval (chainDecider l0).k` 会报 `dependsOnNoncomputable` —— 这是打包层，不是仿真层；
被跑的是 `chainTM`，两者判定相同由 §1 的定理保证，不是靠 `#eval`。 -/

namespace Demo

def m0 : ℕ := 2
def l0 : List ℕ := [0]

/-- 真输入：`m = 2` 的一元段 + 表 `[0]` 的一元编码 + 两个 `false` 候选位。 -/
def x0 : List Bool := encInput m0 (l0.flatMap CodeBits.unary) (List.replicate m0 false)

theorem x0_val : x0 = [true, true, false, false, false, false] := rfl

theorem l0_htab : l0.flatMap CodeBits.unary = false :: [] := by decide

/-- **端到端**：`chainDecider [0]` 在这条真输入上、在 `|x|^dT5+dT5` 空间内接受。 -/
theorem demo_acceptsInSpace :
    acceptsInSpace (chainDecider l0).M x0 (x0.length ^ T5.dT5 + T5.dT5) = true := by
  rw [show x0 = encInput m0 (l0.flatMap CodeBits.unary) (List.replicate m0 false) from rfl]
  exact chainDecider_acceptsInSpace m0 (by decide) l0 (by decide) false [] l0_htab

end Demo

end SDInst
end PvsNP
