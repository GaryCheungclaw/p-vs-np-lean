import PvsNP.InterpBTranscribeFin4Fold

/-!
# L285B · `land_round_last`：`ws = [s]` 退化尾（转写机单符号尾轮）

**不改任何已存在 `.lean`。** 只 `import` L278 的 `PvsNP.InterpBTranscribeFin4Fold`
（承接 `seedCfg` / `regSeq` / `roundStep` / `Bstep` / `land_round_step` / `land_round_run`）。

## 结论（诚实口径）

`regSeq sep ws` 把每个符号写成 `s :: sep :: sep :: sep`，于是「单符号入口」
`seedCfg sep mark pad [s] T B` 的纸带是

```
T.reverse ++ [sep,sep,sep,s] ++ [mark] ++ B
```

而轮机制（`land_step_run`）在展开 `s` 之后**必须**读到一个「下一符号 `g`」+ 它的 3 个 `sep`。
所以 `ws = [s]` 这一档**只有当尾巴 `T` 本身形如 `g :: sep :: sep :: sep :: T''` 时**才落进轮机制：

* `seedCfg … [s] (g :: sep³ :: T'') B` 与 `seedCfg … (s :: g :: []) T'' B` 是**同一条纸带**（`seedCfg_phantom_last`）；
* 于是这一档 = `land_round_run` 在 `ws = s :: g :: []` 上的实例（`land_round_last`），出口 `ws = [g]`。

`T` 不形如 `g :: sep³ :: T''`（**含 `T = []`**）时前提不成立：机器会把 `T` 头当成符号 `g`、
再把后面 3 格当 `g` 的 `sep`，纸带对不上 —— 这档**未覆盖**，见文末「未覆盖」。

判据：零 `sorry`/`admit`；公理 ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP
namespace InterpBTranscribeFin4

open PvsNP.TM
open PvsNP.InterpBTranscribeWide

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {Γ : Type} [DecidableEq Γ] {mark pad sep : Γ} {blk : Γ → BlockSim.Blk4}
  {ι : Option Bool → Γ}

/-! ## §1 纸带身份：`[s]` + 幻影 `g sep³` ≡ `(s :: g :: [])`

`regSeq sep [s] = s :: sep :: sep :: sep`；把 `T` 展开成 `g :: sep :: sep :: sep :: T''`
后，两条 `seedCfg` 的左带逐格相同（`T''.rev ++ [sep,sep,sep,g,sep,sep,sep,s,mark]`）。 -/

theorem seedCfg_phantom_last (B : List Γ) (s g : Γ) (T'' : List Γ) :
    seedCfg sep mark pad [s] (g :: sep :: sep :: sep :: T'') B
      = seedCfg sep mark pad (s :: g :: []) T'' B := by
  simp [seedCfg, regSeq, List.reverse_cons, List.append_assoc]

/-! ## §2 单符号尾轮 = `land_round_run` 的 `rest := []` 实例 -/

/-- **`land_round_last`（`ws = [s]` 的可证形态）**：入口
`seedCfg sep mark pad [s] (g :: sep :: sep :: sep :: T'') B`（视图上：只剩符号 `s`，
但尾巴带一个「幻影下一符号 `g` + 3 个 `sep`」），走一轮 `roundStep` 后得到
`seedCfg sep mark pad [g] (T'' ++ [sep,sep]) (Bstep … s B)`。

即：**`ws = [s]` 不是新机器行为，而是 `ws = s :: g :: []` 的同一台轮**（`seedCfg_phantom_last`
把两条纸带打通），由 `land_round_step`（`rest := []`，`T := T''`）直接给出。 -/
theorem land_round_last (B : List Γ) (s g : Γ) (T'' : List Γ)
    (hws : ∀ x ∈ (s :: g :: []), x ≠ mark)
    (hsm : sep ≠ mark) (hT : ∀ x ∈ T'', x ≠ mark) (hpm : pad ≠ mark)
    (hbm : ∀ b : Option Bool, ι b ≠ mark)
    (hsp : s ≠ pad) (hgp : g ≠ pad) (hsep : sep ≠ pad)
    (hTp : ∀ x ∈ T'', x ≠ pad) :
    roundStep (seedCfg sep mark pad [s] (g :: sep :: sep :: sep :: T'') B)
        blk ι mark pad sep B s g [] T''
      = seedCfg sep mark pad [g] (T'' ++ [sep, sep]) (Bstep blk ι mark pad s B) := by
  rw [seedCfg_phantom_last B s g T'']
  exact land_round_step (seedCfg sep mark pad (s :: g :: []) T'' B) blk ι mark pad sep B s g []
    T'' rfl hws hsm hT hpm hbm hsp hgp hsep (by intro x hx; exact absurd hx (by simp)) hTp

/-- **`B = []` 的首轮特例**：`land_round_last` 在 `B = []` 上的实例。 -/
theorem land_round_last_first (s g : Γ) (T'' : List Γ)
    (hws : ∀ x ∈ (s :: g :: []), x ≠ mark)
    (hsm : sep ≠ mark) (hT : ∀ x ∈ T'', x ≠ mark) (hpm : pad ≠ mark)
    (hbm : ∀ b : Option Bool, ι b ≠ mark)
    (hsp : s ≠ pad) (hgp : g ≠ pad) (hsep : sep ≠ pad)
    (hTp : ∀ x ∈ T'', x ≠ pad) :
    roundStep (seedCfg sep mark pad [s] (g :: sep :: sep :: sep :: T'') [])
        blk ι mark pad sep [] s g [] T''
      = seedCfg sep mark pad [g] (T'' ++ [sep, sep]) (Bstep blk ι mark pad s []) :=
  land_round_last (B := []) s g T'' hws hsm hT hpm hbm hsp hgp hsep hTp

/-! ## §3 未覆盖（显式声明）

* `T = []`（或更一般地 `T` 不以 `g :: sep :: sep :: sep` 开头）：`seedCfg … [s] T B`
  与任何 `seedCfg … (s :: g :: rest) T' B` 都不同（`regSeq` 每符号必跟 3 个 `sep`，
  左带长度/形状对不上），故本轮不给结论 —— 这一档**不在本文件覆盖范围**。
* 本轮只处理「最后一个符号 + 幻影下一符号」；真正的「最后一轮后 `ws = []`」需要
  与 `compact8TM` 的收尾相衔接（另证），本文件不声称。 -/

#print axioms PvsNP.InterpBTranscribeFin4.seedCfg_phantom_last
#print axioms PvsNP.InterpBTranscribeFin4.land_round_last
#print axioms PvsNP.InterpBTranscribeFin4.land_round_last_first

end InterpBTranscribeFin4
end PvsNP
