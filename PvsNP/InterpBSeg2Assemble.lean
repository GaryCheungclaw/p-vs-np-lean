import PvsNP.InterpBSeg2d
import PvsNP.InterpBSlack

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# L185 · 段 2 总装：把 2a/2b/2c/2d 的义务合并进 `InlineSimSpecB_weak` 的段 2 部分

**不改任何已存在的 `.lean`**（含 lakefile）。详见 `NOTES_L185_SEG2ASSEMBLE.md`。

## 判定（先判后做）

`InlineSimSpecB_weak`（`InterpBSlack.lean`）的形状是

```
∀ k m (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d e),
  (∀ n, (n^d+d) + askCells sA (n^d+d) ≤ n^e+e) →          -- 前提：峰值空间可被 n^e+e 吸收
  ∃ s : SpaceDecider, ∀ x, OAccepts… ↔ acceptsInSpace s.M x (|x|^s.d + s.d) = true
```

它只有**两件事**要证：

| 要点 | 谁兑现 | 状态 |
|---|---|---|
| ① 空间预算 `(n^d+d)+askCells+C ≤ n^e+e` | 2b `seg2b_space_budget`（=`peak_space_poly_slack`） | ✅ 无条件（本文件 `seg2_peak_budget`） |
| ② 布局**不涨**空间（模拟器峰值 = 外层用量 + askCells + O(1)） | 2a `space_encCfg` / 2d `space_eq` | ✅ 无条件（本文件 `seg2_space_ledger`） |
| ③ 带内搬运**语义**（解码与搬运交换） | 2b `decode_commutes_transport` | ✅ 无条件 |
| ④ 搬运**步数**线性（`≤ C·(块数+1)`） | 2b `transportSteps_le`、2d `steps_le` | ✅ 无条件 |
| ⑤ `simCells` 位打包 ↔ `Blk4` 块 | 2c `pack`/`unpack`/`pack_transport` | ✅ 无条件 |
| ⑥ 搬运机**内容守恒**（带形等式、块数不变） | 2d `copyTM_run` / `space_eq` / `copyIn_spec` | ✅ 无条件 |
| ⑦ **整机` s.M`**（逐位模拟 + 询问时当场跑 `sA` + 相位记账） | —— | ❌ **未造**（`Seg2MachinePending`） |
| ⑧ 与段 1（初始化落带）的衔接 | —— | ❌ **未造**（`Seg1InitPending`） |
| ⑨ 与段 3（接受/拒绝写回）的衔接 | —— | ❌ **未造**（`Seg3WritebackPending`） |

**结论**：段 2 的**零件**（空间账 + 布局 + 搬运语义 + 打包 + 搬运机）全部机检完毕、
零 sorry；缺的是把它们**装成一台具体 `s.M`** 的那一层（仓库自评 1500–3000 行，
见 `SpaceInterp.lean` 头注）。所以本文件交付的是：

* §1–§5：2a/2b/2c/2d 的条目逐块提取 + 一处总装（`seg2_parts`）；
* §6：空间账（无缺口）；
* §7：**条件总装**——`Seg2Machine`（整机义务）⇒ `InlineSimSpecB_weak` ⇒ `SpaceInterpB`；
* §8：三个缺口写成**明确命题**（`def … : Prop`，不是 `sorry`），并说明为何还没到。

**物理搬运的线性预算**不列入待证命题（它是**假的**）：单带上把一段搬去另一个物理位置
是 `Θ(L·n)`，见 `NOTES_L181_SEG2D.md` 与 `NOTES_L178_SEG2B.md`；需要多带模型，仓库没有。
所以 §8 只用 NOTES 记录，不写成会误导的 `Prop`。
-/

namespace PvsNP
namespace InterpBSeg2Assemble

/-! ## §1 段 2a：布局 + 字母表/状态桥接（提取最要紧的三条） -/

section Layout

variable {k P ki ctrl m B : ℕ}

/-- **段 2a 的兑现**（三条）：
1. 外层 `(相位, 状态)` 的射入是**单射**（状态桥不撞）；
2. 编码配置的**空间一格不涨**（`space_encCfg`）；
3. 只有原生格时带子**可解回**（`decCells ∘ encCells = some`）。 -/
theorem seg2a_layout (hk : 0 < k) :
    Function.Injective
        (fun pq : Fin P × Fin k =>
          InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) pq.1 pq.2)
      ∧ (∀ (p : Fin P) (c : Cfg (Fin k) (Fin m)),
          (InterpBSeg2.encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).space
            = c.space)
      ∧ (∀ t : List (Fin m),
          InterpBSeg2.decCells (B := B) (InterpBSeg2.encCells (B := B) t) = some t) :=
  ⟨InterpBSeg2.outerState_injective hk,
   fun p c => InterpBSeg2.space_encCfg p c,
   fun t => InterpBSeg2.decCells_encCells t⟩

/-! ## §2 段 2b：带内搬运（解码交换） + 步数界 + 空间预算 -/

/-- **段 2b 的兑现**（三条）：
1. 峰值空间预算可被单一多项式 `n^e+e` 吸收（`peak_space_poly_slack`）；
2. 搬运与解码**交换**（编码带上搬完再解包 = 先解包再搬）；
3. 搬运**步数线性**（`≤ 2·(块数+1)`）。 -/
theorem seg2b_parts (sA : SpaceDecider) (d C : ℕ) :
    (∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e)
      ∧ (∀ (u v : List (Fin m)),
          InterpBSeg2.decCells (B := B)
            (InterpBSeg2b.transport (InterpBSeg2.encCells (B := B) u)
              (InterpBSeg2.encCells (B := B) v))
          = some (InterpBSeg2b.transport u v))
      ∧ (∀ {α : Type} (w s : List α),
          InterpBSeg2b.transportSteps w.length
            ≤ 2 * ((InterpBSeg2b.transport w s).length + 1)) :=
  ⟨InterpBSeg2b.seg2b_space_budget sA d C,
   fun u v => InterpBSeg2b.decode_commutes_transport (B := B) u v,
   fun w s => InterpBSeg2b.transportSteps_le w s⟩

/-! ## §3 段 2c：`simCells` 位打包 ↔ `Blk4` 块 -/

/-- **段 2c 的兑现**（三条）：
1. 一个符号打包成**定长 4** 格；
2. 解包往返一致（`unpack ∘ pack = some`）；
3. 打包与 2b 的 `transport` **交换**。 -/
theorem seg2c_parts :
    (∀ t : List InterpBSeg2c.G10, (InterpBSeg2c.pack (m := m) (B := B) t).length = 4 * t.length)
      ∧ (∀ t : List InterpBSeg2c.G10,
          InterpBSeg2c.unpack (m := m) (B := B) (InterpBSeg2c.pack t) = some t)
      ∧ (∀ (u v : List InterpBSeg2c.G10),
          InterpBSeg2c.pack (m := m) (B := B) (InterpBSeg2b.transport u v)
            = InterpBSeg2b.transport (InterpBSeg2c.pack (m := m) (B := B) u)
                (InterpBSeg2c.pack (m := m) (B := B) v)) :=
  ⟨fun t => InterpBSeg2c.pack_length (m := m) (B := B) t,
   fun t => InterpBSeg2c.unpack_pack (m := m) (B := B) t,
   fun u v => InterpBSeg2c.pack_transport (m := m) (B := B) u v⟩

/-! ## §4 段 2d：双指针搬运机（步数界 + `CopyInSpec` 兑现） -/

/-- **段 2d 的兑现**（两条）：
1. 搬运机步数 `2|seg|+3 ≤ 4·(|seg|+1)`（C = 4 的线性预算）；
2. 对 `seg = pack t` 的段，跑完 **是** `CopyInSpec`，且解包回原 `t`。
（`copyIn_run` 的**具体 `run` 等式**需要 `B ≥ 2`（两个标记不相等），见 §8 说明；
本块只收不依赖 `B ≥ 2` 的**形状**条目。） -/
theorem seg2d_parts :
    (∀ seg : List (Fin (InterpBSeg2.altCount m B)),
        2 * seg.length + 3 ≤ 4 * (seg.length + 1))
      ∧ (∀ t : List InterpBSeg2c.G10,
          InterpBSeg2c.CopyInSpec (m := m) (B := B) t (InterpBSeg2c.pack t)
            ∧ InterpBSeg2c.unpack (m := m) (B := B) (InterpBSeg2c.pack t) = some t) :=
  ⟨fun seg => InterpBSeg2d.steps_le seg,
   fun t => InterpBSeg2d.copyIn_spec (m := m) t⟩

/-! ## §5 一处拿全：段 2 零件总装 -/

/-- **段 2 零件总装**：2a ∧ 2b ∧ 2c ∧ 2d 的最强条目，一处拿全。
（同一组参数 `k P ki ctrl m B`，加 `sA d C`。） -/
theorem seg2_parts (hk : 0 < k) (sA : SpaceDecider) (d C : ℕ) :
    -- 2a
    (Function.Injective
        (fun pq : Fin P × Fin k =>
          InterpBSeg2.outerState (k := k) (P := P) (ki := ki) (ctrl := ctrl) pq.1 pq.2)
      ∧ (∀ (p : Fin P) (c : Cfg (Fin k) (Fin m)),
          (InterpBSeg2.encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).space
            = c.space)
      ∧ (∀ t : List (Fin m),
          InterpBSeg2.decCells (B := B) (InterpBSeg2.encCells (B := B) t) = some t))
    -- 2b
    ∧ ((∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e)
      ∧ (∀ (u v : List (Fin m)),
          InterpBSeg2.decCells (B := B)
            (InterpBSeg2b.transport (InterpBSeg2.encCells (B := B) u)
              (InterpBSeg2.encCells (B := B) v))
          = some (InterpBSeg2b.transport u v))
      ∧ (∀ {α : Type} (w s : List α),
          InterpBSeg2b.transportSteps w.length
            ≤ 2 * ((InterpBSeg2b.transport w s).length + 1)))
    -- 2c
    ∧ ((∀ t : List InterpBSeg2c.G10, (InterpBSeg2c.pack (m := m) (B := B) t).length = 4 * t.length)
      ∧ (∀ t : List InterpBSeg2c.G10,
          InterpBSeg2c.unpack (m := m) (B := B) (InterpBSeg2c.pack t) = some t)
      ∧ (∀ (u v : List InterpBSeg2c.G10),
          InterpBSeg2c.pack (m := m) (B := B) (InterpBSeg2b.transport u v)
            = InterpBSeg2b.transport (InterpBSeg2c.pack (m := m) (B := B) u)
                (InterpBSeg2c.pack (m := m) (B := B) v)))
    -- 2d
    ∧ ((∀ seg : List (Fin (InterpBSeg2.altCount m B)),
          2 * seg.length + 3 ≤ 4 * (seg.length + 1))
      ∧ (∀ t : List InterpBSeg2c.G10,
          InterpBSeg2c.CopyInSpec (m := m) (B := B) t (InterpBSeg2c.pack t)
            ∧ InterpBSeg2c.unpack (m := m) (B := B) (InterpBSeg2c.pack t) = some t)) :=
  ⟨seg2a_layout hk, seg2b_parts sA d C, seg2c_parts, seg2d_parts⟩

end Layout

/-! ## §6 空间账：预算吸收 + 布局零开销（这部分**无缺口**）

这两条合起来说：段 2 的峰值空间 = 外层用量 `(n^d+d)` + 一次应答 `askCells` + 常数交界 `C`，
而
* 2a 保证「编码外层带」**不涨一格**（`space_encCfg`）、2d 保证「搬运」**不涨一格**（`space_eq`），
  所以常数 `C` 只是交界/控制符号数（与 `n` 无关）；
* 2b 的 `peak_space_poly_slack` 把它吸收成单一 `n^e+e`。
⇒ `InlineSimSpecB_weak` 的**前提**（峰值界）是**无条件可满足**的，不需要任何机器构造。 -/

/-- **封顶的峰值界**（`peak_space_poly_slack` 的段 2 引用名）。 -/
theorem seg2_peak_budget (sA : SpaceDecider) (d C : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e :=
  InterpBSeg2b.seg2b_space_budget sA d C

/-- **空间账（无缺口）**：预算可吸收 + 编码外层带零开销 + 搬运零开销。 -/
theorem seg2_space_ledger (sA : SpaceDecider) (d C : ℕ) :
    (∃ e : ℕ, ∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ e + e)
      ∧ (∀ {k P ki ctrl m B : ℕ} (p : Fin P) (c : Cfg (Fin k) (Fin m)),
          (InterpBSeg2.encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c).space
            = c.space)
      ∧ (∀ {Γ : Type} [DecidableEq Γ] (markL markR : Γ) (seg tl : List Γ),
          (⟨(2 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).space
            = (⟨(0 : Fin 4), [], markL, seg ++ markR :: tl⟩ : Cfg (Fin 4) Γ).space) :=
  ⟨InterpBSeg2b.seg2b_space_budget sA d C,
   fun p c => InterpBSeg2.space_encCfg p c,
   fun markL markR seg tl => InterpBSeg2d.space_eq markL markR seg tl⟩

/-! ## §7 条件总装：段 2 整机义务 ⇒ `InlineSimSpecB_weak` ⇒ `SpaceInterpB`

**定义**（`Seg2Machine`）把「整机义务」写死成：对任何被预算吸收的指数 `E`，
存在一台**声明空间恰为 `n^E+E`** 的模拟器，其接受判据与被模拟机一致。

这里「声明恰为 `E`」不是苛刻化，而是**接口需要**：`acceptsInSpace` 对预算**不**单调
（`BudgetGap.acceptsInSpace_not_mono_space`——大预算下可能多接受），
所以不能拿「小预算下接受」去凑 `n^E+E`；只能要求机器**就在** `n^E+E` 上给判据。 -/

/-- **段 2 的整机义务（参数化）**：给定被预算吸收的 `E`，存在声明空间 `= n^E+E` 的模拟器。 -/
def Seg2Machine (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d C E : ℕ) : Prop :=
  (∀ n : ℕ, (n ^ d + d) + askCells sA (n ^ d + d) + C ≤ n ^ E + E) →
    ∃ s : SpaceDecider, s.d = E ∧ ∀ x : List Bool,
      (OAcceptsInSpaceB M (oracleAsDecider sA) x (x.length ^ d + d)
          (configCount k m (x.length ^ d + d))
        ↔ acceptsInSpace s.M x (x.length ^ s.d + s.d) = true)

/-- **总装定理（条件版，单台）**：段 2 整机义务 ⇒ `InlineSimSpecB_weak` 的**那一个** ∃。
总装的内容 = 「把 2b 的空间预算喂给整机义务，拿到 `s`，直接交出去」；
其余全在 `Seg2Machine` 里（未兑现，见 §8）。 -/
theorem inlineWeak_of_seg2Machine
    (h : ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d C E : ℕ),
        Seg2Machine k m M sA d C E) :
    InlineSimSpecB_weak := by
  intro k m M sA d e hpeak
  obtain ⟨s, _hsd, hs⟩ := h k m M sA d 0 e (by simpa using hpeak)
  exact ⟨s, hs⟩

/-- **总装的下游兑现**：段 2 整机义务 + `A ∈ PSPACE` ⇒ `SpaceInterpB A`
（经 L170 的 `spaceInterpB_of_memPSPACE_weak`，`s.d = e` 在上游已被丢弃）。 -/
theorem spaceInterpB_of_seg2Machine {A : List Bool → Bool}
    (hA : oracleLang A ∈ PSPACE)
    (h : ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d C E : ℕ),
        Seg2Machine k m M sA d C E) :
    SpaceInterpB A :=
  spaceInterpB_of_memPSPACE_weak hA (inlineWeak_of_seg2Machine h)

/-! ## §8 未兑现的缺口（显式命题，**不是** `sorry`）

三个缺口都写成 `def … : Prop`，**本文件不声称证得**。它们不是 `sorry` 的替代品，
而是把「还差什么」写成可检的命题，供后续段直接当目标。 -/

/-- **缺口 ①：整机 `s.M`**。逐位模拟 `M` 的转移、询问时当场跑 `oracleAsDecider sA`、
相位记账，且声明空间恰好吸收预算。仓库自评这一层 1500–3000 行
（`SpaceInterp.lean` 头注、`NOTES_L19_SPACEINTERP.md`）。 -/
def Seg2MachinePending : Prop :=
  ∀ (k m : ℕ) (M : OTM (Fin k) (Fin m)) (sA : SpaceDecider) (d C E : ℕ),
    Seg2Machine k m M sA d C E

/-- **接口别名**：缺口 ① 一填，`InlineSimSpecB_weak` 立刻到手。 -/
theorem inlineWeak_of_pending (h : Seg2MachinePending) : InlineSimSpecB_weak :=
  inlineWeak_of_seg2Machine h

/-- **缺口 ②：与段 1 的衔接（初始化落带）**。
段 2a 只证了「编码/解码往返」与「空间不涨」；**没证**「从 `s.init x` 能走到那张编码配置」。
这里把「可达」写成：存在一台 `TM (Fin (stateCount k P ki ctrl)) (Fin (altCount m B))`，
在 `≤ 4·(|x|+1)` 步内，从 `s.init x` 走到 `encCfg p (M.oinit x).cfg`（**逐字相等**）。 -/
def Seg1InitPending : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (p : Fin P),
    ∃ s : TM (Fin (InterpBSeg2.stateCount k P ki ctrl)) (Fin (InterpBSeg2.altCount m B)),
      ∃ steps : List Bool → ℕ,
        (∀ x : List Bool, steps x ≤ 4 * (x.length + 1))
          ∧ (∀ x : List Bool,
              s.run (steps x) (s.init x)
                = InterpBSeg2.encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p
                    (M.oinit x).cfg)

/-- **缺口 ③：与段 3 的衔接（接受/拒绝写回）**。
内层机停机后要把结论反映到外层（外层区/控制态），否则模拟器停在「内层接受」却
外层不认识。这里写成 `O(1)` 步内的**状态判据**等价（内容级输出留给段 3 的规范）。 -/
def Seg3WritebackPending : Prop :=
  ∀ (k m P ki ctrl B : ℕ) (M : OTM (Fin k) (Fin m)) (p : Fin P) (c : Cfg (Fin k) (Fin m)),
    ∃ s : TM (Fin (InterpBSeg2.stateCount k P ki ctrl)) (Fin (InterpBSeg2.altCount m B)),
      ∃ steps : ℕ, steps ≤ 8
        ∧ ((s.run steps (InterpBSeg2.encCfg (P := P) (ki := ki) (ctrl := ctrl) (B := B) p c)).state
              = s.accept ↔ c.state = M.accept)

end InterpBSeg2Assemble
end PvsNP

#print axioms PvsNP.InterpBSeg2Assemble.seg2a_layout
#print axioms PvsNP.InterpBSeg2Assemble.seg2b_parts
#print axioms PvsNP.InterpBSeg2Assemble.seg2c_parts
#print axioms PvsNP.InterpBSeg2Assemble.seg2d_parts
#print axioms PvsNP.InterpBSeg2Assemble.seg2_parts
#print axioms PvsNP.InterpBSeg2Assemble.seg2_peak_budget
#print axioms PvsNP.InterpBSeg2Assemble.seg2_space_ledger
#print axioms PvsNP.InterpBSeg2Assemble.inlineWeak_of_seg2Machine
#print axioms PvsNP.InterpBSeg2Assemble.spaceInterpB_of_seg2Machine
#print axioms PvsNP.InterpBSeg2Assemble.inlineWeak_of_pending
