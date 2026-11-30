# L99 · 字母表归一（`TM Q (Fin m)` ⇒ `TM Q' (Option Bool)`）

**结论先行（三句）**

1. **仓里已有「多符号 → `ΓH = Fin 10`」的完整件**（`decPTM` 系列：任意 `TM (Fin k) (Fin K)` 逐位仿真，接受/拒绝都分得清，`StepOk` 几何已自动打包）。缺的**只有最后一层**：`Fin 10 → Option Bool`。
2. **这一层没有现成件，且估 900–1200 行**（> 800 门），所以**本 L99 不动手建机**，只交这篇侦察 + 精确接口。
3. **更关键：即使建成了也解不开 `hbrW`。**`RejB` 是 plain 口径、`ODecidesInTime` 是 oracle 口径（`NOTES_L95_SELW.md` §3(c)）。字母表归一只是「让类型对得上」，**不是**那条接口的充分条件。所以别把预算押在这一层上。

---

## 1. 现成件盘点（逐条给位置）

| 件 | 位置 | 说什么 | 能不能直接用 |
|---|---|---|---|
| `AlphaBridge.embAB` / `decAB` | `PvsNP/AlphaBridge.lean:45,49` | `Fin m → Option Bool` 的**注入式**符号编码 | ✅ 但**只在 `m ≤ 3` 成立**（`decAB_embAB` 前提 `hm : m ≤ 3`，`:92`） |
| `embAB_injective` | `AlphaBridge.lean:109` | 同上，前提 `m ≤ 3` | ✅ 仅 `m ≤ 3` |
| `embAB_otm` / `embAB_tm` | `AlphaBridge.lean:255,259` | `OTM (Fin k) (Fin m) → OTM (Fin k) (Option Bool)`，`mapSym` 换皮 | ✅ 仅 `m ≤ 3`（下游 `embAB_run` 带 `hm : m ≤ 3`，`:278`） |
| **`card_optionBool`** | `SliceFamilySelW.lean:167` | `Fintype.card (Option Bool) = 3` | 事实 |
| **`no_inj_fin_optionBool`** | `SliceFamilySelW.lean:171` | `4 ≤ m ⇒ ¬∃ (Fin m ↪ Option Bool)` | **这就是墙**（已证，无条件） |
| `TM.mapSym` / `Cfg.mapSym` / `mapSym_run` | `PvsNP/SymMap.lean:25–113` | 换字母表，**要单射** | ✅ 但需要 `Γ ↪ Option Bool`，`m ≥ 4` 不存在 |
| `TM.reindex` + `Cfg.reindex_run` | `PvsNP/Reindex.lean:40,74` | 换状态名，语义逐位不变 | ✅（状态集任意，不需要 `Fintype`） |
| `finTM_of_fintype` | `PvsNP/DeviceFull.lean:103` | `TM Q Γ → TM (Fin (card Q)) (Fin (card Γ))` | ✅ 只是改名，**不降符号数** |
| `stepDynTM` | `PvsNP/StepDyn.lean:65` | `TM (Fin k) (Fin K) → TM (StR k K) ΓH`，**一格 = `W` 个子格、一元 `ho^(v+1)` 记值** | ✅ **这是核心的多符号带子重编码机** |
| `sim_round` / `sim_iterate` / `sim_halts` | `SimRel.lean:208+`, `SimIterate.lean:161,224,259` | 一轮 = `M` 走一步；`n` 步停机 ⇒ 仿真机也到 `.halt`（步数 `Σ costOf + 1`） | ✅ 但 **`StR` 只有一个 `.halt`，不记 accept/reject**（`RoundDyn.lean:59-67`） |
| `stepOk_geom` | `PvsNP/DecSem.lean:136` | `∀ i < n, StepOk M W (2k+1) (…run i…)` **自动成立** | ✅ 省掉最烦的几何前提 |
| `decPTM` + `decP_accept_of_accepts` / `decP_accept_iff` / `decP_rej` / `decP_rej_nil` | `DecPad.lean:133,1103`；`DecSem.lean:146,364`；`DecSemNil.lean:231` | **任意 `TM (Fin k) (Fin K)` 的完整判定机：输入 `b :: bs`（位串！），落 accept/reject 区分，终极配置 `⟨…, [], hs, T_final⟩`** | ✅ **比 `stepDynTM` 更合用**——它已经把「accept/reject 区分」补上了 |
| `TranscodeU.encU/decU` | `PvsNP/TranscodeU.lean:305+` | 一元块 `1^k ↔ hw^k`——**但两边都在 `ΓH` 上** | ❌ 不是跨字母表 |
| `SymMap`/`Instantiate` 的 `optBoolToFin` | `ClockH.lean:224`, `Instantiate.lean:55` | `Option Bool → ΓH`（3 → 10，**放大方向**） | ✅ 只有这一向 |

### 1.1 已经有人踩过这坑，写进了文件头

`PvsNP/SliceFamilyH.lean:13` 逐字：

> **B（包 `EvalPolyFin.evalPolyFinTM`）走不通**：那台机的字母表是 `ΓH`（10 个符号），`Option Bool` 只有 3 个，**不存在 `ΓH ↪ Option Bool` 的单射编码，出口定理搬不过来**。

当时（L42）的选择是：**不建转码机，直接在 `Option Bool` 上重造那台机**（`mulC`/`addC` 三段机）。这次同理。

---

## 2. 两条路线造价

### 路线 (A)：分块编码模拟 `Fin 10 → Option Bool`

**做法**：`ΓH = Fin 10` 每个符号写成 **4 格二值块**（`{some false, some true}`，`16 ≥ 10`，单射；`none` 只做空白，绝不出现在块内 ⇒ 块边界无歧义）。每模拟一步：对齐块首（≤4 格）→ 读 4 格（状态里夹 `ΓH` 的 10 个可能值）→ 查 `δ` → 走回写位置 → 写 4 格 → 移到邻块。放大因子：**空间 ×4 + O(1)**，**时间 ×~20 + O(n)**（常数与 `m` 无关；`m` 只进 `t` 本身）。

**依赖**：`decPTM`（已有，给 `ΓH` 上的判定机）；`SymMap` 的 `mapSym_run`（已有，但**用不上**——这层不是换皮而是重编码）。

**必须新写的四块 + 逐块行数估计**：

| 块 | 内容 | 估计 |
|---|---|---|
| ① 块编解码 | `encBlock : ΓH → List (Option Bool)`（定长 4）、单射、`decBlock (encBlock g) = some g`（10 例，`decide` 可关） | 40–70 |
| ② 一步微程序正确性 | 状态 = `Q × Phase`，Phase 含「对齐/读4/算/写4/移位」；核心引理「对齐格局跑 ~20 步 = 新对齐格局，块内容换成 `δ` 结果」。用「4 位读成 `Nat` 再查表」写法把 40 例压成 1 条表引理 | 250–400 |
| ③ 迭代 + 不变式 | 对齐不变式跑满 `t` 步：`N'.run (20·t + c) ≈ N.run t`，需要「每步后重新对齐」的引理 | 150–250 |
| ④ 带子进出转码 | 输入 `b :: bs`（位）→ 块形式；停机后 `⟨_, [], hs, T⟩` → 还原成 `homeBlanks reject y 1`（`RejB` 的口径） | 250–400 |
| ⑤ 总装定理 | 接受/拒绝一致 + 步数/空间显式界 | 100–150 |

**合计 790–1270 行，中位 ~1000。**（②③ 是真风险：`StR` 的 `.halt` 不区分 accept/reject，得靠读带子上的状态段 `ho^(q+1) hz^n'` 反推，或自建状态集——这一步额外 100–200 行，已含在 ② 里。）

### 路线 (B)：把 `RejB`/切片机整体扩到任意 `[Fintype Γ]`

`Option Bool` 在仓里的出现次数：`EnumLoop.lean` **110 处**、`SliceFamilyChain0.lean` **130 处**，全仓 **133 个 `.lean`** 含 `Option Bool`。`RejB` 的下游（`mem_rejectedCandLang`、`rejB_iff_sliceOf`、`SliceFamilyFront0/Chain0/BC/…`、`CertEnum`、`CandidateZone`、`CleanVerifier`…）全都钉死在 3 符号上。

**估计：1500–3000 行改动，且要动已存在的 `.lean`（本 L99 明令禁止）。不推荐。**

---

## 3. 推荐

**推荐：都不建。** 理由三条，按重要性排：

1. **`hbrW` 不是字母表问题。**（`NOTES_L95_SELW.md` §3(c)，已机器钉死）`RejB B y` 讲 `B.run`（无 oracle、要「干净在家拒绝」）；`ODecidesInTime M A W` 讲 `M.orun A`。就算把 `M` 完美归一成 3 符号，`hbrW (Bof W) W` 仍**不由** `W ∈ OracleP A` 推出。这是接口，不是定理。
2. **造价 > 门。** 中位 ~1000 行，超过「< 800 才动手」的闸。
3. **仓里的先例是同意的。** `SliceFamilyH` 面对同一堵墙，选的是「在 `Option Bool` 上重造那台机」，不是「造转码器」。对 `Bof W` 也应如此：**逐 `W` 直接在 `Option Bool` 上造判定机**，把 `m` 消化在「这台机自己的常数」里（`m` 固定 ⇒ 常数可以依赖 `m`）。

### 若将来一定要建，接口契约（照这个写，别改已存在 `.lean`）

新文件 `PvsNP/AlphabetNorm.lean`：

```lean
-- 目标（唯一一条主定理）
theorem toBinTM_spec {Q : Type} [DecidableEq Q] (N : TM Q ΓH) (hblank : N.blank = hz) :
  ∃ (Q' : Type) (_ : DecidableEq Q') (N' : TM Q' (Option Bool)) (c₁ c₂ : ℕ),
    N'.blank = none ∧
    (∀ y, N'.haltsWithin (blockEnc y) (c₁ * (someBound N y) + c₂) ↔ N.haltsWithin y …) ∧
    (接受/拒绝逐个对应) ∧ (空间放大 ≤ 4·S + O(1))
```

**别忘的三个坑**（写机时必踩）：
- **`StR.halt` 不区分 accept/reject**（`RoundDyn.lean:59`）⇒ 必须自己读状态段或自建状态集，**不能**直接把 `stepDynTM` 包一层就完事。
- **`none` 不能出现在块内**，否则空白填充与块内数字混淆 ⇒ 用 4 位二值块（16 组合），不要用 2 格三符号（9 < 10）。
- **`RejB` 要求终极配置逐字等于 `homeBlanks B.reject y 1`**（`SliceFamilyLang.lean:62`）⇒ 停机后必须有一趟「还原原输入 + 收尾空白」的转码，这趟是 ④ 里最贵的一半。

---

## 4. 依赖清单（若要动手，按这个顺序读，别通读）

```
PvsNP/DecPad.lean:133            decPTM 的结构（输入约定 + 终局形态）
PvsNP/DecSem.lean:136,364        stepOk_geom / decP_accept_iff（几何自动化的用法）
PvsNP/SimRel.lean:78,86          EncTape / Rep（编码关系的写法模板）
PvsNP/SimIterate.lean:148,259    StepOk / sim_halts（迭代模板）
PvsNP/SymMap.lean:25-113         mapSym 系列（能复用就别重写）
PvsNP/AlphaBridge.lean:40-120    embAB/decAB（`m ≤ 3` 的现成捷径；`m ≥ 4` 想都别想）
PvsNP/SliceFamilyLang.lean:62    RejB 的终局口径（验收标准）
```

---

## 5. 一句话

**字母表这堵墙是真的（`no_inj_fin_optionBool` 已证），但它不是挡路的那堵。**现成件已经把 `Fin m ⇒ Fin 10` 做完（`decPTM`，含 accept/reject 区分），只差 `Fin 10 ⇒ Option Bool` 一层，估 ~1000 行 > 800 门；而建成它也解不开 `hbrW`（plain vs oracle，L95 §3(c)）。**建议：不建转码器，逐 `W` 直接在 `Option Bool` 上造 `Bof W`。**

---

_侦察：L99 · 未写任何 `.lean` · 未改任何已存在文件_
