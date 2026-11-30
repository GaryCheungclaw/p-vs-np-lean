# L95 · 让 `sel` 真的依赖 `W`（`SliceFamilySelW.lean`）

**状态**：绿。`lake env lean PvsNP/SliceFamilySelW.lean` → **EXIT=0**（仅 mathlib 本地改动 warning）。
新文件 `PvsNP/SliceFamilySelW.lean`，未改任何已存在 `.lean`。
`#print axioms` 全部只 `[propext, Classical.choice, Quot.sound]`（`rejB_swapOut_iff` 连公理都不需要）——零 sorry / 零 `sorryAx` / 零假定理。

---

## 0. 起点（L93 的硬结论）

`PvsNP/AuditVacuity.lean` 已证死两条真空前提：

* `hnil_forallW_unsat`：`∀ W ∈ OracleP A, [] ∉ W` **不可满足**（`Set.univ ∈ OracleP A` 且 `[] ∈ Set.univ`）。
* `sliceFamilyCorrect_const_unsat`：`SliceFamilyCorrect A (fun _ q => sel0 q)`（`sel` 不随 `W` 变）**不可满足**（劈开点 `q = 1, x = []`）。

⇒ 最终 `hNP : SliceFamilyCorrect A sel` 里的 `sel` **必须真的依赖 `W`**。本文件就是把这个「依赖」补上，并把「依赖」到底能不能由 `OracleP A` 现成喂上，机器核算清楚。

---

## 1. `selW` 的签名

```lean
noncomputable def selW
    (Bof : Language → TM Qb (Option Bool)) (l : List ℕ)
    (Hof : List ℕ → TM QH (Option Bool)) (CT : TM QCT (Option Bool))
    (d : ℕ) : Language → ℕ[X] → SliceMachine :=
  fun W q => SliceFamilyCoeffs.sliceMachineForAll (Bof W) l Hof CT d q
```

* 唯一 `W`-入口是 `B := Bof W` ⇒ `W` 真的流进机器族（`selW_eq : … = sliceMachineForAll (Bof W) … d q`，`rfl`）。
* **`d` 取全局常数**（不是 L90 的逐 `q` `D`）。原因见 §3 末：`sliceFamilyCorrect_v3` / `sliceFamilyCorrect_pointwise` 的 `hspace` 是对 `∀ q` 拿**同一个** `d` 陈述的，逐 `q` `D` 会在这条 `hspace` 上出现变量捕获、无法直接调 V3。逐 `q` 版 `selWD`（L90 形状）本文件**只给定义、不作正确性声称**——它缺一个 `sliceFamilyCorrect_v3D`（见 §5 剩余槽）。

---

## 2. `Bof := swapOut` 时的 `hbrW` 到底是什么（把「取判定机 swapHalt」摊平）

`RejB B y := ∃ t, B.run t (homeBlanks B.start y 1) = homeBlanks B.reject y 1`。

`B.swapOut` 只换 `accept/reject`、轨迹逐字不变（`TM.swapOut_run`）⇒

* `rejB_swapOut_iff`：`RejB B.swapOut y ↔ ∃ t, B.run t (homeBlanks B.start y 1) = homeBlanks B.accept y 1`（**无公理**）。
* `hbrW_swapOut_iff`：`(∀ m y, |y|=m → RejB B.swapOut y ↔ y ∈ W) ↔ (∀ m y, |y|=m → ((∃t, B 干净在家接受 y) ↔ y ∈ W))`。

也就是说：**「取判定机 `swapHalt` 去填 `hbrW`」这一步的全部内容，就是「`B` 在 plain（无 oracle）跑动上干净地在家接受恰好 `W`」**。以下三道墙说明它为什么**不能**由 `ODecidesInTime` 无条件给到。

---

## 3. 三道硬墙（机器核算，全部无条件）

### 3(a) 单个 `B` 服务不了所有 `W` — `no_single_B_for_all_W`
`SliceFamilyHbr.hbr_unsat` 原样：`B` 与 `W` 无关时，`hbrW` 对全部 `W ∈ OracleP A` 恒假。⇒ **`Bof` 必须随 `W` 变**（这正是 `selW` 的动机）。

### 3(b) 字母表基数 — `card_optionBool` / `no_inj_fin_optionBool`
* `Fintype.card (Option Bool) = 3`（`card_optionBool`）。
* `m ≥ 4` 时**不存在** `Fin m ↪ Option Bool`（`no_inj_fin_optionBool`，`Fintype.card_le_of_injective` + `omega`）。

`OracleP A` 的判定机是 `OTM (Fin k) (Fin m)`，`m` **任意**；`RejB` 只收 `TM Qb (Option Bool)`。所以「`Bof W := swapHalt (M 的底层机)`」在 `m ≥ 4` 时**连类型都对不上**（`M.toTM : TM (Fin k) (Fin m)`，而 `RejB` 要 `Option Bool`）；`mapSym` 也救不了（需单射，`Fin m ↪ Option Bool` 对 `m ≥ 4` 不存在）。这是第一道硬墙。

### 3(c) oracle 跑动 vs plain 跑动
`ODecidesInTime M A W` 讲的是 **`M.orun A`（带 oracle）**；`RejB` 用的是 **`B.run`（无 oracle）**。`RejB` 的签名里根本没有 `A`。⇒ `hbrW_eq_rejLang`：能填 `hbrW` 的 `W` **必须逐字等于** `{y | RejB B y}`（纯 `TM` 可拒语言 / c.e.）。而 `OracleP A` 对**任意** `A` 都给不出这个保证（取 `A` 不可计算时，`OracleP A` 含非 c.e. 语言）。这条不做机器否证（要证「存在 `M`」就会量化到不可计算语言，超本项目框架），但 `hbrW_swapOut_iff` + `hbrW_eq_rejLang` 已把「差在哪」钉死：**差在 `ODecidesInTime` 是 oracle 口径、`RejB` 是 plain 口径，且需要「干净在家停机」这个额外条件**。

**结论（诚实）**：`hbrW (Bof W) W` **不能**由 `W ∈ OracleP A` 现成给出。它是一条**真正的接口**（同 L82 的定位）：`Bof W` 必须是「plain 干净接受恰好 `W`」的机器。`W = ∅`（`accAllTM` 那类）与 `W = Set.univ` 这类**平凡可判**的切片能满足，但一般不保证。

---

## 4. 装配骨架（§3，主交付）— `sliceFamilyCorrect_selW`

```lean
theorem sliceFamilyCorrect_selW
    (Bof) (l Hof CT) (d) (A)
    (hH hCT hblank hne hsA hsR hl hbrW b hclean hspace hchain0 hnotRejB)  -- 见下
    : SliceFamilyCorrect A (selW Bof l Hof CT d)
```

证明就是**把 V3 逐 `W` 取**：`intro W q hW x`，调 `sliceFamilyCorrect_v3 (Bof W) … d … hW`，每个 `W` 用自己的 `B := Bof W`，用自己的 `hbrW (Bof W) W`，因此**不需要** `∀W` 的 `hnil`（`hnil` 由 V3 内部 `hnil_of_not_rejB` 逐点现证）。最后 `simpa only [selW_eq]` 把 `sliceMachineForAll (Bof W) … d q` 对回 `selW … W q`。

**这条骨架成没成：成了**，且全 axiom-clean。

---

## 5. 还剩哪几条槽（都是**逐 `W`**，除 `hl`）

`sliceFamilyCorrect_selW` 的假设包就是 V3 前提的 `∀ W ∈ OracleP A` 版本；逐条：

| 槽 | 内容 | 状态 |
|---|---|---|
| `hH` | Horner 站 `Station (Hof coeffs) …`（其实与 `B` 无关 ⇒ 可退成单一前提） | 未填，但与 `W` 无关 |
| `hCT` | `Station CT … (EnumChainFull.entryTape (Bof W) l m)` | 未填（随 `Bof W`） |
| `hblank`/`hne`/`hsA`/`hsR` | `Bof W` 的结构 sanity（`blank=none`、`reject≠accept`、`start∉{accept,reject}`） | 未填（随 `Bof W`） |
| `hl` | `l ≠ []` | **单一**，常数，按构造可满足 |
| **`hbrW`** | `∀ m y, RejB (Bof W) y ↔ y ∈ W` | **未填；这是核**，见 §2/§3——是接口不是定理 |
| `hclean` | `CleanHaltsPTB (Bof W) m (b m) 1` | 未填 |
| **`hspace`** | 空间 `≤ S = |x|^d + d`（对 `Bof W`） | **未填；即老的 `hPsp` 槽**（另加 `hCsp`/halt 视分支） |
| `hchain0` | `q.eval |x| = 0` 时链不落 accept | 未填 |
| `hnotRejB` | `¬ RejB (Bof W) []` | 未填 |

**额外**：若要用 L90 的逐 `q` `D`（`selWD`），还缺一个 `sliceFamilyCorrect_v3D`（把 V3 的 `hspace` 从全局 `d` 改成逐 `q` `D(q)`），**这是本文件没做的一格**。

> 按任务原话「应只剩 `hPsp`」——实际不是。`selW` 把「`sel` 依赖 `W`」补上了，但 `hbrW` 本身是**接口**（§2/§3 已证它 ≢ `ODecidesInTime` 的推论），且 `hblank/hne/hsA/hsR/hCT/hclean/hchain0/hnotRejB` 都还得对每台 `Bof W` 单独成立。`hPsp` 只是其中空间那一格。

---

## 6. 一句话总结

* `selW` **依赖 `W` 了**（`B := Bof W`；且 §4 证死「不依赖 `W`」即不可满足）。
* `selW` 的正确性 **⟺ 逐 `W` 的 `hbrW (Bof W) W`**；而这一步**不能**由 `OracleP A` 现成给到（三道墙：单 B / 字母表基数 / oracle-vs-plain）。
* 「`Bof W := swapHalt (M 的底层机)`」这条路：**类型上在 `m ≥ 4` 就不成立**，`m ≤ 3` 时等价于「`M` 在 plain 跑动上干净在家接受 `W`」，**不是** `ODecidesInTime` 的推论。
* 装配骨架成立，但**不要**把 `hbrW` 当已填——它是接口。剩下的真槽：`hbrW`（核）、`hspace`（`hPsp`）、`hCT`、`hclean`、`hchain0`、`hnotRejB`、结构 sanity 四条、以及逐 `q` `D` 的 `v3D`。
