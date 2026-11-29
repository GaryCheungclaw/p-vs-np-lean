# L60 · 鸽笼计数：`PigeonholeAccept` + `hT0`

文件：`PvsNP/SliceFamilyPigeon.lean`（新增，412 行；零 sorry，公理只 `propext / Classical.choice / Quot.sound`）
gate：`lake env lean PvsNP/SliceFamilyPigeon.lean` → `EXIT=0`

---

## 0. 交付对照（对着任务书三条）

| 任务书 | 结果 |
|---|---|
| 1. `PigeonholeAccept` | ✅ **证成**（`PvsNP.pigeonholeAccept (k m : ℕ) : SliceFamilySpace.PigeonholeAccept k m`） |
| 2. `hfront` 实例 | ✅ 给逐点版 + `∃d` 版包装；⚠️ 但证明它**对 `hT0` 是多余的**（见 §3） |
| 3. `NOTES_L60_PIGEON.md` | ✅ 本文件 |

额外（超出任务书、价值最大的一条）：**`sliceFamilyCorrect_all` 的 `hT0` 前提被整条删掉**
（`PvsNP.sliceFamilyCorrect_all_pigeon`），且顺带发现原定理的 `hT0` **陈述不可满足**（§4）。

---

## 1. `configCount` 的口径（逐字）

```lean
-- PvsNP/SpaceSim.lean:27
def configCount (k m S : ℕ) : ℕ := k * (S + 1) * (m + 1) ^ S + 1
```

就是「状态 `k` 选 · 带子内容长度 ≤ `S`（`(m+1)^S` 个补位编码）· `left` 分割点 `S+1` 选」
再 `+1`。它之所以是**合法上界**而不是精确计数，是因为 `Pigeonhole.lean` 用
`encode : {c // c.space ≤ S} → Fin k × (Fin (S+1) × (Fin S → Option (Fin m)))`
（`encode_injective` + `Fintype.card_le_of_injective`）给出 `card_cfg_le`：

```lean
theorem card_cfg_le : Fintype.card {c : Cfg (Fin k) (Fin m) // c.space ≤ S} ≤ configCount k m S
```

⚠️ 这条只对 `Fin k / Fin m` 成立。`sliceMachineForAll` 的裸机状态是
`FrontState QH QCT Qb l`、字母表是 `Option Bool`，**不是** `Fin`，所以不能直接用
`card_cfg_le`（也不能用 `exists_repeat_of_space`）——这是本文件必须先做 §2 的原因。

---

## 2. 鸽笼引理的精确陈述（本文件证了什么）

一般化：`card Q ≤ k`、`card Γ ≤ m`（覆盖 `FrontState`/`Option Bool` 的需求），编码照抄
`Pigeonhole.lean`（`tapeOfG / padG / eq_of_padG / cfg_extG / encodeG / encodeG_inj`）。

```lean
theorem exists_repeat_of_spaceG (M : TM Q Γ) (c0 : Cfg Q Γ) {k m S : ℕ}
    (hk : Fintype.card Q ≤ k) (hm : Fintype.card Γ ≤ m)
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i c0).space ≤ S) :
    ∃ i j, i < j ∧ j ≤ configCount k m S ∧ M.run i c0 = M.run j c0
```

```lean
theorem exists_accept_le_of_space (M : TM Q Γ) (c0 : Cfg Q Γ) {k m S : ℕ}
    (hk : Fintype.card Q ≤ k) (hm : Fintype.card Γ ≤ m)
    (hspace : ∀ i, i ≤ configCount k m S → (M.run i c0).space ≤ S)
    (hacc : ∃ t, (M.run t c0).state = M.accept) :
    ∃ t ≤ configCount k m S, (M.run t c0).state = M.accept
```

**证法（5 行）**：编码 `f i := encodeG (run i c0)` 打进
`Q × (Fin (S+1) × (Fin S → Option Γ))`，卡片数
`|Q|·(S+1)·(|Γ|+1)^S ≤ k·(S+1)·(m+1)^S ≤ configCount k m S < configCount k m S + 1`；
`Fintype.exists_ne_map_eq_of_card_lt` 给 `i ≠ j` 同编码 ⇒ `encodeG_inj` ⇒ `run i = run j`；
再把 L54 已有的 `halts_within_budget`（`TimeBridge.lean`，纯周期化，无计数）套上：
接受态是停机态 ⇒ 见证可搬到 `≤ configCount` 且在同一个格局。

由此：

```lean
theorem pigeonholeAccept (k m : ℕ) : SliceFamilySpace.PigeonholeAccept k m
```

**空间前提的最弱形式**：本文件用的是 `∀ i ≤ configCount k m S`（不是 `∀ t`），
这正好等于 `sliceFamilyCorrect_all` 里 `hspace` 的形状（`∀ t ≤ T`），所以插件式可用。
「全程 `space ≤ S`」版另有 `exists_accept_le_of_space_all`。

**一处实现口径（给后续）**：没有为 `{c : Cfg Q Γ // c.space ≤ S}` 建全局
`Fintype` **实例**——`Pigeonhole.lean` 已有 `Fin` 版实例，一般版同时可用时
`Fintype.card` 会受实例选择影响，容易出现「陈述与证明用了不同实例」。改成直接对
编码类型 `Q × (Fin (S+1) × (Fin S → Option Γ))` 计数，绕开这件事。

---

## 3. `hT0` 消到什么程度

`hT0` 的原始形状（`SliceFamilySpace.sliceFamilyCorrect_all`）：

```lean
(hT0 : ∀ q x, 1 ≤ q.eval |x| → ∃ T0 ≤ (sliceMachineForAll …).T |x|, rawChain.run T0 init = accept)
```

本文件给两条：

```lean
-- 机器版：只要「某步接受」+ 空间到 T 为止
theorem chain_accept_within_configCount (…) (hspace) (hacc) :
  ∃ T0 ≤ (sliceMachineForAll B l Hof CT d q).T x.length, chainOf ….run T0 ….init = ….accept

-- 语言半版：x ∈ sliceOf W q ⇒ 上面那条（前提清单与 sliceFamilyCorrect_all 逐字对齐）
theorem hT0_of_mem_slice (…) (hH) (hCTs) (hblank) (hne) (hsA) (hsR) (hl) (hbr)
  (b) (hclean) (hspace) (q) (x) (hm) (hx : x ∈ sliceOf W q) : ∃ T0 ≤ T, …
```

**结论：`hT0` 完全消掉**，条件是把它挂在 `x ∈ sliceOf W q` 上（见 §4 为什么必须挂）。
`k = |FrontState| + 1`、`m = 3` 直接吃鸽笼，`d` 取任意值都行。

### 3.1 为什么 `hfront`（前端步数账）对 `hT0` 是多余的

L54 §3 表写的是「`hT0` = `PigeonholeAccept` + 前端步数界实例」。**第二半不需要**：

* 语言半（`sliceMachineForAll_accepts_iff`）给的是「**存在** `T0`」；
* 鸽笼把任何接受见证压进 `configCount`，与 `frontSteps` 无关；
* `d` 只出现在 `T` 与 `S` 里，鸽笼对任意 `d` 都成立。

`frontSteps_le_configCount`（L50）真正有用的场合是「**不**靠鸽笼、直接把前端步数
算出来」那条路线。本文件仍按要求给包装（`hfront_le_configCount`、
`exists_d_hfront_le_configCount`），但**它离可用还差数值内容**：
`hsteps n` / `ctsteps n` 的具体值（`EvalPolyTM` 与 `CT` 真机的步数）不在本文件范围。

---

## 4. ⚠️ 发现：`sliceFamilyCorrect_all` 的 `hT0` 陈述不可满足（原定理真空）

原 `hT0` 是**无条件**的：`∀ q x, 1 ≤ q.eval |x| → ∃ T0 ≤ T, run T0 init = accept`。
但语言半（同仓库已证）说

```lean
(∃ T, (rawChain …).run T (… .init x)).state = ….accept  ↔  x ∈ sliceOf W q
```

所以只要存在一个非成员 `x`（`1 ≤ q.eval |x|` 且 `x ∉ sliceOf W q`）——一般 `W` 都有——
`hT0` 就要求「非成员也接受」，直接矛盾。⇒ 原 `sliceFamilyCorrect_all` 的前提
在一般情况下**不可能同时成立**，定理是真空成立的。这不是证明错误，是**前提形状错**
（该条件只在对 `x ∈ sliceOf W q` 时才成立）。

修正版（本文件 §4）：

```lean
theorem sliceFamilyCorrect_all_pigeon
    (B l Hof CT d A) {W} {hsteps ctsteps}
    (hH) (hCTs) (hblank) (hne) (hsA) (hsR) (hl) (hbr) (b) (hclean)
    (hspace : ∀ q x, 1 ≤ q.eval |x| → ∀ t ≤ T, (chainOf …).run t … |>.space ≤ (….S |x|))
    (hzero : ∀ q x, q.eval |x| = 0 → x ∉ sliceOf W q ∧ ¬ ∃ T0, …… = ….accept) :
    ∀ q x, (x ∈ sliceOf W q ↔ OAcceptsInSpace (sliceMachineForAll …).M A x (….S |x|) (….T |x|))
```

`hT0` **不在前提里**（内部由 `hT0_of_mem_slice` 推出）。剩两条真前提：

| # | 前提 | 缺什么 |
|---|---|---|
| 1 | `hspace` | **D**：全程 `space ≤ |x|^d + d`（L54 §1.3 的三条机器事实；未变） |
| 2 | `hzero` | 退化格 `q.eval |x| = 0` 的两条语义事实（L54 已列；未变） |

原定理的 `hT0` 前提删除后，`hT0` 这一格从「缺」变成「已填」。

---

## 5. 名字清单（新文件）

| 名字 | 作用 |
|---|---|
| `tapeOfG` / `padG` / `eq_of_padG` / `cfg_extG` | 一般 `Q, Γ` 的带子编码地基 |
| `encodeG` / `encodeG_inj` | 配置 → `Q × (Fin (S+1) × (Fin S → Option Γ))`，单射 |
| `exists_repeat_of_spaceG` | 鸽笼（一般版） |
| `exists_accept_le_of_space` | 接受见证压进 `configCount`（空间只需 `[0, configCount]`） |
| `exists_accept_le_of_space_all` | 同上，空间「全程」版 |
| **`pigeonholeAccept`** | **`SliceFamilySpace.PigeonholeAccept k m` 的证明** |
| `chainOf` | 裸机简写（`= SliceFamilySpace.rawChain`，定义等价） |
| `chain_accept_within_configCount` | `hT0` 机器版 |
| `hT0_of_mem_slice` | `hT0` 语言半版（挂 `x ∈ sliceOf`） |
| **`sliceFamilyCorrect_all_pigeon`** | **`hT0` 前提已删的装配** |
| `hfront_le_configCount` / `exists_d_hfront_le_configCount` | `hfront` 步数账包装 |

---

## 6. 坑（给后续）

1. `sliceMachineForAll … .T n` 是 `rfl` 等于 `configCount (|FrontState|+1) 3 (n^d+d)` 的
   （`sliceMachineForAll_T` 是 `:= rfl`），所以 `rw [sliceMachineForAll_T]` 之后
   鸽笼的 `k/m` 直接对号，不需要任何 reindex/mapSym 搬运。
2. 别给 `{c // c.space ≤ S}` 建第二个全局 `Fintype` 实例（§2 末）。
3. `open X (name)` 只在**当前 section** 生效；跨 section 要重开（本文件 §4 重开过一次）。
4. `halts_within_budget` 的 `N` 不可推断，要显式 `(N := configCount k m S)`。
5. 一般版鸽笼的 `hspace` 只需 `[0, configCount]`；别照抄「全程」版把前提加强，
   否则 `sliceFamilyCorrect_all` 的 `hspace`（只到 `T`）插不进来。
