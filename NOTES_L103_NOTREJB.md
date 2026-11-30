# L103 · `hbrW` ∧ `hnotRejB` 联合不可满足 → v5 修法

机检：`PvsNP/SliceFamilyV5.lean`，`lake env lean` **EXIT=0**，零 sorry/admit。

## 1. 冲突逐字（v4 前提包，`SliceFamilyV4.lean:40-109`）

```
hbrW     : ∀ W : Language, W ∈ OracleP A → ∀ (m : ℕ) (y : List Bool), y.length = m →
             (SliceFamilyLang.RejB (Bof W) y ↔ y ∈ W)
hnotRejB : ∀ W : Language, W ∈ OracleP A → ¬ SliceFamilyLang.RejB (Bof W) []
```

* `SliceFamilyHbr.univ_mem_oracleP`（`:132`）：`Set.univ ∈ OracleP A` **真**（对任何 `A`）。
* 取 `W := ⊤`、`y := []`、`m := 0`：`hbrW` ⇒ `RejB (Bof ⊤) [] ↔ [] ∈ ⊤`，右边真 ⇒ `RejB (Bof ⊤) []`。
* `hnotRejB` 取 `W := ⊤` ⇒ `¬ RejB (Bof ⊤) []`。**矛盾。**

机检：`v4_slots_unsat`（§1）——**前提集对任何 `A` 空满足**，v4 的结论是被污染的。

## 2. 两条候选修法的死因（都不是「偏好问题」，是**仍然空满足**或**破坏 BGS**）

### (A) 收窄 `hbrW` 到 `m ≥ 1`
`hbrW` 不再谈 `y = []`，矛盾消失——**但** `hnil : [] ∉ W` 必须另立前提，
而 `SliceFamilyFinal.lean:22-25` 已写死：凡「关于 `W` 的前提」必须对**每个**
`W ∈ OracleP A` 成立，否则定理就是假的。于是需要
`∀ W ∈ OracleP A, [] ∉ W`，而 `⊤ ∈ OracleP A` 且 `[] ∈ ⊤` ⇒
**`hnil_all_unsat`**（§2 机检）。**(A) 只是把矛盾从 `hbrW` 搬到 `hnil`，没修。**

### (B) 把 `W` 量化域收到 `{W | [] ∉ W}`
`⊤` 不在该子族（`univ_not_nil_free`，§2）。但 `SliceFamilyCorrect`（`FinalBGS.lean:135`）
与 `NPSliceSearchWith`、以及 BGS 对角化**都要 `∀ W ∈ OracleP A`（含 `⊤`）**。
等价改写在 `npsliceSearchWith_of_sliceFamily`（`FinalBGS.lean:150`）里是逐字 `∀ W q, W ∈ OracleP A`。
收窄 ⇒ 掉一个 oracle ⇒ **BGS 结论不成立**。**(B) 破坏 BGS，不能用。**

> 关键判断（任务里问的那条）：**BGS 确实要 `W` 在 `OracleP A` 里任意取，
> 尤其含 `⊤`**。所以任何把 `⊤`（或一般「含 `[]` 的 `W`」）排除掉的收窄都会伤对角化。
> (A)/(B) 都踩这条。

## 3. 第三条修法（C）：删 `hnotRejB`，把零切片槽说成**真话**

真相：`q.eval |x| = 0` 时零长候选只有 `[]`，于是
`x ∈ sliceOf W q ↔ [] ∈ W ↔ RejB (Bof W) []`
（`mem_sliceOf_eval_zero` + `rejB_nil_iff`，**全部由 `hbrW` 白送** ⇒ `zeroSlot_of_hbrW`）。

v4 的 `hchain0` 写的是「零处**永不接受**」——这对 `⊤` 是**假**的：
`sliceOf ⊤ q` 在零处是全语言（`sliceOf_univ_zero`）。所以 `hchain0` 的形状本身错了，
`hnotRejB` 只是这个错形状的显影剂。

**v5 形状**（`SliceFamilyV5.lean` §5）：
* `hbrW` 原样；
* **删 `hnotRejB`**；
* `hchain0`（永不接受）→ `SliceZeroSlot Bof W : ∀ q x, q.eval |x| = 0 → (x ∈ sliceOf W q ↔ RejB (Bof W) [])`，
  且它**不是前提**（`zeroSlot_of_hbrW` 零前提现证）。
* 其余 `hblank/hne/hsA/hsR/hclean/hspace` 原样。

⇒ v5 前提集是 v4 的**真子集**，`∀ W ∈ OracleP A` 全保留（不伤 BGS），且 `⊤` 处不再矛盾。

## 4. 非真空模型（显式，机检）

| 模型 | `A` | `Bof` | `W` | `RejB` | 零切片两边 |
|---|---|---|---|---|---|
| `v5_sat_univ` | 任意 | `rejAllTM`（`start=reject=1`，零步停 reject） | `⊤` | 恒真（`rejAllTM_rej`） | 真 ↔ 真 |
| `v5_sat_empty` | 任意 | `accAllTM`（`start=accept=0`，永不 reject） | `∅` | 恒假（`accAllTM_not_rej`） | 假 ↔ 假 |

两条都同时满足 `hbrW` + `SliceZeroSlot`，且 `⊤`/`∅` 都在 `OracleP A`（`univ_mem_oracleP`/`empty_mem_oracleP`）。
**`⊤` 就是 v4 死掉的那个点，现在活着** ⇒ 不是「前提集空满足」糊过去的，有具体见证（`v5_language_half_sat`）。

## 5. 诚实边界（没做的）

* **语言半（`hbrW` + 零切片槽）已非真空**（§4）。
* **机器侧**未做：v5 要的是链在零候选时**实际接受** ⟺ `RejB (Bof W) []`。
  这是构造义务，与 v4 的 `hspace`（`1 ≤ q.eval |x|` 分支的正向正确性）同属未填槽，
  本任务不声称已填，也不假装它已填。
* 另：`hbrW` 对 `A` 无感（`RejB` 签名里没 `A`），所以「`∀ W ∈ OracleP A` 都能填 `hbrW`」
  还压着 `SliceFamilySelW` §2 的硬化障碍（`m ≥ 4` 字母表基数、oracle 跑动 vs plain 跑动）。
  这和本次的「`⊤` 点矛盾」是**两个不同的病**，别混。
