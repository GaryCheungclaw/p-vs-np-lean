# T21 · 那台判定器 `B` 的存在性（判断 + 一条新定理）

仓库：`projects/frontier/p-vs-np-lean`，起点 HEAD `51cb20e`（T19）。
本笔记对应 `PvsNP/DeciderExists.lean`（零 sorry，公理 ⊆ {propext, Classical.choice, Quot.sound}）。

## 0. 一句话

**选方向 1（可构造）**：`B` 数学上存在，缺的是一台**通用模拟机**（标准定理，不是开放问题）。
但在写它之前发现并证死了一个**前置规格问题**：`upspaceOracle` 用的枚举是 `Classical.choose`
的任意满射，**「PSPACE 的 tag oracle」不是被『满射』唯一确定的**（新定理
`tagOracle_enum_dependent` / `tagOracle_not_canonical`）。
所以「`B` 对 `upspaceOracle` 存在吗」在这套定义下不是良定的机器问题；
能良定问的是「对 `upspaceOracleC`（`spaceDeciderOf` 那支）存在吗」—— 那一支是**可计算 def**。

## 1. 为什么是方向 1，而不是 2 或 3

| 方向 | 判定 | 依据 |
|---|---|---|
| 1 可构造 | ✅ 选它 | `FlipAccept B j`（`HFlipReal.lean:76`）只要一台普通 `TM`：没有 oracle 槽、**没有空间上界**、`∃ t` 不设步数上限。`OtmAccept j` 展开只是「OTM 跑 `p(|s|)` 步」，每次 oracle 查询要「解 tag → 跑那台机」——通用解释器能做，步数天文数字但有限。 |
| 2 与已有定理冲突 ⇒ 不可构造 | ❌ 站不住 | T7 的 `query_space_unbounded`（`OracleAsk.lean:104`）只否定 `AnswersUpspaceInSpace D`（**固定**预算 `|n|^D+D` 的一台机，`OracleAsk.lean:60`）；`FlipAccept` 的定义式里根本不出现 `D`（`flipAccept_unfold` 的类型即证据），所以那条定理**射程外**。没有任何已有定理与「空间不设限的普通 TM 存在」冲突。 |
| 3 等价于已分类的开放问题 | ❌ 不是 | 缺的那台机是通用图灵机（1936，已解）；不是 P vs NP 式的开放问题。真正没解决的是**形式化工作量**，不是数学。 |

## 2. 本文件证了什么（4 条真定理）

| 定理 | 内容 |
|---|---|
| `upspaceOracle_eq_tagOracle` | `upspaceOracle = tagOracle enumSpaceDecider`（`rfl`）|
| `upspaceOracleC_eq_tagOracle` | `upspaceOracleC = tagOracle spaceDeciderOf` |
| **`tagOracle_enum_dependent`** | **∃ 两条满射 `e₁ e₂`，`tagOracle e₁ ≠ tagOracle e₂`** |
| **`tagOracle_not_canonical`** | **¬ ∀ 满射 e, `tagOracle e = tagOracle spaceDeciderOf`** |

机制（一句话）：`tagEncode 0 []` 这个 tag 只能解出 `(0, [])`（`tagEncode_injective`），
所以两条枚举在 0 号放「全收机」还是「全拒机」，答案就在同一个 tag 上分叉。
⇒ 同一个类 PSPACE 有两套都合法的「tag oracle」，值不同。

## 3. 这为什么是要害（一句话讲给 Gary）

`Collapse.lean:38` 的 `collapseA := upspaceOracle`、`SelfRefSem` 的 `OtmAccept`、`hsem` 全建在
`enumSpaceDecider`（= `Classical.choose (exists_surjective_nat SpaceDecider)`）上。
`Classical.choose` 挑哪支**没有任何定理说**，于是：
- 无法从仓库推出它可计算 ⇒ 也无法推出「`B` 存在」；
- 而唯一可证「由可计算 def 给出」的是 `upspaceOracleC`（`spaceDeciderOf`，`SpaceEnum.lean:120`），
  本文件证明它与「任意枚举的 tag oracle」不是同一个规格族。
⇒ 对 `upspaceOracle` 谈「`B` 存在」= 谈一个未钉住的对象。**规格得先钉。**

### 建议的最小修法（不动任何已存在 `.lean`，供 T22 决策）

把 `SpaceSim.upspaceOracle` 的定义换成 `spaceDeciderOf` 那一支（等价于让它 `= upspaceOracleC`），
则所有 tag 引理（`upspaceOracle_tag_iff` 等）由 `spaceDeciderOf_code` + `upspaceOracleC_tag_iff` 平移，
`SpaceEnum` 里那条 `_iff` 变成 `rfl` 级。代价：`Collapse`/`HardSlice`/`TagDecide` 里引用
`upspaceOracle` 的证明要重验（都是 tag 值层面的，机械）。

## 4. 还剩什么（精确，两条都是 `Prop`，不是定理）

`PvsNP/DeciderExists.lean` 末尾：

```
def UniversalSpaceSim : Prop :=
  ∃ (U : TM Bool (Option Bool)), ∀ w,
    ((∃ t, (U.run t (U.init w)).state = U.accept) ↔ upspaceOracleC w = true)

def DeciderExistsFor (j : ℕ) : Prop := ∃ (B : TM Bool (Option Bool)), FlipAccept B j
```

1. **`UniversalSpaceSim`**：一台通用模拟机。**无步数上界、无空间上界**（`∃ t` 吸收一切），
   这正是 T7/T19 打不到它的原因；标准证明 = 解 tag → 取 `spaceDeciderOf i` → 跑
   `acceptsInSpace`（其步数上限 `configCount` 是**有限**的，所以每次查询都停机）。
2. **组合引理（未写成 Prop，因为要引入 `orun` 的机层替换结构）**：
   `UniversalSpaceSim` 给出后，把 `OtmAccept` 里 `orun upspaceOracle` 的每次查询替换成跑 `U`，
   得 `DeciderExistsFor j`。这是「OTM 的 oracle 调用内联成子机」的标准编译器活，也要机器工程。

两条都不与已有定理冲突。证出即 `∀ j, DeciderExistsFor j`（含 `hsem` 要的那个 `j`）。

## 5. 对 T18/T19 结论的修订（诚实标注）

T18 笔记说「`hflip` 是结构性假设，不是可证命题」—— 结论仍对（`B` 是自由参数，不能 ∀），
但**原因要改半句**：不是「造不出」，而是「(a) 规格没钉住枚举，(b) 缺通用模拟机」。
T19 的 `flipAccept_satisfiable`（∃ j B）不受影响（那个实例用的是恒假 `OtmAccept`，与 oracle 无关）。
