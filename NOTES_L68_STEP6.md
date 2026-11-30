# L68 · 通用机总装：δ 引擎抬到六符号 —— 以及「按原样焊」被证否

> 文件：`PvsNP/UniversalStep6.lean`（**EXIT=0**，339 行，零 sorry / 零 admit / 零新 axiom）
> `import PvsNP.UniversalDelta`，**不改任何已存在 `.lean`**。
> gate：`lake env lean PvsNP/UniversalStep6.lean` → `EXIT=0`（唯一输出是 mathlib 仓库本地改动的环境警告，与本文件无关）。

## §0 出口判词（先说实话）

| 任务条目 | 状态 | 名字 |
|---|---|---|
| 1. `step6TM` = `copySpan6 ▸ navTo ▸ deltaEngine ▸ rewriteT ▸ shift` 串成一台机 | ❌ **按原样不可行（已证否）** | `no_cfgSym_f6_eq_layOf6` / `copySpan6_not_layOf6` |
| 1'. δ 引擎抬到 `Sym6`（总装必需的一块） | ✅ | `deltaEngine6` / `deltaEngine6_run` / `deltaEngine6_tape` / `deltaEngine6_steps` / `deltaEngine6_space` |
| 2. `step6TM_run`（跑完解码 = `layStep6 …`） | ❌ **未成**（原因见 §2，不是符号不是解码，是**段机基底字母表**） | —— |
| 3. `K6` 状态账 | ✅（引擎零新增状态；导航项从 L53 的占位 `2` 换成**真的 `d+1`**） | `K6b` / `K6b_le_K6` / `K6b_le` |
| 3'. 导航段 `navTo`（右走机，`n+1` 个状态） | ✅ **建了并证明** | `navTM` / `navTM_step'` / `navTM_run` / `take_reverse_cons` / `headD_take_reverse` |
| 4. 本 NOTES | ✅ | §1–§5 |
| 5. 装配侧接口（落点有锚骨架 ⇒ 解码逐字段） | ✅ | `decLay6_shape_pre` / `decLay6_shape` / `layOf6_eq_shape` |

**一句话**：δ 引擎这一块**抬上来了**（`deltaEngine6`，落点逐字、步数、空间全绿）；
但「拿 `copySpan6` + 引擎直接 `TM.seq` 焊成整机」这条路**在机器级就是不可能**的，
而且**不是** L53 以为的那种「缺一台引擎」——引擎已经不缺了。缺的是**段机的基底字母表**：
`copySpan6` / `mapTM f6 _` 这类抬升只在「整条带子都是 `f6` 的像」上成立，
而 `f6` 的像**不含 `mkA`/`mkB`**；布局 `layOf6` 的语法里**必须有** `mkA`。
两者互斥，定理 `no_cfgSym_f6_eq_layOf6` 把这条互斥钉死。

## §1 正面：`deltaEngine6` = `mapTM f6 dec6 deltaEngineTM`

- `deltaEngine6 U w : TM (DSt k) Sym6`，状态集**不变**（`mapTM` 不动状态），所以 `K6` 的引擎项不变。
- **`deltaEngine6_run`**：`7w+3` 步后，`cfgSym f6 ⟨go1 0, pre, some true, bits.tail ++ none::post⟩`
  ↦ `cfgSym f6 ⟨haltAccept, bits'^rev ++ pre, none, post⟩`（`bits' = bitsList w (entryOf U q a)`）。
  证明只两行：`mapTM_run`（`cfgSym` 与 `run` 交换）+ `deltaEngine_run`。
- **`deltaEngine6_tape`**（摊平形状，**引用时最有用**）：
  `tapeOf 落点 = (pre.reverse ++ bitsList w (entryOf U q a) ++ [␣] ++ post).map f6`。
  ⇒ 表项在带子上是**正序**的（`left` 里存的是逆序，摊平后正过来），**头停在表项之后的空白上**。
- `deltaEngine6_steps`（进接受态）/ `deltaEngine6_space`（`|pre|+3w+1+|post|`，不越界）。

三条都过 `#print axioms`：⊆ `{propext, Classical.choice, Quot.sound}`。

## §2 反面（本段真正的结论）：为什么整机拼不起来

### §2.1 定理（不是猜测）

```
f6_ne_mkA : f6 o ≠ mkA          f6_ne_mkB : f6 o ≠ mkB        （L53 已证）
tapeOf_cfgSym_f6_no_mkA : ∀ x ∈ tapeOf (cfgSym f6 c), x ≠ mkA
tapeOf_cfgSym_f6_no_mkB : ∀ x ∈ tapeOf (cfgSym f6 c), x ≠ mkB
mkA_mem_layOf6 / mkB_mem_layOf6 : mkA ∈ layOf6 … / mkB ∈ layOf6 …
★ no_cfgSym_f6_eq_layOf6 : tapeOf (cfgSym f6 c) ≠ layOf6 w d e L R
★ copySpan6_not_layOf6  : tapeOf (copySpan6 的落点) ≠ layOf6 w d e L R
```

**读法**：`cfgSym f6 c` 的带子上每个符号都是 `f6` 的像 ⇒ **一个锚都没有**；
`layOf6` 的布局式 `… mkA :: T ++ mkA :: R ++ mkB :: L ++ [mkB]` 里锚是语法成分。
所以**任何**「`cfgSym f6` 起步、并且 `run` 引理只在 `cfgSym f6` 上成立」的段机，
**落点永远不可能是布局**。`copySpan6`（= `mapTM emb5 dec65 (copySpan5 d)`）正是这一类，
`copySpan6_run` 的落点逐字是 `cfgSym f6 …`，于是推论成立。

**这不是「还差一台引擎」**（L53 §3 的判断要**修正**）：引擎已经有了（§1），
但引擎的 `run` 引理同样只在 `cfgSym f6` 上成立（`deltaEngine6_run` 的 `pre post : List (Option Bool)`），
**它连「带子右边有 `mkA`」的场合都进不去**。`copySpan6` 更糟：它连起点都要求整条带子无锚。

### §2.2 为什么 `shiftTM6` 反而没这个问题（对照，说明修法）

`shiftTM6 := mapTM emb5 dec65 shiftTM5`，但它的**基底字母表是 `Sym4`**，
`Sym4` 里的 `mk4` 是**基底符号**，`emb5 mk4 = mkA`——所以 `emb5` 的像**包含 `mkA`**，
`shiftLeft6_gen` 的起点/落点里 `mk4`（→ `mkA`）可以出现，能焊进布局。

**结论（修法）**：要焊进布局，段机的基底字母表必须**自带锚**——
即基底 ≥ 5 个符号（3 个被模拟符号 + `mkA` + `mkB`），或者段机**直接在 `Sym6` 上定义**（不经 `mapTM`）。
`deltaEngineTM` 用的是 3 符号基底 `Option Bool`，所以现在的 `deltaEngine6` 只能用在「无锚区段」上
（例如：入口被搬进一段纯空白区之后）。**需要加转换/隔离段**：把目标表项搬到一个右侧全是空白的
隔离区里跑引擎，或者把引擎按 5/6 符号基底重写一遍（重写要重证 894 行里的列表算术，代价最大）。

### §2.3 剩下的清单（诚实）

1. **重基引擎**（5 符号基底 `Option Bool + mkA + mkB`，或直接 `Sym6` 定义）——`deltaEngine6` 的 `run` 现成可仿。
2. **重基搬运段**（`copySpan` 的基底要含锚；现在是 `Emb` 自 `Option Bool`）——`copySpan6_run` 的证明结构可照抄。
3. ~~导航段~~ ✅ **已建**：`navTM n`（`Fin (n+1)` 状态，`O(d)`），`navTM_run` 给出**闭合式**：
   走 `k` 步后带子**一格不动**，只是拉链切开点右移 `k` 格（左带 `(带首 k 格)^rev ++ l`、头 = 第 `k+1` 格）。
   它可以**直接焊**进布局（它不经过 `mapTM`，δ 对 6 个符号都有定义）——这是 §2 结论的一个正面印证。
4. **改写段 `rewriteT` / 移位段 `shiftR6`/`shiftL6`**：`shiftLeft6_gen` 落点尾部**写死 `sym0`**，
   而 `dir=right` 要往 `L` 新首格写的是 `δ.sym`——需要**带参数符号**的移位机（状态乘 6，或先把 `δ.sym` 摆到头下再移）。
5. **收尾段**：`tapeOf = layStep6` 是**逐字相等**，头位置被钉死（`tapeOf` 在头处切开），
   所以机器最后必须把头摆回布局约定的位置（`layOf6` 从 0 号格起算）——需要回绕/重发一段。

## §3 装配侧接口（本段已交付，供上面的清单直接用）

`decLay6` 只认锚。把 L53 的三条合并成一条**装配接口**：

```
decLay6_shape (k w d) (pre T R L) (hpre : pre 无 mkA) (hT : T 无 mkA) (hR : R 无 mkB) (hL : L 无 mkB) :
  decLay6 k w d (pre ++ mkA :: (T ++ mkA :: (R ++ mkB :: (L ++ [mkB]))))
    = match readEntW w (deOption6 T) with … （= (T 段表项, R 段, L 段) 的独立函数）
```

外加 `decLay6_shape_pre`（前缀无关）与 `layOf6_eq_shape`（布局 = 这种骨架，前缀 = `ent6b ++ 间隙`）。

**这条接口的意义**：`step6TM_run` 的目标**不必**是 `tapeOf = layOf6 …` 的逐字相等，
只需要机器落成**带锚骨架 + 无 `mkA` 前缀**；前缀可以随搬运/导航搞花（`decLay6_append_prefix` 买来的）。
§2.3 里第 5 条（摆头）因此可以放宽：只要骨架对、`T` 段前 3w 位对，解码就成立。

## §4 状态/空间账

- `K6b k w d := (3d+5) + (d+1) + 8 + (3k + 2w+8)`（**导航项是真值 `d+1`**，不是 L53 的占位 `2`），
  `K6b_le_K6 : K6b ≤ K6 + (d+1)`，`K6b_le (hk : k ≤ d) (hw : w ≤ d) : K6b ≤ 11d + 23` ⇒ `O(d)`。
- `deltaEngine6` **零新增状态**（`mapTM` 不动状态集）：引擎项仍是 `3k + (2w+8)`。
- 空间：引擎只在前 `3w` 格改写（`deltaEngine6_space`），布局锚 4 格常数，段长随被模拟带子 `≤ w`
  ⇒ 同阶 `O(w·S + d)`（与 L49/L51/L53 一致，未变）。

## §5 时间账 / 下一步建议（给主线）

- 本段花在：读 L53 NOTES + `deltaEngine_run` 逐字结论 + `decLay6_parts`/`step6_decode_of_tape` + `mapTM`/`TM` 基础（≈ 700 行定点读），
  然后**先写了「按原样焊」的版本**，被 `mapTM` 的 `Retract`/`cfgSym` 类型系统挡下（两条 `mapTM` 同名、`tapeOf`/`cfgSym` 同名歧义），
  顺着类型错误**发现了 §2 的互斥**，于是把它做成定理而不是绕过。
- 导航段只花了 ~5 轮编译（`Nat` 减法与 `rw` 的坑：`drop` 长度用 `Nat.sub_eq_zero_iff_le`、`headD` 版专门开引理）。
- **建议**：下一步不要重写 894 行的引擎证明。走「隔离区」路线最省：
  `copySpan`（重基，含锚）把目标表项搬到一段右侧纯空白的隔离区 → 用现成 `deltaEngine6` 跑 →
  再搬回 `mkA` 后的槽位 → 移位段（`δ.sym` 参数化）→ 回绕摆头。
  每一段的 `run` 引理都是**列表等式**，与 `decLay6_shape` 对接即可，不需要碰 `decLay6` 的定义。

## §6 判据

- 零 sorry / 零 admit / 零新 axiom。`#print axioms` 实测：
  `deltaEngine6_run` / `deltaEngine6_tape` / `deltaEngine6_space` / `navTM_run` / `navTM_step'` /
  `no_cfgSym_f6_eq_layOf6` / `copySpan6_not_layOf6` ⊆ `{propext, Classical.choice, Quot.sound}`；
  `decLay6_shape` / `K6b_le` / `K6b_le_K6` ⊆ `{propext, Quot.sound}`。
- 不改任何已存在 `.lean`；仅新增 `PvsNP/UniversalStep6.lean` + 本 NOTES。
