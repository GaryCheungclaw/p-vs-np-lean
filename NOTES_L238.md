# L238 · 解码器 `decU`：出口带 `→ oneEntry (valR n)` 的布局规格 + 一元核心 + 接口族

文件：`PvsNP/MvFrontDec.lean`（**新增，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/MvFrontDec.lean` → `EXIT=0`；六条 `#print axioms` 全部 ⊆
`{propext, Quot.sound}`（**无 Classical.choice**）；零 sorry / 零 admit。

> 首次 gate 报 `MvFrontEnc.olean` 缺失 → 按铁律
> `lake env lean -o .lake/build/lib/lean/PvsNP/MvFrontEnc.olean -i …/MvFrontEnc.ilean PvsNP/MvFrontEnc.lean`
> （EXIT=0，3s）后再 gate。没有绕。

## 1. 交付

| # | 定理 / 定义 | 内容 | 公理 |
|---|---|---|---|
| 1 | **`decBlk_readback`** / `decBlk_readback_hw` | `decBlk ∘ encBlk = id`：解码器能逐符号回读（答案一元块的 `hw` 读回仍是 `hw`） | propext |
| 2 | **`decIn`** + `decIn_left/head/right` | 出口钉死成 `oneEntry (valR n)`：左空、头 `some false`、右 `1^{valR n} ++ [none]` | rfl |
| 3 | **`decIn_right_length`** | 出口右带格数 `= valR n + 1` | propext |
| 4 | **`decIn_polyEval`** | `decIn (polyEval cs) = polyEntry cs`（与 L227 逐字同一三元组） | rfl |
| 5 | **`decU_run`** / **`decU_runL`** | 一元核心真 `run` 等式：`hw^k ↦ ho^k`（左带空 / 任意 `L`），`2k+1` 步 | — |
| 6 | **`decU_band_run`** | **定位 + 改写**：出口带 `hw^m ++ hz^{b+2}`（左带 `hz::P'`）在 `2m+1` 步变成 `ho^m ++ hz^{b+2}` | propext, Quot.sound |
| 7 | `decU_unary_cost` / **`decU_unary_poly`** | 步数 `2k+1`；界 `≤ 3·(k+1)^1` | rfl / propext, Quot.sound |
| 8 | **`DecFamily`** | 接口族：出口钉死 `decIn (polyEval cs)`、步数多项式界、真 `Station` | — |
| 9 | **`station_comp_dec`** | `EncFamily` + 中间 `Station` + `DecFamily` ⇒ 单 `cs` 三段复合 `Station`（步数 `eS+1+pM+1+dS`） | propext, Quot.sound |
| 10 | **`hornerFrontFamily_of_decFamilies`** | `EncFamily` 族 + 中间族 + `DecFamily` 族 ⇒ **`HornerFrontFamily`** | propext, Quot.sound |

## 2. 关键点

- **出口带形态对齐 `mvEraseFin_run`**：L224 出口是
  `cfH (4+b) (hz::P') (replicate m hw ++ replicate (b+2) hz)`——读头**正落在答案一元块 `hw^m` 的
  首格**，所以「定位」在真机层面不需要搜索，`decU_band_run` 直接用 `decU_runL` 把 `hw^m` 重标成
  `ho^m`（= `1^m` 的 ΓH 写法），左带 `hz::P'` 原样保留、尾部补白不动。
- **为什么不需要 `Classical.choice`**：`decU_band_run` 的 `replicate (b+2) = hz :: replicate (b+1)`
  拆分用 `List.replicate_succ`（构造性），不走 `simp`/`decide` 的经典路径。
- **`DecFamily` 直接咬 L230 的槽**：`station_comp_dec` 与 `station_comp_enc`（L233）对称，
  `hornerFrontFamily_of_decFamilies` 即 `hornerFrontFamily_of_translators` 的 `(Enc, Dec)` 双向喂料。

## 3. 🔴 诚实口径：**去块编码 / 缩压实体的写带机本体未做**

L230 §3.2 的解码器 =「把答案一元块从 **4-格块编码** 里取出、还原成 Bool 的 `1^{polyEval}`、
归位到 `oneEntry` 形状」。本卡把它的**目标带钉死**（`decIn`，4 条 rfl 级闭式）、
把**定位 + 重标号**子段机检接上（`decU_band_run`，复用 `TranscodeU.decU`），
但**真正的去块编码写带机没做**。原因（如实）：

- 出口 `Triple` 是 `Option Bool` 带，而 `mvEraseFin` 出口是 ΓH 带；两者之间要经 `bz` 的
  **4-格块编码**（`ΓH → Blk4`）。所以真机要做两件 `decU` 不做的事：
  1. **缩压**：4 格块 `encBlk hw` 缩回 1 格 `1`（TM 无删除原语 ⇒ 只能「右端起、左移压实、再反向」，
     量级与 `SliceFamilyCT` 相当）；
  2. **尾部裁剪 + 头标改写**：把 `hx` 头标与 `hz^{b+2}` 补白裁成 `[none]` 单格，
     并把读头挪到 `some false` 标记上（`oneEntry` 的头是标记不是块首）。
- 本卡的 `decIn_right_length` 已把出口格数钉成 `valR n + 1`，缩压的分母/分子都在带面上确定，
  下一步只需在同一带面逐段证 `run`。

## 4. 下一步（若要续，L239）

1. 造 `compactTM : TM Q0 (Option Bool)`：把 `(encBlk hw)^m`（4m 格 `Option Bool`）压成 `1^m`（m 格），
   三段式（右端定位 → 左移压实 → 复位）；先证单段 `run`，再 `run_add` 拼。
2. 用它接 `decIn`：证 `compactTM` 落点 `PaddedTape (decIn valR n)`（用 §1.3 的长度闭式对齐）。
3. 补 `Station.safe`（沿用 `blockSimFin_station_pad` 模式）→ 得 `DecFamily` 的 `station` 字段。
4. 之后 `hornerFrontFamily_of_decFamilies` 直接兑现 `HornerFrontFamily`；**锁 2/锁 3 仍在**
   （L227 §1、§3：全量 `q` 还需逐 `q` 的 `selWD` + 去三门数值槽的 `coeffsOf` 守卫）。

## 5. 判据

- `#print axioms`：六条全部 ⊆ `{propext, Quot.sound}`（无 `Classical.choice`）。
- 零 `sorry` / 零 `admit`；未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES + 新编出的
  `MvFrontEnc.olean/.ilean`）。
- 时间预算 45 min：写带机本体（去块编码 + 缩压）未做——如实交布局规格 + 一元核心
  （含出口带定位改写真 `run`）+ 接口 + 复合构件。
