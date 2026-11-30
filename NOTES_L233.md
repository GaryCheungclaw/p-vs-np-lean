# L233 · 编码器 `encU`：布局规格 + 一元核心 + 接口族

文件：`PvsNP/MvFrontEnc.lean`（**新增，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/MvFrontEnc.lean` → `EXIT=0`；四定理公理 ⊆
`{propext, Quot.sound}`（**无 Classical.choice**）；零 sorry / 零 admit。

> 首次 gate 报 MvFrontTranslators.olean 缺失 → 按铁律
> `lake env lean -o …/MvFrontTranslators.olean -i …ilean PvsNP/MvFrontTranslators.lean`（EXIT=0）后再 gate。没有绕。

## 1. 交付

| # | 定理 | 内容 | 公理 |
|---|---|---|---|
| 1 | **`encList4_length`** / `encLeft4_length` | 块编码把长度乘 4（`4·len`） | propext, Quot.sound |
| 2 | **`encBlk_inj`** | 块编码单射（解码器可回读符号） | propext, Quot.sound |
| 3 | **`encU_unary_run`** | 一元核心真 `run` 等式：`encU` 把 `ho^k ↦ hw^k`（左带任意 `L`，`2k+1` 步）——复用 `TranscodeU.encU_runL` | propext, Quot.sound |
| 4 | `encU_unary_cost` / `encU_unary_poly` | 步数 `2k+1`；界 `≤ 3·(n+1)^1` | rfl / propext |
| 5 | **`encIn`** + `encIn_head/left/right` | 编码器出口三元组的**精确**闭式（`bz∘padCfg∘cInF` 展开） | rfl |
| 6 | **`encIn_right_length`** | `an = id` 时出口右带格数 `= 3 + 4·(n+b+1+P n)`（`n` 显式进带 ⇒ §3.1「`an n = n`」必要性方向） | propext, Quot.sound |
| 7 | **`EncFamily`** | 接口族：入口 `oneEntry`、出口**钉死**成 `encIn`、步数多项式界 | — |
| 8 | **`station_comp_enc`** | `EncFamily` + 中间 `Station` + 解码器 ⇒ 单 `cs=c::cs'` 三段复合 `Station`（步数 `eS+1+pM+1+dS`），即喂 L230 `station_comp_translators` | propext, Quot.sound |

## 2. 诚实口径：**写带机本体仍未做**

L230 §3.1 的编码器 =「`Bool` 一元 `1^n` → 4-格块编码的 `ΓH` 格局」。本卡把它的**目标带钉死**
（`encIn`，8 条 rfl 级闭式）并给出**非平凡接口**（`EncFamily`，出口不是自由 `Triple` 而是 §3 的精确布局），
但**真正的写带机（展开每格成 `Blk4`、写 `hx hw^b hz`、按 `P` 补白、状态设成 `HSt.running … mulEntry`）没做**。
原因（如实）：`Option Bool` 带上的原位 4 格展开需要「读一格写四格」的**移位**，TM 无插入原语，
只能靠「右端起、左带当栈、再反向搬回」三段嵌套循环，量级与 `SliceFamilyCT` 相当。
本卡已把第一段（一元 `ho^k ↦ hw^k`，`2k+1` 步）用现成的 `TranscodeU.encU` **机检接上**，并把
「它如何喂 `hornerFrontFamily_of_translators`」写成 `station_comp_enc`（逐 `cs` 构件）。

## 3. 下一步（若要续）

1. 造 4 格块展开机 `expandTM : TM Q0 (Option Bool)`：以「左带当栈 + 反向搬回」三段式；
   先证单段 `run`，再 `run_add` 拼三段，最后 `PaddedTape`。
2. 接 `encIn`：证 `expandTM` 落点 = `encIn … n`（用本卡 §1.5 的闭式直接对齐）。
3. 补 `Station.safe`（沿用 `blockSimFin_station_pad` 模式）→ 得 `EncFamily` 的 `station` 字段。
4. 之后 L230 `hornerFrontFamily_of_translators` 直接兑现 `HornerFrontFamily`；锁 2/锁 3 仍在（L227 §1、§3）。

## 4. 判据

- `#print axioms`：全部 ⊆ `{propext, Quot.sound}`（无 `Classical.choice`）。
- 零 `sorry` / 零 `admit`；未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES）。
- 时间预算 45 min：写带机本体未做——如实交布局规格 + 一元核心 + 接口 + 复合构件。
