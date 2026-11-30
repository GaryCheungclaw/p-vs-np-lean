# L230 · `HornerFrontFamily` 的两个翻译器：接口钉死 + 复合归约

文件：`PvsNP/MvFrontTranslators.lean`（**新增，不改任何已存在 `.lean`**）
gate：`lake env lean PvsNP/MvFrontTranslators.lean` → `EXIT=0`；四定理公理 ⊆
`{propext, Classical.choice, Quot.sound}`；零 sorry / 零 admit。

> ⚠️ 首次 gate 报「缺 olean」：`SliceFamilyMvWiring.olean` 不存在。按铁律用
> `lake env lean -o .lake/build/lib/lean/PvsNP/SliceFamilyMvWiring.olean -i …/…ilean PvsNP/SliceFamilyMvWiring.lean`
> 编出来（2.5s，EXIT=0），再 gate 本文件。没有绕。

## 1. 交付（按任务顺序）

| # | 定理 | 内容 | 公理 |
|---|---|---|---|
| 1 | **`eq_C_mul_X_of_coeffsOf`** | `coeffsOf q = [0,c1] → q = C c1 * X`（纯系数，`ext` 逐系数；`natDegree=1` 从长度 2 推） | propext, choice, Quot.sound |
| 2 | **`station_comp_translators`** | 单 `cs`：`((Enc.cs ▸ mid ▸ Dec)).Station`，步数 `eS n + 1 + pM n + 1 + dS n`（两次 `Station.comp`） | propext, Quot.sound |
| 3 | **`station_mid_of_closed`** | 中间族**由 L227 `mulVarStation_closed` 兑现**：`∃ In Out p, Station (midTM b (c::cs')) In Out p` | propext, choice, Quot.sound |
| 4 | **`hornerFrontFamily_of_translators`** | 两个翻译器族（接口逐字：`Enc: oneEntry→InM`、`Dec: OutM→oneEntry∘polyEval`）⇒ **`HornerFrontFamily`** | propext, Quot.sound |

辅助：`midTM b : List ℕ → TM Q0 (Option Bool)`（`Q0 := BState HSt ΓH ⊕ BState ℕ ΓH`），
`cs = c::cs'` 走 L224 终机 `mulPolyPolyEraseFin c cs' b`，`[]` 走占位（`∀cs≠[]` 用不到）。

## 2. 🔴 关键发现：`MvToBoolFront` 的状态类型**无法承接复合**

L227 把残差写成 `MvToBoolFront b`，它把 `Hof` 的状态类型**钉死**：
`TM (BState HSt ΓH ⊕ BState ℕ ΓH) (Option Bool)`。

但 `TM.seq` 的输出状态类型是 **`Q₁ ⊕ Q₂`**：

```
(Enc ▸ mid) ▸ Dec  :  TM (((Q0 ⊕ Q0) ⊕ Q0)) (Option Bool)      -- Q0 = BState HSt ΓH ⊕ BState ℕ ΓH
```

`(Q0 ⊕ Q0) ⊕ Q0 ≠ Q0`（不是定义相等，也不是同构自动降回）。所以
**两次复合的机器类型进不了 `MvToBoolFront` 的 `Hof` 槽**——这不是证明懒，
是 `MvToBoolFront` 的口径本身太窄。

`HornerFrontFamily` 是 `∃ (QH) (_ : DecidableEq QH), ∃ Hof …, ∀cs≠[], Station (Hof cs) …`，
`QH` **自由**，所以复合的自然落点就是它。⇒ 本卡**直接收口到 `HornerFrontFamily`**，
不经 `MvToBoolFront`。这是对 L227 §3 口径的一个修正（L227 的「残差」应表述在
`HornerFrontFamily` 层面，而不是钉死状态类型的 `MvToBoolFront` 层面）。

> 注：`station_comp_translators` 里 `midTM b (c::cs')` 与 `mulPolyPolyEraseFin c cs' b`
> 需要 `simpa only [midTM]` 显式展开（`def` 的 match 不是 `exact` 能直接吃下的 defeq），
> 已处理。

## 3. 还差的（诚实口径：**翻译器本体没做**）

`hornerFrontFamily_of_translators` 把整件事**机检地**归约到两个翻译器族，接口由定理逐字钉死。
剩下要造的是两台**真机**（都活在 `Q0` 状态空间，或先造好再 sum-注入）：

### 3.1 编码器 `Enc cs : TM Q0 (Option Bool)`，`Station (Enc cs) oneEntry (InM cs) (eS cs)`

`InM cs` = L224 终机的入口带 = `tap (bz (hornerPolyTM …) encBlk (padCfg … (cInF c cs' b an L n) P P))`。

- **必须 `an n = n`**：结果 `polyEval cs n` 要随 `n` 变，而 `n` 只通过 `an n` 进带子；
  `an` 取常数则结果与 `n` 无关。可再配 `L n = []`（左带空，最省）。
- 实做 = 「Bool 一元 `1^n` → 4-格块编码的 ΓH 格局」：展开每格成 `Blk4`、后接
  `hx hw^b hz` 段、按 `P` 补白、把状态设成 `HSt.running … mulEntry`。
  最接近的现成件是 `TranscodeU.encU`（`ho^k ↦ hw^k`，`2k+1` 步，`encU_runL` 支持左带任意 `L`），
  **但它只做「一元重标号」**，不做 4-格块展开、不写 `hx hw^b hz`、不补白。
  所以编码器 = `encU` 的骨架 + 三段写块/补白，规模不小（估计与 `SliceFamilyCT` 量级相当）。

### 3.2 解码器 `Dec cs : TM Q0 (Option Bool)`，`Station (Dec cs) (OutM cs) (oneEntry∘polyEval cs) (dS cs)`

`OutM cs` = `mvEraseFin` 出口的 ΓH 块编码带（内含答案 `polyEval cs n` 的一元块）。
实做 = 把答案那一元块从块编码里取出、还原成 Bool 的 `1^{polyEval}`，归位到 `oneEntry` 形状。
`TranscodeU.decU`（`hw^k ↦ ho^k`）是它的「纯重标号」子段；定位/去块编码仍要另写。

### 3.3 只在补上 3.1 + 3.2 之后

`hornerFrontFamily_of_translators` 立即给出 `HornerFrontFamily`；再经 L227 的
`accepts_iff_fullQ` 得到**全 `q` 语言半**。但**锁 2/锁 3 仍在**（L227 §1、§3）：
全量 `q` 还需逐 `q` 的 `D`（`selWD`）+ 去掉三门数值槽的 `coeffsOf` 守卫。
所以「`HornerFrontFamily` 落地」≠「`hNP` 直接收到全量 `q`」。

## 4. 判据

- `#print axioms`：`eq_C_mul_X_of_coeffsOf` ⊆ {propext,choice,Quot.sound}；
  `station_comp_translators` / `hornerFrontFamily_of_translators` ⊆ {propext,Quot.sound}
  （**无 Classical.choice**）；`station_mid_of_closed` ⊆ {propext,choice,Quot.sound}。
- 零 `sorry` / 零 `admit`；未改任何已存在 `.lean`（只 `git add` 本文件 + 本 NOTES +
  新编出的 `SliceFamilyMvWiring.olean/.ilean`）。
- 时间预算 45 min：翻译器**本体**（3.1/3.2 的 TM 构造）没做完——如实交归约 + 接口 + 便宜引理。

## 5. 下一步（若要继续 L231）

优先 3.1 编码器：以 `encU` 为骨架，先证「`ho^k`（含左带任意 `L`）→ `hw^k` 块展开 + `hx hw^b hz`」的
`run` 等式（`an n = n`、`L n = []`），再包 `bz`/`padCfg` 得到 `InM` 形状。解码器 3.2 同理以 `decU` 为骨架。
两台都先给 `run` + `PaddedTape`，最后才补 `Station.safe`（沿用 `blockSimFin_station_pad` 的模式）。
