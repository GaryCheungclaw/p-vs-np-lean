# L218 · 换掉 `iota`：`ιlive` 单射 + 「三符号结构上不够」的硬下界

- 新文件 `PvsNP/InterpBRouteFinal.lean`（**不改任何已存在 `.lean`**）
- 依赖：`PvsNP.InterpBEncInvariant`（L213）
- gate：`lake env lean PvsNP/InterpBRouteFinal.lean` → **EXIT=0**，零错零警
- 公理：全部 ⊆ `[propext, Classical.choice, Quot.sound]`（`#print axioms` 在文件尾）

## 0. 一句话结论

`ιlive`（`none ↦ wmL`、`some false ↦ wmR`、`some true ↦ bitEmbed false`）对**任意 `m, B ≥ 2`**
是单射且像含两标记，空内层区（`t = []`）的 5′→6′ 路由**真闭合**；
但**内层区非空时它对任何 `ι` 都成立不了**——不是证明缺，是**字母表基数不够**：
`pack t` 里同时出现两个位格，加上 `wmL`/`wmR` 一共 **4 个互异格值**，而 `Option Bool` 只有 3 个元素。

⇒ 对 `TranscribeSpec` 的硬结论：**源字母表必须 ≥ 4 个符号**（换嵌入不够，得扩字母表）。

## 1. `ιlive`：三符号嵌入（一般 `m, B`）

`def ιlive (B2 : 2 ≤ B) : Option Bool → Fin (altCount m B)`：
`none ↦ wmL`（`val = m+2`）、`some false ↦ wmR`（`val = m+3`）、`some true ↦ bitEmbed false`（`val = m`）。

真证：
- `ιlive_injective`：三点值 `m / m+2 / m+3` 两两不等（`congrArg Fin.val` + `omega`）。
- `wmL_mem_range_live` / `wmR_mem_range_live`：像含两标记（`⟨none, rfl⟩` / `⟨some false, rfl⟩`）。
- 辅助：`ιlive_none_val` / `ιlive_some_false_val` / `ιlive_some_true_val`、三条 pairwise 不等。

## 2. 空内层区：带形与路由**真成立**（无带形假设）

- `band_holds_live_empty`：`[none, some false].map ιlive = wmL :: pack [] ++ wmR :: []`（`simp [pack]`）。
- `routeStepWrite_live_empty`：若 `γ.right = [none, some false]`，则
  `∃ qc t L₀ a tl, lift5 ιlive qc γ = writePhaseIn … t L₀ a tl`，
  **`qc = ⟨3,·⟩`、`t = []`，没有任何 `hq3`/`hband` 前提**（经 L213 `landing_of_right_eq`）。

## 3. 关键证否：4 个互异格值 vs 3 个源符号

四值互异（全部真证，`congrArg Fin.val` + `omega`，下标分别是 `m+2 / m+3 / m / m+1`）：
`wmL ≠ wmR ≠ bitEmbed false ≠ bitEmbed true` 两两不等。

- `no_four_preimages`：对任意 `ι : Option Bool → Fin (altCount m B)`，**若四个值都在像里则矛盾**
  （构造 `Fin 4 ↪ Option Bool`，用 `Fintype.card_le_of_injective`，`card = 4 > 3`）。
- `no_band_with_content`（最强形）：若 `bitEmbed false ∈ pack t` 且 `bitEmbed true ∈ pack t`，则
  **不存在**源带 `l : List (Option Bool)` 使 `l.map ι = wmL :: pack t ++ wmR :: tl`——
  对**任意** `ι`、任意 `tl`。
- `band_fails_with_both_bits`：配置版（任意 `γ` 的右带）；`band_needs_four_symbols`：带形 ⇒ `4 ≤ |Option Bool|`。

## 4. 交付清单

| 名字 | 状态 |
|---|---|
| `ιlive` / `ιlive_injective` | 真证（一般 `m,B`，`B ≥ 2`） |
| `wmL_mem_range_live` / `wmR_mem_range_live` | 真证 |
| `band_holds_live_empty` | 真证（`t = []`，`rfl` 级） |
| `routeStepWrite_live_empty` | 真证：空内层区 5′→6′ 路由**无假设闭合** |
| `wmL_ne_*` / `wmR_ne_*` / `bitEmbed_false_ne_true` | 真证：四值两两不等 |
| `no_four_preimages` | 真证：四值入像 ⇒ 矛盾（基数） |
| `no_band_with_content` | 真证：`pack t` 含两位格 ⇒ **任何**源带都拼不出带形 |
| `band_fails_with_both_bits` / `band_needs_four_symbols` | 真证（配置版 / 下界版） |
| `option_bool_card` | `|Option Bool| = 3` |

## 5. 给下一卡（L219）的输入

1. **不能只换嵌入**：`ι : Option Bool → Γ` 是 3 个符号，带形在 `pack t ≠ []` 时要 4 个格值。
   ⇒ `TranscribeSpec` 的**源字母表必须扩到 ≥ 4 符号**（如 `Option Bool ⊕ Bool`，或直接用
   `G4`/`Bool × Bool`），并在块边界上用 `encList4_append` / `encLeft4_append` 逐块对齐。
2. **空内层区是唯一已闭合的情形**（`routeStepWrite_live_empty`）；它可作为扩字母表后的回归基准。
3. 若后续把标记改到「块边界格」而非「位格」，则 `pack t` 不再要求两个位格同时在像里，
   4 值冲突消失——这是另一条可行设计路线（值得先算清楚块边界格的来源）。
