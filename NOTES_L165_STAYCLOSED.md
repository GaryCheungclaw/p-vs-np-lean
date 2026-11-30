# L165 · `stay` 支闭合（`hEngine` 用无条件帧引理填实）

**新文件**：`PvsNP/UniversalStayClosed.lean`（不改任何已存在 `.lean`）
**闸**：`nice -n 10 lake env lean PvsNP/UniversalStayClosed.lean` → **EXIT=0**
**公理**：三条 `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`（零 sorry / 零假定理）

## 链条（一条不留假设）

1. `PvsNP.UnivEngineGuards.engineFrameGenFits_proof`（L147，无条件）
   ：任意 `L : List Sym6`、任意右首格 `g`、任意右尾 `rest`
   ```
   (deltaEngine6 U w).run (7w+3)
     ⟨go1 0, L, f6(some true), (bitsList w ⟨q,a,d0⟩).tail.map f6 ++ g :: rest⟩
   = ⟨haltAccept, ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 (dec6 g), rest⟩
   ```
2. 取 `g = f6 none`：`dec6_f6 none : dec6 (f6 none) = none` ⇒ 头格变 `f6 none`
   （`ea6_run_restore` 要求的落点头格）。
   状态 `DSt.haltAccept ≡ (deltaEngine6 U w).accept` 是 `rfl`（`deltaEngine6` 是 `mapTM f6 dec6` 包装，
   `accept` 逐字继承；本文件用 `show … from rfl` 转，**不依赖 `UniversalStep6Assemble`**，该文件无 olean）。
   ⇒ 逐字得到 `UnivStep6Stay.stayEngineLanding w U c₀ (((bits e').map f6).reverse ++ L) rest`。
3. 喂 `UnivStep6Stay.stayBranch_wire`（吃 `hEngine`）⇒ 加切相 + 补锚 2 步 ⇒ `7w+3+2 = 7w+5`。

## 交付

| 名 | 内容 |
|---|---|
| `stay_landing_entry` | `hEngine` 的无条件值：引擎 `7w+3` 步落点（`f6 none` 尾形、左帧 `(bits e').map f6 \|>.reverse ++ L`） |
| **`stay_branch_closed`** | **★ 零引擎假设**：`(ea6 U w).run (7w+3+2) ⟨inl (go1 0), L, f6(some true), bits.tail.map f6 ++ f6 none :: rest⟩ = ⟨inr 1, (bits e').map f6 \|>.reverse ++ L, mkA, rest⟩` |
| `stay_branch_closed_tape` | 带子形：`(((bits e').map f6).reverse ++ L).reverse ++ mkA :: rest`（= `L.reverse ++ (bits e').map f6 ++ mkA :: rest`） |

前提只剩布局侧的 `EntFits w ⟨q,a,d0⟩`、`EntFits w (entryOf U q a)`、`(q:ℕ)+2 < w`、`(a:ℕ)+2 < w`。

## 坑（记一笔）

* `stayEngineLanding` 的第二参数 `L` 是**引擎落点的左帧**（= `(bits e').map f6).reverse ++ L₀`），
  不是入口左帧 `L₀`。第一次传错，`stayBranch_wire` 的 `hEngine` 类型对不上。
* 带子形别写成 `L.reverse ++ mkA :: rest`（那是 `L₀` 的），实际要带 `(bits e').map f6` 那块。
* `2+(7w+3)` vs `7w+3+2`：`stayBranch_wire` 内部已 `omega` 化，本文件只用 `7w+3+2`，无需再转。
* `UniversalEngineGuards.olean` 原本缺，先
  `nice -n 10 lake env lean -o .lake/build/lib/lean/PvsNP/UniversalEngineGuards.olean PvsNP/UniversalEngineGuards.lean`（EXIT=0）。
