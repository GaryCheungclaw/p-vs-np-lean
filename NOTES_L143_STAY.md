# L143 · `step6` 的 `dir = stay` 支总装骨架（`stayBranch_wire`）

日期：2026-11-30 · 交付：`PvsNP/UniversalStep6Stay.lean`（**新文件，不改任何已存在 `.lean`**）
`import PvsNP.UniversalAnchorWire`；零 sorry / 零假定理 / **不假设帧引理已证**。

gate：`export PATH="$HOME/.elan/bin:$PATH"; lake env lean PvsNP/UniversalStep6Stay.lean` → **EXIT=0**
（仅 mathlib 本地改动 warning，本仓他卡同款）
`#print axioms`：7 条主定理**只依赖 `[propext, Classical.choice, Quot.sound]`**。

---

## §0 判词

| 问题 | 答 |
|---|---|
| `stayBranch_wire` 成没成？ | ✅ **成了**（机检）。`hEngine ⇒ run (7w+3+2)` 落点 `⟨inr 1, L, mkA, rest⟩` |
| 步数？ | **`7w+3+2`** = 引擎 `7w+3` + 切相 `stay` 1 + 补锚 `stay` 1（= `7w+5`） |
| `hEngine` 精确形式？ | `stayEngineLanding w U c₀ L rest`（§3.1），入口钉死版 `stayEngineLandingEntry w U q a d0 L rest`（§3.2） |
| 无条件实例有没有？ | ✅ **有**：`stayBranch_image` / `_tape`（`f6` 像带，零假设，§4） |
| 需不需要移位/重编码段？ | **不需要**（stay 支 = `ea6` 一台机，一分钱不多） |

---

## §1 为什么 stay 支最短（不需要 S4/S5/S7）

L115 §3 的两条机检事实：

* `stepByEntry_stay_head`：`dir = stay` ⇒ `(stepByEntry).head.val = (entryOf).sym` —— 引擎末步
  `wr q a (3w)` 是 `stay` 且**写回读到的符号**，所以头格内容**恰好就是**目标块首格，**不用动**。
* `symIdx_f6_e3`：`symIdx (f6 (e3 s)) = s.val` —— 值那一半本来就对。

⇒ stay 支没有任何「移位 → 重编码」义务，只剩 **引擎相 + 补锚相**，即 L127 的 `ea6`
（状态 `DSt k ⊕ Fin 2`，引擎相 `Sum.inl` 逐字同步、`haltAccept` 上 `stay` 切相、`inr 0` 写 `mkA` 进 `inr 1` 接受）。
本文件只是把 `ea6_run_restore` 在 `n = 7w+3` 上**钉成 step6 的段形状**。

> 账：状态 `k+2`（只 +2），字母表不变 ⇒ `K6` 口径 +2（同 L127 §1）。

## §2 主定理（吃 `hEngine`）

```
stayBranch_wire (U) (c₀) (L rest) (hEngine) :
  (ea6 U w).run (7w+3+2) ⟨Sum.inl c₀.state, c₀.left, c₀.head, c₀.right⟩
    = ⟨Sum.inr 1, L, mkA, rest⟩
```

配套：`_tape`（`tapeOf = L.reverse ++ mkA :: rest`）、`_accept`（落点状态 = `ea6.accept`）、
`_halted`（落点已停机，可直接接 `TM.run_of_halted` 进下一入口段）、`stayBranch_steps`。

⚠️ **算术坑（留给下一棒）**：`2 + (7w+3)` 与 `7w+3+2` **不是** defeq（`Nat.add` 对第二个参数递归，
`7w+3` 不是构造子 ⇒ 卡住）。本文件的写法是先用
`rw [show 7w+3+2 = 2 + (7w+3) from by omega]` 桥一次，再 `exact ea6_*`。
照抄时别指望 `rfl`/`exact` 直接过。

## §3 `hEngine` 的精确形式（下一棒帧引理证完直接填）

### §3.1 抽象形（本文件用的）

```lean
def stayEngineLanding {k : ℕ} (w : ℕ) (U : TM (Fin k) (Fin 3))
    (c₀ : Cfg (DSt k) Sym6) (L rest : List Sym6) : Prop :=
  (deltaEngine6 U w).run (7 * w + 3) c₀
    = ⟨(deltaEngine6 U w).accept, L, f6 none, rest⟩
```

要点：**`L : List Sym6` 与 `rest : List Sym6` 是任意裸 `Sym6` 列表**（可含 `mkA`）；
落点头格必须是 `f6 none`（哨兵格 `stay` 写回）。

### §3.2 入口钉死形（布局直接喂的形状，`stayBranch_entry_wire` 已备好接口）

```lean
def stayEngineLandingEntry {k : ℕ} (w : ℕ) (U : TM (Fin k) (Fin 3)) (q : Fin k) (a : Fin 3)
    (d0 : ℕ) (L rest : List Sym6) : Prop :=
  (deltaEngine6 U w).run (7 * w + 3)
      ⟨DSt.go1 0, L, f6 (some true),
        ((bitsList w ⟨q, a, d0⟩).tail.map f6) ++ rest⟩
    = ⟨(deltaEngine6 U w).accept,
        ((bitsList w (entryOf U q a)).map f6).reverse ++ L, f6 none, rest⟩
```

证完这一条 ⇒ `stayBranch_entry_wire` 直接给出 stay 支的完整 run：

```
run (7w+3+2) ⟨inl (go1 0), L, f6 (some true), bits.tail.map f6 ++ rest⟩
  = ⟨inr 1, ((bitsList w (entryOf U q a)).map f6).reverse ++ L, mkA, rest⟩
```

### §3.3 诚实边界（为什么不自己证）

* `PvsNP/UniversalStep6Final.lean:263` 的 `EngineFrame` 是**旧目标形、已证假**，
  **别当 `hEngine` 用**（本文件没有引用它）。
* 投影层已经有一个**任意帧**的引擎主定理 `deltaEngine_run_any`（L124 §1，哨兵 `b` 也任意），
  但它是 `Option Bool` 帧；抬到 `Sym6` 要靠 `mapTM_run_frameS`（L124 §2，守卫版帧引理），
  而它的应用要「投影起点 = `L.map dec6` / `rest.map dec6`」+ 守卫（窗口边界上不朝外走）
  + 落点 `Y'.map f6 ++ Rp` 的**像前缀吸收**记账。这三件正是
  `PvsNP/UniversalEngineFrameFits.lean`（另一条线）在写的活 —— 本文件不碰、不声称。

## §4 不需要 `hEngine` 的实例（无条件）

`stayBranch_image` / `stayBranch_image_tape`：直接实例化 `ea6_image_restore`（L127 §4，已证）。
起点是 `f6` 像带（`pre.map f6` / `f6 (some true)` / `(bits.tail ++ none :: post).map f6`），
`7w+3+2` 步后落点 `⟨inr 1, ((bits e').reverse ++ pre).map f6, mkA, post.map f6⟩`，
带子 `= (((bits e').reverse ++ pre).map f6).reverse ++ mkA :: post.map f6`。
**零假设**（只有 `EntFits` / `hq` / `ha` 这类几何前提，与 `deltaEngineRun` 同款）。

⇒ stay 支的欠账**真的只剩 §3 那一条**。

## §5 step6 总装还差哪几段（全表，状态截至本卡）

| # | 段 | 状态 |
|---|---|---|
| 1 | **stay 支**（本卡） | ✅ 组装完成，只等帧引理填 `hEngine`（§3） |
| 2 | 右支（`dir = right`） | ✅ 移位+重编码+回锚接线成（L135 `rw6_run`）；❌ 缺**走位 + 内容重建**桥（`hrec` 起点形状显式接收） |
| 3 | 左支（`dir = left`） | ✅ 接线成（L142 `lw6_run`，`asymShift`）；❌ 只缺**内容重建**（位置天然对） |
| 4 | **帧引理**（`hEngine` 本体） | 🔄 `UniversalEngineFrameFits.lean` 在写；本卡不碰 |
| 5 | 交接段（落点 → 下一入口块） | ⏳ `ea6` 落点已在锚格/接受态/`left = L`，S3 入口形状；还差 `decLay6` 前缀吸收（L115 §4 G4） |
| 6 | 不早停 `hnh` 义务 | ⏳ 计数引理（非新数学），各段都要一条 |
| 7 | `K6` 步数/状态总装（`recast` 链） | ⏳ 等 1–3 全接上；状态账 stay 支 +2 |

一句话：**三段分支（stay/right/left）现在都各有「接线成 + 一条显式缺口」的骨架**，
缺口分别是：stay = 帧引理；right = 走位+重建；left = 重建。总装（第 5–7 项）等这三条填完。

## §6 交叉引用

* `PvsNP/UniversalAnchorWire.lean`（L127）：`ea6`、`ea6_run_restore`、`ea6_image_restore`。
* `PvsNP/UniversalStep6Final.lean`（L115）：`stepByEntry_stay_head`、`EngineFrame`（**已假，勿用**）。
* `PvsNP/UniversalStep6RightWire.lean`（L135）/ `UniversalStep6LeftWire.lean`（L142）。
* `PvsNP/UniversalEngineFrameGen.lean`（L124）：`deltaEngine_run_any`、`mapTM_run_frameS`。
* `NOTES_L127_ANCHORWIRE.md`、`NOTES_L135_RIGHTWIRE.md`、`NOTES_L142_LEFTWIRE.md`、`NOTES_L115_STEP6FINAL.md` §3/§4。
