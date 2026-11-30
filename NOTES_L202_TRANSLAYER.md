# NOTES · L202 — 转写相机（`transcribeTM`）：同机加「扫描 → 回扫 → 展开 → 收尾」

**基线**：L200（`2e99aea`，`InterpBTranscribe.lean`）把 `TranscribeSpec` 的**带内容数学**全证完，
只剩 `TranscribeObligation`（一台 4′ 字母表上的机把 `transcribeTape` 的时序走出来，全程不停机）。
本卡（新文件 `PvsNP/InterpBTranscribeRun.lean`，未改任何已存在 `.lean`）给出这台机，并证掉前两段。

---

## 1. 交付清单（全部真证）

| 名字 | 内容 |
|---|---|
| `transcribeTM p M sep cnt qrw0 qrw qex qacc qrej` | **转写相机**：`start = scanState p M`，同一状态空间 `Q k P ki ctrl` + 同一字母表 `G m B`。δ 四段：扫描 / 回扫 / 展开（占位）/ 收尾（占位） |
| `tr_init_cons` | `init (b::bs)` 逐字展开（与 L192 同款） |
| `tr_step_scan_cons` / `_nil` / `tr_step_scan_blank` | 扫描相三个单步（右移 / 右移落空白 / 空白上转 `qrw0`） |
| `tr_scan_run` | 扫描相 `run` 闭式：`\|R\|+1` 步把右带整段扛到左栈，头落空白 |
| `tr_step_rw0_nil` / `_cons` | 回扫起点单步（无条件左移） |
| `tr_step_rw_nil` / `_cons` | 回扫相单步（符号格左移） |
| `tr_step_rw_stop` | 回扫相停在空白格（转 `qex`、原地） |
| `tr_rewind_run` | 回扫相 `run` 闭式：`\|L\|+2` 步 `⟨qrw, L, a, r⟩ → ⟨qex, [], blank, L.reverse ++ a :: r⟩` |
| `tr_rewind_run₀` | 回扫起点 `run` 闭式：`\|R\|+2` 步 `⟨qrw0, R, blank, []⟩ → ⟨qex, [], blank, R.reverse ++ [blank]⟩` |
| `tr_encCells_ne_blank` | 输入编码里没有空白格（`hinp` 的推论） |
| **`tr_phase1_cons`** | **主等式（非空输入）**：`2\|x\|+3` 步后 = `⟨qex, [], blank, encCells (x.map inp) ++ [blank]⟩` |
| **`tr_phase1_nil`** | 空输入同款（3 步，右带 `[blank]`） |
| `tr_scan_state_inv` | 扫描段状态不变（`t ≤ \|R\|+1` 内恒 `scanState p M`） |

判据：零 `sorry` / 零 `admit`；`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`。
`GATE`：`lake env lean PvsNP/InterpBTranscribeRun.lean`，EXIT=0。依赖 olean
`InterpBTranscribe.olean` 原缺，已用 `lean -o` 先编（EXIT=0，公理同 L200）。

## 2. 机器设计（δ 四段）

```
q = scanState p M :  g ≠ blank → (scan, g, right)      -- 右移扛输入
                     g = blank → (qrw0, g, stay)       -- 到带尾，转回扫起点
q = qrw0          :  (qrw, g, left)                     -- 无条件左移一格（离开带尾空白）
q = qrw           :  g = blank → (qex, g, stay)         -- 位置 0 的空白 ⇒ 回扫完成
                     g ≠ blank → (qrw, g, left)         -- 符号格继续左移
q = qex           :  (qex, g, right)                    -- ★ 展开相占位（未证）
q = 其他          :  (q, g, stay)                        -- ★ 收尾相占位（未证）
```

要点：
- **计数器 `N` 不进带**。L192 的 `entryTape` 带 `N` 个计数标记（那是 init 相的预算落带），
  但 `transcribeTape` 的落点**没有**计数区、空间 `4|x|`。所以转写相机走「扫描 → 回扫」时
  **不写 sep/计数**：`∃ bd` 里的 `bd` 只依赖 `|x|`，与义务里量化的 `N` 无关（`∀N ∃bd` 允许）。
- **回扫相的关键**：`qrw0` 一次无条件左移离开带尾空白，之后 `qrw` 在符号格上左移、在
  空白格上停 —— 这是「左栈空 + 头在位置 0 空白」的局部判别（`g = blank` ⇔ 位置 0），
  `hinp` 保证符号格绝不等空白，所以判别可靠。

## 3. 剩下什么（展开相 + 收尾相 + 不停机）

### 3.1 展开相（`qex`）
从头 `⟨qex, [], blank, encCells s ++ [blank]⟩`（`s = x.map inp`）到目标
`⟨ctrlState qc, [], ι ((e h).c0), [ι c1, ι c2, ι c3] ++ (encList4 e t).map ι⟩`
（`h :: t = s`；空输入取 `h = blank`）。必须**逐符号 1→4 展开 + 就地右移 3 格**：
- 目标左栈恒空、头在最左格 ⇒ 展开必须**从左往右**写，每个符号把其右的未读区右移 3 格；
- 单符号右移成本 `O(带长)`，共 `L` 个符号 ⇒ `O(L²)`，与 `transcribeCost L = 4L(4L+4)` 同阶
  （`transcribe_cost_poly`/`transcribe_cost_absorbed` 已备好吸收接口）。
- 需要的额外 δ 状态：右移 3 格的进位（3 个「携带」状态即可），以及块内 4 格的两两交换。
- ⚠️ 用 `blkOfCell` 区分「原生格 vs 位 vs 标记」已由 `cellDecode` 提供（L200 §1），
  **不需要** `hinp`（`hinp` 只在前两段用来判空白）。
- 缺口：右移 3 格要求「知道未读区边界」。建议用 L192 的 `markEmbed sep`/`markEmbed cnt`
  作右端哨兵（占位实现里 `qex ⇒ right` 会一直右移；正式实现须先找右端哨兵再回填）。

### 3.2 收尾相（`qfin`）
头停在最左格后状态置 `ctrlState qc`（`ctrlState_injective` 保证可逆），0–1 步。

### 3.3 不停机
- 扫描段：`tr_scan_state_inv` 已给（状态恒 `scanState`，需 `scanState ≠ qacc/qrej`）。
- 回扫段：`qrw0`/`qrw`/`qex` 三个相的运行等式都已闭式，可仿 `tr_scan_state_inv` 再证一条
  「`t` 落在哪段 ⇒ 状态是哪个相」（直接由 `tr_rewind_run` 的中间配置读出）；
- 只需前提：`scanState, qrw0, qrw, qex ∉ {qacc, qrej}` —— **比 L192 的 `hinp` 弱**，且
  `qacc/qrej` 在 `TranscribeObligation` 里是**自由的**（义务不约束 `tr.accept/reject`），
  可在实例化时取 `ctrlState ⟨0,·⟩ / ⟨1,·⟩` 之外的值避开全部相态。

### 3.4 接线到 `TranscribeObligation`
`TranscribeObligation` 要求 `∃ ι 单射 ∧ tr.start = scanState ∧ ∀x N ∃bd (不停机 ∧ run bd = transcribeTape)`。
L200 `exists_injective_iota` 给 `ι`（无条件）；`tr := transcribeTM`；`bd := 2|x|+3`（非空）/`3`（空）。
把 §3.1 的展开相运行等式接上后（目标配置 = `transcribeTape ι e qc (x.map inp)`，由
`transcribeTape_allCells_*`/`transcribeTape_space_*` 对齐整带/空间），即可直接交 `TranscribeObligation`，
再经 `transcribeSpec_iff_obligation` 反推 `TranscribeSpec`。

## 4. 诚实边界

- 本文件的定理**只**覆盖扫描 + 回扫两段；展开 / 收尾两相的 δ **只定义、不声称**（无对应定理）。
- 没有把 `TranscribeObligation` 当定理用；它仍是 `def … : Prop`。
- 未跑 `lake build`；未改已存在 `.lean`；`git add` 只加本文件 + 本 NOTES。
