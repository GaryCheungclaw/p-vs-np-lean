# NOTES · L204 — 展开相（`qex`）：入口右扫到右端哨兵 + 收尾契约（第一半）

**基线**：L202（`c48f258`，`InterpBTranscribeRun.lean`）交转写相机 `transcribeTM`，真证扫描 + 回扫两段，
展开相 `qex` 与收尾相**只定义、不证**（`qex ⇒ (qex,g,right)`、其余 `stay`）。
本卡（新文件 `PvsNP/InterpBTranscribeExpand.lean`，未改任何已存在 `.lean`）**实现展开相的真 δ**，
并证掉展开相的**第一半**（入口 + 右扫到右端哨兵）与收尾相的单步契约。

---

## 1. 交付清单（全部真证）

| 名字 | 内容 |
|---|---|
| `expandTM p M sep cnt qc qrw0 qrw qex qseek qback qfin qacc qrej` | 转写相机（L202 扩展）：前两段与 `transcribeTM` **逐字相同**；`qex ⇒ qseek`（右移进符号区）、`qseek` 右扫、遇空白 ⇒ `qback`；`qfin ⇒ ctrlState qc` |
| `exp_step_qex` | 展开入口单步 `⟨qex,[],blank,c::rest⟩ → ⟨qseek,[blank],c,rest⟩` |
| `exp_step_seek_cons` / `_nil` | `qseek` 右扫单步（右移、原样写回） |
| `exp_step_seek_end` | `qseek` 站右端空白 ⇒ `qback`、原地 |
| `exp_seek_run` | `qseek` 右扫闭式：`\|Raux\|+1` 步把非空白段扛到左栈、头落右端空白 |
| `exp_seek_state_inv` | 右扫段状态恒 `qseek`（`t ≤ \|Raux\|+1` 内） |
| **`tr_expand_seek`** | **展开相第一半主等式**：`\|hs\|+2` 步 `⟨qex,[],blank,hs++[blank]⟩ → ⟨qback, hs.reverse++[blank], blank, []⟩`（头到右端哨兵） |
| `tr_expand_seek_noHalt` | 右扫段不停机（`qseek ∉ {qacc,qrej}`） |
| **`tr_fin_step`** | **收尾相单步契约**：`⟨qfin,L,a,r⟩ → ⟨ctrlState qc, L, a, r⟩` |

判据：零 `sorry` / 零 `admit`；`#print axioms` 全部 ⊆ `{propext, Classical.choice, Quot.sound}`。
`GATE`：`lake env lean PvsNP/InterpBTranscribeExpand.lean`，EXIT=0。
依赖 olean `InterpBTranscribeRun.olean` 原缺，已 `lean -o` 先编（EXIT=0，公理同 L202）。

## 2. `expandTM` 的 δ（四段 + 扩展段）

```
q = scanState p M :  g ≠ blank → (scan, g, right)      -- 与 L202 同
                     g = blank → (qrw0, g, stay)
q = qrw0          :  (qrw, g, left)
q = qrw           :  g = blank → (qex, g, stay); 否则 (qrw, g, left)
q = qex           :  (qseek, g, right)                  -- ★ 离开位置 0 空白、进符号区
q = qseek         :  g = blank → (qback, g, stay)       -- ★ 找右端哨兵（非空白右移）
                     g ≠ blank → (qseek, g, right)
q = qfin          :  (ctrlState qc, g, stay)            -- ★ 收尾
q = 其他          :  (q, g, stay)                        -- qback 落入此（占位）
```

要点：`qseek` 段把「符号编码段」整段右扫到左栈、头停在右端空白——这正是 L202 NOTES §3.1
指出的**前置障碍**（「右移 3 格要求知道未读区边界」）：先要可靠地找到右端哨兵，才能回填。
本卡把这个「找边界」真证掉（`tr_expand_seek`），它是 `qback` 移位相能开工的前提。

## 3. 收尾相 `qfin` 的精确入口配置（供下一卡接）

下一卡应把展开彻底做完后落到：

```
⟨qfin, [], ι ((e h).c0), [ι (e h).c1, ι (e h).c2, ι (e h).c3] ++ (encList4 e t).map ι⟩
```

（`h :: t = x.map inp`；空输入取 `h = M.toTM.blank`，目标整带 = `(encList4 e [blank]).map ι`，
由 L200 `transcribeTape_allCells_*` 对齐。）此时 `tr_fin_step` 一步到位：

```
step ⟨qfin, L, a, r⟩ = ⟨ctrlState qc, L, a, r⟩   （qfin ∉ {scan,qrw0,qrw,qex,qseek} 且 ∉{qacc,qrej}）
```

再经 L200 `transcribeSpec_iff_obligation` 即交 `TranscribeObligation`（`ι` 用 `exists_injective_iota`）。

## 4. 诚实边界（卡点：`qback` 起的移位相）

- 本文件**只**证展开相第一半（`qex → qseek → qback` 右扫到右端）+ 收尾单步。
- **未做**：逐符号「就地右移 3 格」的完整 1→4 展开（`qback` 起）。`qback` 目前落入 `else ⇒ stay`，
  **不声称**其语义。原因：
  1. 目标左栈恒空、头在最左格 ⇒ 必须从左往右写；每个符号把其右未读区右移 3 格，单符号 `O(带长)`，
     共 `L` 符号 ⇒ `O(L²)`，需要「带携带的 3 个进位态」在移位时逐格搬运；
  2. 现成机器里「右移」既是「写进左栈」又是「推进头」，所以「1→4 展开」不能靠单纯 `move`（每次只进 1 格），
     必须「先右扫到右端哨兵（本卡已证）→ 回填时每符号 4 格 + 把剩余右段右推 3」的多态协调。
- 建议下一卡（L205）施工：
  * 定义 `qback` 及其后的移位态（≥3 个进位态：`qcar0/qcar1/qcar2`），δ 明确「读符号 → 写 4 格 → 右推 3」；
  * 证明的抓手用本卡的 `exp_seek_run`（右扫闭式）作「定位」子程序、`tr_rewind_run` 同款归纳作「回填」子程序；
  * 步数账：整相 `≤ transcribeCost L = 4L(4L+4)`（L200 §5），吸收接口 `transcribe_cost_absorbed` 已备。
- 未跑 `lake build`；未改已存在 `.lean`；`git add` 只加本文件 + 本 NOTES。
