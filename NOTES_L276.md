# L276 · 工单② `d = 0`：前段机已通，整机差「式精确步数」两件小事

**结论先说**：`d=0` 的**核心难点（空输入）已解决并入库**（`PvsNP/CollapseExactD0.lean`，gate EXIT=0，
零 sorry），`chain_gen` 对**任意非空白块**（含 `[]`）都给出「`unary|ys| ++ ys 的位`」闭式轨迹。
整机 `PrintsExactQueryAt` 还差两件小事（各 ≤ 30 行），本轮**没有**写假定理。

## 已交付（真定理，`PvsNP/CollapseExactD0.lean`）

| 名字 | 内容 |
|---|---|
| `D0Proof.bitsEmit_blank_run` | 空带上 `bitsEmit` 空转 3 步进询问态、一位不发（`ostep_stop ▸ ostep_begin ▸ ostep_scan_blank`） |
| `D0Proof.chain_gen_cons` | 非空块：直接套 `chain_emit_bits`，把 `replicate … ++ [false]` 归一成 `CodeBits.unary` |
| `D0Proof.chain_gen_nil` | **空块（新）**：`emit` 的 `ys=[]` 分支（`emit_run` 对 `[]` 也成立！）吐 `[false]`，位发射段空转 3 步，共 **8 = 3·0+8** 步 |
| `D0Proof.chain_gen` | **总汇**：`∀ ys, (∀ g∈ys, g≠0) → ∃K ≤ 3|ys|+8, front.orun K c₀ = embR(embR ⟨⟨3, ys.reverse++[0], 0, []⟩, pre ++ unary|ys| ++ ys.map bitOf⟩)` |
| `D0Proof.d0Tail / d0OTM` | `d0Tail s = unary 1 ++ codeTail s`；`d0OTM s = front.oseq (codeEmitOTM (d0Tail s))`，**`inp` 覆盖成 `1↦c1 / 0↦cX`**（照 `satTagOTM` 的做法；`emitOTM` 原 `inp` 不是这个，`blkOf` 的位块要求非空白） |
| `D0Proof.d0_ask_ne_accept / d0_ask_ne_reject` | `ask ≠ accept / reject`（`Sum.inr.inj` + `Fin.val` + `omega`） |
| `D0Proof.d0_start` | `(d0OTM s).oinit x = embL(embL(embL ⟨⟨0,[], (blkOf x).headD 0, (blkOf x).tail⟩, []⟩))`（`rfl`，两分支） |
| `D0Proof.d0Steps / d0Steps_poly` | `T n = 3n + (8 + (|d0Tail s|+1))`，`PolyBoundedSteps`（`C = 3+8+|tail|+1, D = 1`） |

## 整机闭式已在本轮草稿里跑通（唯一卡点：换记录更新结构的 `orun`）

草稿里 `hfinal : (d0OTM s).orun O (K0+1+|d0Tail s|) (oinit x) = ⟨⟨ask, (blkOf x).reverse++[0], 0, []⟩, codeQuery s x 1⟩`
的**内部四步全部证通**（`d0_start ▸ run_oseq(front,codeEmit) ▸ chain_gen ▸ codeEmit_run`，
缓冲 `[] ++ unary|x| ++ x ++ unary 1 ++ codeTail s = codeQuery s x 1` 逐字）。

最后一步 `exact h1` 失败：`(d0OTM s).orun ≠ (front.oseq …).orun` **不是定义相等**（`d0OTM` 是
`{… with inp := …}` 记录更新，`orun` 经过 `toTM` 投影后 Lean 不肯闭合成同一个项）。
**下一步（≤30 行）**：

```lean
theorem d0_orun (s) (O) : ∀ n c, (d0OTM s).orun O n c = (front.oseq (codeEmitOTM (d0Tail s))).orun O n c
  | 0, c => rfl
  | n+1, c => by rw [OTM.orun_succ, OTM.orun_succ, d0_orun s O n]; rfl   -- ostep 只看 δ/ask/yes/no/wr，不碰 inp
```
（若 `rfl` 不闭合，就 `simp only [OTM.ostep, OTM.plain, OTM.answer, TM.step, TM.halted]` 后 `rfl`。）

## 第二件小事：`PrintsExactQueryAt` 要**精确**步数（这轮才看清）

`PrintsExactQueryAt` 要求「**恰好** `T|x|` 步时停在 ask」。`chain_emit_bits` 只给 `∃K ≤ 3|ys|+8`
——**拿不到 K 的值**就不能定 `T`。但看它的证明，K 恰好是

```
((m+2)+1+1) + 1 + (((m-1+2)+1) + (m+1)) = 3m+8   （m = |ys|）
```

⇒ 需要一条 `chain_emit_bits_exact`（把 `Chain1.lean:173` 的 `∃K ≤ 3m+8` 改成**等号** `3*m+8`）。
**最省的做法**：不要复制 100 行证明——把 `Chain1.lean` 里那条定理的证明**末尾 refinee 换成
`((ys.length + 2) + 1 + 1) + 1 + (…)`，再用一条 `omega` 引理 `hE : 3*ys.length+8 = (那个表达式)`
`rw [hE]`**（注意：**不要**直接 `rw [show 3 = 1+2]`——RHS 终点状态里也有 `3`（`⟨3, by decide⟩`），
`rw` 会连它一起改写，报 "motive is not type correct"。用 `show` 把整个目标换成表达式形状，或在
`have` 里 `rw` 后再 `exact`）。

拿到 exact 版后：`chain_gen` 的 `K` 变成 `3|ys|+8`，整机 = `3n+8+1+|d0Tail s|` = `d0Steps s n`，
`d0_run` 就能直接交 `PrintsExactQueryAt s (fun _ => 1)`，再 `funext`（`s.d=0`）得
`PrintsExactQuery s`，`ExactGapSmallD` 的 `d=0` 半边闭合。

## 本轮踩的坑（补 L268 的四条）

5. **`chain_emit_bits` 的空块**：`hne : ys ≠ []` 只是行文方便，`emit_run`/`emit_good` 对 `ys=[]`
   **也成立**（`hnz` 空真）——空块真正的分叉在 `bitsEmit`（`g' = 0` 时走
   `ostep_stop ▸ ostep_begin [0] ▸ ostep_scan_blank`，不是 `scan_stop`）。
6. **`M.orun (4+1+3)` vs `M.orun 8`**：`rw` 要求语法一致 ⇒ 用 `have hh := h; simp only [hstep1, OSeq.embR] at hh`
   把终点 concretize，再 `exact`。
7. **`oseq` 继承第一块的 `inp`**：`blkOf` 的位块是非空白符号，必须像 `satTagOTM` 那样把
   `inp` 覆盖成 `1↦c1 / 0↦cX`，否则 `oinit` 写下来的块里有空白，前段机的 `hnz` 前提不成立。

判据：零 sorry / 零 admit；公理 ⊆ `{propext, Classical.choice, Quot.sound}`；未改任何既有 `.lean`。
