# L223 · `Fin 4` 格类型上的转写机（扫描 / 回扫 / 搬运相）

**文件**：`PvsNP/InterpBTranscribeFin4.lean`（新文件，未改任何已存在 `.lean`）
**Gate**：`EXIT=0`，零 `sorry`/`admit`；`#print axioms` 全在 `{propext, Quot.sound}` 内。
**commit**：见 `git log --oneline -- PvsNP/InterpBTranscribeFin4.lean`（`feat(L223): …`）。

## 交了什么

### §1 `Fin 4` 上的宽状态转写机（实例化 L212）

* `abbrev F4 := Fin 4`，`abbrev f4TM base qacc qrej := wideTM base qacc qrej`（`Γ := F4`）。
  用 `abbrev`（不是 `def`）是必须的：`rw` 的模式匹配只在可归约透明度下才把 `f4TM` 看成 `wideTM`（`def` 会匹配失败）。
* `f4_scan_run` / `f4_rewind_run` / `f4_rewind_run₀`：L212 泛型版在 `Γ := Fin 4` 上的 `exact`。
* `f4_scan_rewind_run`：**扫描 + 终点步 + 回扫拼成整段**，
  步数 `(|R|+1) + 1 + ((|R|+1)+2)`，结果 `⟨⟨q,a0,exp⟩, [], ⊥, (g::R) ++ [⊥]⟩`。
  （L212 的 `wide_scan_run` 走完停在**仍在 `scan` 相位**的空白上，转 `rw0` 还要一步 `wide_step_scan_blank`；
  拼接时别漏这一步，否则总步数少 1。）

### §2 `exOne` 的 `Fin 4` 实例

* `f4_ex_one_run`：4 步写 `(blk c).c0…c3`（`blk : F4 → Blk4`，`ι : Option Bool → F4` **任意**——
  本段不需要单射；L220 的 `exists_injective_fin_four` 只在「4 格互异」时要）。
* `f4_ex_one_allCells`：`allCells` 形式（`L.reverse ++ (blk c).toList.map ι ++ R`）。

### §3 搬运相 `ins3TM`（L212 NOTES §5 的卡点）

**语义**：在头前插入 3 个空白（⇔ 后缀整体右移 3 格），用「状态里带 3 格延迟线」实现。

```lean
inductive ShPh | run | done
structure ShSt (Γ) where a b c : Γ; ph : ShPh
def ins3TM (blank : Γ) : TM (ShSt Γ) Γ
-- run 相位：若 (a,b,c,g) 全空白 ⇒ 转 done（stay）；否则写 a、右移、延迟线左移吞下 g：(a,b,c) ← (b,c,g)
-- done 相位：stay
```

| 定理 | 内容 |
|---|---|
| `ins3_not_halted` | 非 `done` 相位不停机（**调用时要显式传 `(blank := blank)`**：`blank` 不出现在配置类型里，推不出来） |
| `ins3_step_cons` / `ins3_step_nil` | 当前格 `g ≠ ⊥`：`⟨a,b,c⟩` → 写 `a`、右移、`(b,c,g)` |
| `ins3_step_blank` | 当前格 `⊥` 且延迟线未全空：同上（右带 `[]` 表示空白无限） |
| `ins3_flush3` | `c ≠ ⊥` 时 3 步从空白格把 `(a,b,c)` 原序写出 |
| `ins3_run` | **闭式**：`|R|+1+3` 步 → `⟨⊥⊥⊥,run⟩`，左栈 `([a,b,c] ++ (g::R)).reverse ++ L`，头在 `⊥`、右带 `[]` |
| `ins3_allCells` | 纸带 `= L.reverse ++ [a,b,c] ++ (g::R) ++ [⊥]` |
| `ins3_allCells₀` | `a=b=c=⊥` ⇒ `L.reverse ++ [⊥,⊥,⊥] ++ (g::R) ++ [⊥]`（**这就是「后缀右移 3 格」**） |
| `ins3_cost` | `|R|+1+3 ≤ 3·(|R|+1) + 3` |

**关键设计点（写的时候踩过的坑）**

1. 延迟线**初值全空白**就等价于「插入 3 格」；不需要单独 `load` 相位。整个循环只有一条规则，
   停机判据是 `(a,b,c,g)` **四格全空白**——所以 `|R|+1` 个符号 → 恰好 `|R|+1+3` 步写完，与延迟线初值无关
   （`n=0` 的边角：`g ≠ ⊥` 的前提把它排除了，`ins3_run` 因此只需 `hg`）。
2. `ins3_allCells` **不能**写成 `[⊥,⊥,⊥]`（我第一版就写错、被 `simp` 顶回来）：
   一般初值下写出来的是 `[a,b,c]`；要 `⊥⊥⊥` 必须走 `ins3_allCells₀`。
3. 空白用「右带 `[]`」编码（`TM.move` 的约定），所以 flush 段的右带恒 `[]`，单步引理只需 cons/nil 两支。

## 没做（下一步）

1. **单符号整步**（原卡第 3 项）：`exOne`（4 步写 4 格）与 `ins3TM` 现在是**两台独立的机**，
   要拼成「读 `c` → 搬后缀 3 格 → 写 4 格」一条 `run`，得造一台**合并状态**的机
   （`ESt Γ × ShSt Γ × 相位标签`），或者用「TM 组合/接力」引理。本卡时间不够，未动。
2. **多符号 `wide_expand_run`**（L212 NOTES §5）：需在 §3 之上加「回扫到头 / 下一个符号」的循环，
   每符号成本：`ins3` 写 `|R|+4` + 回扫 `|R|+4`，摊销 `≤ 2|S|+8` 步/符号 ⇒ 总 `O(|S|²)`，
   与 `transcribeCost L = 4L(4L+4)` 的二次账相容（L220 的 11 步结构不变）。
   注意：**目前 `ins3TM` 不回扫**（头停在插入段后的空白），回扫相要另加 `|R|+4` 步（未做）。
3. **收尾相 / 总等式**：未做。
4. 与 `blockSim4`（L222 那条线）的接口：`ins3TM` 的 `ShPh/ShSt` 是独立类型，
   接进 `BlockSim` 时按 L220 的 `padCfgLR` 约定（格数不变）对齐即可，未验证。

## 交接提示

* 全部结论只依赖 `propext`（`f4_scan_rewind_run` 另需 `Quot.sound`，来自 L212 的 `List` 引理链）。
* 复用 `ins3TM` 时记得：`ins3_not_halted`、`ins3_run` 的 `blank` 有时要显式给（前者必须，后者建议）。
* `ins3_step_blank` 的 `hδ` 用 `simp [ins3TM]` + `tauto`（`ite` 条件里有 `⊥ = ⊥` 要先化简）。
