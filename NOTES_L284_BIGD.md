# L284 · `ExactGapBigD` 的 `|x| ≤ 1` 派发守卫（**已闭合**）

**交付**：`PvsNP/CollapseExactBigDSmall.lean`（771 行，零 sorry / 零 admit）

## 结论

```lean
theorem ExactGapBigD_uncond : ExactGapBigD          -- ∀ s, 3 ≤ s.d → PrintsExactQuery s
theorem printsExactQueryAt_big (s) (hd : 3 ≤ s.d) :
    PrintsExactQueryAt s (fun n => n ^ s.d + s.d)   -- 同一件事的拆开形式
theorem pspace_subset_OracleP_of_smallD (hA : ExactGapSmallD) :
    PSPACE ⊆ OracleP codeOracle2                    -- 义务 B 已无条件，只剩义务 A
```

## 机器（`bigOTM s`）

状态 `QB s = Fin 5 ⊕ (QS s ⊕ QC s)`（守卫 / `smallOTM` / `odo` 链），转移表 `bigδ`：

| 输入 | 守卫动作（步数） | 交给 | 总步数 `bigT s n` |
|---|---|---|---|
| `x = []` | `g0` 见空白，原地（1） | `smallOTM` | `sqL0 s + 4` |
| `x = [b]` | `g0` 右移、见空白、左移回格 1（2） | `smallOTM`（尾部多一格空白，靠 `stay_run_retape` 消掉） | `sqL1 s + 5` |
| `2 ≤ \|x\|` | 同上但第二格非空白（2） | `odoTM s.d ▸ codeEmitOTM (codeTail s)` | `odoTotalSteps + \|codeTail s\| + 4` |

三段到各自询问态后再各走一步落进统一询问态 `gAsk`（`Sum.inl gAsk` = `bigOTM.ask`）。
`bigT` 分段定义且 `PolyBoundedSteps`（`bigT_poly`）；末态 `ask`/`buf` 逐字对上
`codeQuery s x (|x|^s.d + s.d)`。

## 关键通用件（本文件新证）

* `orun_ask_no_early`：终点在询问态 ⇒ 之前既不早停、也不早问。
  靠 `yes = accept`、`no = reject`、`ask ≠ accept/reject`（停机黏 + 询问即答）。
  ⇒ 三段「嵌入模拟」的前提一次拿到，不必深入 `odo` / `smallOTM` 内部。
* `stay_ostep_head` / `stay_run_head` / `stay_ostep_retape` / `stay_run_retape`：
  「写回原符号 + 头不动」的机器，轨迹与带子两端无关
  ⇒ 守卫回卷后「右边多一格空白」的配置与 `oinit [b]` 跑出同样结果（`small_run_one_padded`）。
* 嵌入模拟：`move/step/ostep/run_embS`、`*_embC`（前提 = `orun_ask_no_early` 给的那一条）。

## 机检

- `lake env lean PvsNP/CollapseExactBigDSmall.lean` → **EXIT=0**
- `#print axioms`（全部）：`[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**
- olean 已生成：`.lake/build/lib/lean/PvsNP/CollapseExactBigDSmall.olean`

## 未做 / 注意

- **未改任何既有 `.lean`**；`CollapsePrinterExact.pspace_subset_OracleP_unconditional` 原样，
  现在可以 `pspace_subset_OracleP_unconditional hA ExactGapBigD_uncond` 直接接上（本文件给了别名）。
- 剩下唯一义务：`ExactGapSmallD`（`s.d ∈ {0,2}`；`s.d = 0` 的机器在 `CollapseExactD0.d0OTM`，
  `s.d = 2` 仍需 `|x|^2+2` 的打印机——另有会话在做 `CollapseExactD2.lean`，本文件不碰它）。
