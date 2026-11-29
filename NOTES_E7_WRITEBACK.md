# E7 · 数值写回（`writeBack = navL ▸ copyRun`）交接卡（2026-11-29，接 `274b44d`）

## 0. 一句话状态

- **写回段立住了**：`navL`（符号驱动的左行，停在槽首标记 `x` 上，`|U|+3` 步）+
  `writeValue = StepCopy2.copyRun`（现成 unary 复制原语）+ 串成 `writeBack = navL ▸ writeValue`：
  `writeBack_run` **逐字成立**（`W`、`k` 任意，`k+2 ≤ W-1`），步数显式
  `writeBackSteps W k = (W-1)+3 + 1 + ((k+1)*(2*(W-1)+8) + ((W-1)+2*k+8))`
  —— 固定 `k` 时对 `W` **线性**。`navL_noHalt` / `writeBack_safe`（左行段不停机）。
- **`decide` 小例真跑**：`navL` 6 步（`W=4`）、值 0（`k=0,pad=2`，22 步）、值 1（`k=1,pad=3`，41 步）。
- **零 sorry / 零 admit**；`#print axioms` → 只 `propext` / `Quot.sound`（`writeValue_ex1` 只 `propext`）。
- **`bridgeDetFull_run`（readHdr ▸ 六段 ▸ writeBack）没做** —— 挡住的位置在 §4，不是本棒能补的
  （要动六段出口形状 = 重证六段，红线）。
- 只新增本文件 + 本 NOTES + `scratch/audit_E.txt` 追加，**没改任何已有 `.lean`**。

编译：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/WriteBack.lean` → 0 error。

## 1. `navL`：左行回槽（符号驱动，不带计数器）

槽写成 `x w^(W-1)`（`x` = 「这一格要写值」的标记）。`navL` 状态只有 4 个：

| 状态 | 读符号 | 动作 |
|---|---|---|
| `0` | `s` | → `1`，左移（跨过槽右邻居的 `s`）|
| `0` | 其它 | 留 `0`，左移 |
| `1` | `x` | → `2`（接受），stay |
| `1` | 其它 | 留 `1`，左移 |

逐步（带子 `… L | s(锚) | x w^(W-1) | s | HEAD …`）：

- `navL_run (U)`：入口 `⟨0, (s :: U) ++ x :: s :: L, a, R⟩` → 出口 `⟨2, s :: L, x, U.reverse ++ s :: a :: R⟩`，
  `|U|+3` 步（`U` = 槽尾巴，不含 `s`/`x`）；
- `navL_walk`：状态 1 的中段（`|Wh|+2` 步）；
- `navL_walk_state`：`|Wh|+1` 步内状态恒 `1`；`navL_noHalt`：`|U|+3` 步内不撞两个出口。

**为什么这样是「符号驱动」**：机器里**没有** `W`/计数器，步数只是带子量的函数
（和 E6 的 `readHdr = navR` 一个口径）。

## 2. `writeValue`：`copyRun` 就是写值原语

`StepCopy2.copyRun_run (k pad)` 的入口正好是 **`x | w^pad | s | o^(k+1) | z`** ——
「标记 `x` + W 宽垫片 + 源块」。`navL` 停的 `x` 正是它的入口头，所以直接接得上：

```
writeValue_run k pad (k+2 ≤ pad) L R :
  writeValue.run (writeValueSteps k pad) ⟨0, L, x, w^pad ++ s :: o^(k+1) ++ z :: R⟩
    = ⟨8, o^(k+1) ++ (s :: (w^(pad-(k+1)) ++ (x :: o^(k+1) ++ L))), z, R⟩
```

`writeValueSteps k pad = (k+1)*(2*pad+8) + (pad+2k+8)`（`StepCopy2` 原式，没重证）。

## 3. 整趟 `writeBack_run`

```
writeBack := navL.seq writeValue : TM (Fin 4 ⊕ Fin 10) ΓL

writeBack_run (W k) (hW : k+2 ≤ W-1) L R :
  writeBack.run (writeBackSteps W k)
      ⟨start, s :: (w^(W-1) ++ x :: s :: L), o, o^k ++ z :: R⟩
    = ⟨accept, o^(k+1) ++ (s :: (w^((W-1)-(k+1)) ++ (x :: o^(k+1) ++ s :: L))), z, R⟩
```

拼装：`seq_run_inl_from`（左行段）+ `seq_step_accept`（交接 1 步）+
`PvsNP.EnumLoop.seq_run_inr_any`（右阶段，**不需要** `copyRun` 的不停机假设）。

## 4. 口径差：挡住 `bridgeDetFull_run` 的**确切位置** + 最小补法

### 4.1 `copyRun` 的出口**不是**干净定宽格（本棒实测）

`copyRun` 输出：`o^(k+1) | s | w^(pad-k-1) | x | o^(k+1) | z`
—— 比原布局**多出一个 `s`**，源块还**留了一份**（`x :: o^(k+1)`）。
也就是说：`copyRun` 是「外带一份副本」的复制机，**不是**「把定宽格原地改成 `encCellW W v`」。

⇒ 本文件**没有**证「槽 → `encCellW W v`」。要证这一句，最小补法是**换掉 `copyRun` 的收尾相**：
`StepCopy2.finish_run` / `copy_restore` 是「走过剩余 `y` 段 → 把 `y` 全改回 `o`」，
把它改成「写 `z` + 把源段原位恢复成 `o^(k+1) z w^(pad-k-2)` 的定宽形」即可（1 台机 + 1 条收尾引理，不碰主循环 `fold`）。

另一条路：**不要求**干净格 —— 把 `writeBack_run` 的出口形状（本节那条）直接当成下一段的入口，
让下一段的 `decodeCell` 从 `o^(k+1) ++ …` 里读值（`decodeCell` 数开头 `o`，对多余 `s` 不敏感）。

### 4.2 「六段出口形状」这道缝（E6 §4.2 的两条路之一）

`bridgeDetFull_run` 要 `readHdr ▸ 六段 ▸ writeBack`。但：

- **六段（E5 `BridgeFull`）自己已经有一个「写镜像格」的写器**
  （`BridgeFull.lean:331` §B：按 `mn` 参数化的小写入器，写 `encCellW W mn`），
  它的**出口**不提供本文件需要的「`x w^(W-1)` 空槽 + `s` + 源块」形状；
- 本文件的 `writeBack` 要求入口是 **「槽首 `x`、槽右是 `s`、再右是源块 `o^(k+1)`」**
  —— 这是「标记槽 + 源块相邻」的布局，六段跑完时**没有**。

⇒ 要接成整趟，二选一（都是**改六段**或**改布局**，超本棒范围）：

1. **把六段的写格器换成本文件的 `navL ▸ copyRun`**（即重证 `BridgeFull` §B 的出口形状，
   §4.1 的收尾相改完才能得到 `encCellW`）；
2. **让计数器留在带子上**（E6 §4.2 的 B 方案）：参数 `mn/kn` 由带子给，六段不再需要按 `mn/kn`
   放进状态 —— 这条路和本文件的「符号驱动」口径一致，是**首选**。

挡住的位置一句话：**`BridgeFull` §B 的 `writeCell` 型写器（参数化）与本文件的
`navL ▸ copyRun`（符号驱动）是同一件事的两种实现，出口形状不同；整趟要选一种，并把另一种删掉。**

## 5. 验证

```bash
export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/WriteBack.lean   # 0 error
```

⚠️ 环境注记：`274b44d` 时 `.lake/build/lib/lean/PvsNP/BridgeDet.olean` **不存在**
（E6 只跑过 `lean PvsNP/BridgeDet.lean`，没落 olean）。本棒为了让 `import PvsNP.BridgeDet`
能解析，用 **`lake env lean -o .lake/build/lib/lean/PvsNP/BridgeDet.olean PvsNP/BridgeDet.lean`**
单独生成了这一个 olean（**不是** `lake build`，也没改任何 `.lean`）。

## 6. 还剩什么（下一棒）

1. §4.1：`copyRun` 收尾相改法（或走「不要求干净格」的路线，用 `decodeCell` 兼容）。
2. §4.2：整车整趟（选项 2 首选）。
3. `LoopSpec` 实例化（`b` 步 + `test_halt`）—— 要 1/2 定了才有意义。
