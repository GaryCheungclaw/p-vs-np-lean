# E8 · `copyRun` 收尾相：`cleanUp`（出口 → 定宽格 `encCellW W v`）交接卡（2026-11-29，接 `9fdb9eb`）

## 0. 一句话状态

- **`copyClean_run` 绿**（`PvsNP/CopyFinish.lean`）：E7 说的「最小补法」（换掉 `copyRun` 的收尾相、
  不动主循环 `fold`）落成一台 **3 状态**收尾机 `cleanUp`，**没改 `StepCopy2.lean`**，
  逐字给出口：`copyRun` 出口 → `W+2` 步 → 定宽格 `encCellW W k`（头停在格的 `z` 上，格后空白）。
- **步数 `W+2`**，对 `W` **线性**（`1 + (k+1) + 1 + (W-k-2) + 1`）；机器里**没有**计数器。
- `copyClean_cell`（写成 `encCellW` 带形）+ `copyClean_decode`（`decCell` 读回来 = `k`）
  + `copyClean_noHalt`（`W+1` 步内状态只在 `{0,1}`）+ `decide` 小例 2 个（`W=4,k=1` 6 步；`W=3,k=0` 5 步）。
- **`writeBackClean_handover` 绿（无条件）**：入口 = E7 `writeBack_run` 的出口（`Sum.inl writeBack.accept`），
  `1` 步交接 + `W+2` 步 = 干净格。
- **`writeBackClean_run` 绿，但带 1 个前提 `hSafe`**（见 §2）：整趟 `navL ▸ copyRun ▸ cleanUp`，
  入口同 E7 `writeBack_run`，出口干净格。差的那一格是 `writeBack` 在自己 `writeBackSteps` 步里**不停机**。
- **`bridgeDetFull_run` 仍没做**（§4）——不是本棒能补的，硬挡在六段写格器（E7 §4 已记，本棒复核仍成立）。
- 零 sorry / 零 admit；`#print axioms` → 只 `propext` / `Quot.sound`。
- 只新增 `PvsNP/CopyFinish.lean` + 本 NOTES + `scratch/audit_E.txt` 追加，**没改任何已有 `.lean`**。

编译：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/CopyFinish.lean` → 0 error。

## 1. `cleanUp`：3 状态、`W+2` 步

`copyRun`（E7 实测）出口：`o^(k+1) | x | w^(W-k-2) | s | o^(k+1) | z(head)`
（带上读；比定宽格多一个 `s`、源块留一份、格首是 `x` 不是 `z`）。

| 状态 | 读符号 | 动作 |
|---|---|---|
| `0` | `o` / `z` | 写 `z`，左移 |
| `0` | `s` | 写 `z`，左移，进 `1` |
| `1` | `w` | 写 `w`，左移（**垫片原样留着**）|
| `1` | `x` | 写 `z`，接受（stay）|

```
copyClean_run (W k) (hW : k+2 ≤ W-1) L R :
  cleanUp.run (W+2) ⟨0, o^(k+1) ++ (s :: (w^(W-k-2) ++ (x :: (o^(k+1) ++ L)))), z, R⟩
    = ⟨2, o^(k+1) ++ L, z, w^(W-k-2) ++ z^(k+3) ++ R⟩
```

出口带上：`L.reverse ++ encCellW W k ++ z^(k+3) ++ R`，头在 `encCellW` 的那个 `z` 上。
`z^(k+3)` = 源块 `o^(k+1)` + 被擦的 `s` + 入口那个 `z` 全变空白 —— 语义上就是「清干净」。

**为什么 `k+2 ≤ W-1` 够**：`W-k-2 ≥ 1`，保证状态 1「擦掉 `s` 之后至少先看到 `w` 才可能看到 `x`」。
（其实 `m=0` 也走得通 —— 状态 1 直接读 `x` 就接受；本棒的证明只用了 `m ≥ 1` 这一档。）

## 2. 只差一格：`writeBack` 自己的不停机

`writeBackClean_run` 的 `hSafe`：
```
∀ i < writeBackSteps W k, (writeBack.run i c₀).state ≠ writeBack.accept ∧ ≠ writeBack.reject
```
**为什么需要**：`seq_run_inl_from`（左段镜像）要求左机在 `t` 步里不停；`writeBack` 的接受态就是
`Sum.inr 8`（= `copyRun` 的 accept）。所以要在 `navL ▸ copyRun` 前缀里用 `seq`，就得知道
`copyRun` 的状态轨迹**直到最后一步**都不进 `8`/`9`。

**现状**：`StepCopy.lean` / `StepCopy2.lean` 里**没有** `copyRun_noHalt`
（`finish_run` 只给「跑完 `pad+2k+8` 步的终态」，中间状态藏在 `round_zero`/`round_pos`/`leftOverY`/
`step_atS5`/`copy_restore` 那些子引理里，没被汇总成一条「不停机」）。E9 的**唯一**剩余活：
把这条汇总出来（1 条引理，纯状态轨迹，不用重证任何转移）。**工作量的诚实估计**：要么重写一遍
`finish_run` 的 `glue` 链并逐段记 state（约 100~150 行），要么给 `StepCopy.lean` 每个子引理加
一条并行 `_state` 版（同量级）。所以本棒**没有**硬凑。

**已经无条件拿到的**：`writeBackClean_handover`（§3）—— 这就是「两段真跑 + 接口」里的接口。

## 3. 接口（无条件）

```
writeBackClean := writeBack.seq cleanUp     -- 状态空间 ((Fin 4 ⊕ Fin 10) ⊕ Fin 4)

writeBackClean_handover (W k) (hW) L R :
  writeBackClean.run (1 + (W+2))
    ⟨Sum.inl writeBack.accept, o^(k+1) ++ (s :: (w^((W-1)-(k+1)) ++ (x :: (o^(k+1) ++ L)))), z, R⟩
    = ⟨Sum.inr 2, o^(k+1) ++ L, z, w^(W-k-2) ++ z^(k+3) ++ R⟩
```
拼法：`TM.seq_step_accept`（1 步交接）+ `EnumLoop.seq_run_inr_any`
（右段**不需要**不停机假设）+ 本文件 `copyClean_run`。

⇒ 组合口径（**主会话可以直接用**）：
```
writeBack_run (E7)            : 入口 ──(writeBackSteps)──▸ copyRun 出口
writeBackClean_handover (E8)  : copyRun 出口 ──(1 + W+2)──▸ 干净格 encCellW W k
```
两句串起来 = 整趟，只是不在 Lean 里合成一条（要合成只有 `hSafe` 这一格）。

## 4. `bridgeDetFull_run` 为什么还停着（复核 E7 §4，结论不变）

`bridgeDetFull`（`PvsNP/BridgeDet.lean` / `BridgeFull.lean`）**自带**一套参数化写格器
（`PvsNP.BridgeDet.lean` §「六段」：`oneStep`/`fillW`/`rightBy`/`encCellsW` …），它的入口/出口是
「整片 `encCellsW W A` 定宽格串」，**不是** E7/E8 这条 `navL` 认的「`x w^(W-1)` + `s` + 源块」槽形。
E7 已给的二选一，本棒复核都仍成立：

* **A 方案（换写器）**：把六段的最后一段「写格」换成 `writeBackClean` 的入口形 —— 要重证六段里
  最后一段与 `BridgeFull` 的接缝（`encCellsW` 的 `w` 垫片 ↔ 本机的 `x w^(W-1)` 槽），
  等于改 `BridgeFull` 的**出口形状**，红线（不许改已有 `.lean`）挡住；要做得另开一个文件把那段重造。
* **B 方案（让计数器留带上，不要求干净格）**：**不接 `cleanUp`**，直接把 `writeBack_run` 的出口
  （`o^(k+1) s w^… x o^(k+1) …`）当下一段入口，让下一段的 `decodeCell` 从 `o^(k+1) ++ …` 里读值
  （`decodeCell` 数开头 `o`，对多出的 `s`/残留**不敏感** —— `decCellC` 只看开头 `o` 段）。
  **确切做法**：`bridgeDet` 的读格段（`readHdr`/`decodeCell`）已经有 `decodeCell (encCellW W v ++ r)`
  这条；B 方案只需再给一条 `decodeCell (o^(k+1) ++ (s :: r)) = some (k, false, s :: r)` 形的
  小引理（同样按 `decCellC` 递归 2~5 行），然后把「写回段出口」直接接到「读格段入口」，
  **不需要** `hSafe`、**不需要** `cleanUp`。代价：带上多一个 `s` 和一份源块副本，
  后面每格宽度算 `W` 时要记着「+1 个 `s`」；`BridgeFull` 的 `encCellsW` 定宽假设会被破坏 ⇒ 只适合
  「逐格读写」的流水线，不适合「整片定宽格串」的六段。**推荐**：六段要保持定宽就走 A；
  只想先打通「读到值 → 写回值 → 再读」就走 B。

## 5. 交接

* 新文件：`PvsNP/CopyFinish.lean`（410 行，0 error，无 sorry/admit）。
* 关键名字：`cleanUp`、`run1_{z,o,s,w,x}`、`walk0/walk1`、`walk0_state/walk1_state`、
  `copyClean_run`、`copyClean_cell`、`copyClean_decode`、`copyClean_noHalt`、
  `writeBackClean`、`writeBackClean_handover`、`writeBackClean_run`。
* 下一步（E9）建议：`copyRun_noHalt`（§2）→ 然后把 `writeBackClean_run` 的 `hSafe` 消掉，
  再按 §4 选 A 或 B 接 `bridgeDetFull`。
