# E5 · `bridge` 收尾交接卡（2026-11-29，HEAD 接 `3a9340a`）

## 0. 一句话状态

- **上一棒剩的 2 处错全修绿**（`stageE1`，见 §1）；
- **`bridge` 本体六段全接上**（`brP6 → brP1` 阶梯，见 §3），**零 sorry / 零 admit**，
  公理只有 `propext` / `Quot.sound` / `Classical.choice`；
- **`bridge_run` 是逐字口径**（入口 `oneStepOut` 带子 → 出口 `oneStepIn` 带子，右文逐字相等），
  **不需要 `PadEq`**；`bridge_hlink` 也给了（`LoopSpec.step_run` 形状）；
- `decide` 小实例：`W=4` 跑满 54 步真落在接受态（§5）。
- 文件：`PvsNP/BridgeFull.lean`，1123 行（原 477）。**不动任何其它 `.lean`。**

编译：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeFull.lean` → 0 error。

## 1. 那 2 处错是什么、怎么修的（`stageE1`）

| 位置 | 报错 | 根因 | 修法 |
|---|---|---|---|
| L412 | `unsolved goals` | `rw [← htape]` 想证 `cfg = cfg`，但 `rw` 把目标里**两处**都重写了（`htape` 的 RHS 同时是左文整体和它的子串），留下 `take (take …)` 这种垃圾目标 | 改成**定向重写**：`exact congrArg (fun r => ⟨0, L_E, s, r⟩) htape.symm` |
| L415 | `omega could not prove` | 缺前提 `kn + 2 ≤ W`（`encCellW_length W kn ?` 要它；`hJ` 只给 `|J| + kb = W + kn`，推不出） | 定理签名加显式前提 `(hkn : kn + 2 ≤ W)`，`encCellW_length W kn hkn` |

教训（写进 audit）：**长度前提要在签名里显式列出**，别让 `omega` 从别的等式里现找。

## 2. 六段的物理位置（逐字，全部对上）

入口带子（`oneStepOut`）：

```
left = s::L   head = o
right = (encCfgW W mb ((mb,false)::(A++[(a,false),(kb,true)]))).tail
          ++ (s :: o^(kb+1) :: z :: (J ++ (y::R6s)))
```

出口带子（下一趟 `oneStepIn`，`q'=mb, m'=mn, k'=kn, a'=kb, v'=kn, A'=A++[(a,false)]`）：

```
left = s::L   head = o
right = (encCfgW W mb (((mn,false)::(A++[(a,false)]))++[(kb,true),(kn,false)])).tail
          ++ (s :: o^(kn+1) :: z :: (y::R6s))
```

六段（`stageA..stageF`，本棒把 E3 §3 的 A–E 拆成 A/B/C/D/E1/E2/F）：

| 段 | 干什么 | 机 | 步数 |
|---|---|---|---|
| A | 跳过状态格 + `s`，落在镜像格头 | `rightBy (W+1)` | `W+1` |
| B | 镜像格原位改写 `encCellW W mn` | `fillW W (encCellW W mn)` | `W` |
| C | 跳过 `A` 的格 + `(a,false)` 格 | `rightBy (W·|A|+W)` | `W·|A|+W` |
| D | 跳过 `(k,true)` 格，落在残留段 `s` | `rightBy W` | `W` |
| E1 | 在 `s` 处原位写新格 `encCellW W kn` | `fillW W (encCellW W kn)` | `W` |
| E2 | 写 `tSeg kn = s::o^(kn+1)::z`，头落 `y` | `fillW (kn+3) (tSeg kn)` | `kn+3` |
| F | 左走回锚点 `s::L`、头回 `o` | `leftBy (backLen)` | `backLen` |

`backLen W nA kn = W·nA + 5W + kn + 4`；`bridgeSteps = (W+1)+1+(W+1+((W·nA+W)+1+(W+1+(W+1+((kn+3)+1+backLen)))))`
（6 次 `seq` 交接各 1 步）。

### 关键结论：**逐字成立，不用 `PadEq`**

E3 §3.4 担心的「垫片」不是额外的近似：只要把入口残留段写成
**`R6 = J ++ R6'`（且 `|J| + kb = W + kn`）**，E1/E2 写满 `W + (kn+3)` 格后**正好吃掉**
`J` 的全部、头落到 `R6'` 的第一格 `y` 上，出口就是 `oneStepIn` 的带子（`R6'` 原样）。
所以前提里带 `hJ : J.length + kb = W + kn` 就够了 —— 这是「垫片算术」的**等式形式**，
不是 `PadEq`。

## 3. 阶梯引理（都在 `PvsNP/BridgeFull.lean`）

| 引理 | 内容 |
|---|---|
| `stageA…stageF` | 单段整趟（run，带物理位置） |
| `rightBy_run_block0` / `fillW_run_block0` / `leftBy_run_block0` | 块版 run |
| `brP6` / `brP6_run` | `E2 ▸ F`（+ nohalt） |
| `brP5` / `brP5_run` | `E1 ▸ brP6` |
| `brP4` / `brP4_run` | `D ▸ brP5` |
| `brP3` / `brP3_run` | `C ▸ brP4` |
| `brP2` / `brP2_run` | `B ▸ brP3` |
| `brP1` / `brP1_run` | `A ▸ brP2` = `bridgeTM`（`brP1_eq_bridgeTM : rfl`） |
| **`bridge_run`** | `oneStep ▸ bridge`（`bridgeFull`）整趟：**逐字**从 `oneStepIn` 带子到下一趟 `oneStepIn` 带子，步数 `oneStepSteps + 1 + bridgeSteps`，含全程不停机 |
| **`bridge_noHalt`** | `bridge_run` 第二分量 |
| **`bridge_hlink`** | `LoopSpec.step_run` / `step_safe` 的形状（`(bridgeFull …).start/accept` 写法） |
| `oneStepOut_right_eq_brIn` / `brOutRight_eq_oneStepIn` | 带子逐字对账 |

每层都写成 `(run = …) ∧ (∀ i < 步数, 不撞 accept/reject)`，串接一律走 `PvsNP/Seq.lean` 的 `seq_round`。

## 4. 和别的实现的区别（避免重复劳动）

- `PvsNP/StepBridge.lean` 里的 `bridge_run`（E2 那一棒，步数 `6W+2W|A|+2k+9`）是 **`navL` 导航版**；
- `PvsNP/BridgeHlink.lean`（E4 那一棒）是**另一条** `bridge_hlink` 路线（namespace `PvsNP.BridgeHlink`）；
- 本文件是 **E3 §3 的物理六段**（`rightBy`/`fillW`/`leftBy` 原位改写），独立、逐字、可 `decide`。
  三者 namespace 不同，不冲突。

## 5. 步数闭式数值与 `decide` 小实例

```lean
example : backLen 4 0 0 = 24 := by decide
example : bridgeSteps 4 0 0 = 54 := by decide
example : ((bridgeTM 4 0 1 0 0 0).run (bridgeSteps 4 0 0)
    ⟨Sum.inl (0 : Fin 7), [s], o, brInRight 4 0 0 2 [] [w,w,w,w] z []⟩).state
      = (bridgeTM 4 0 1 0 0 0).accept := by decide     -- 54 步真跑，落接受态
```

## 6. 还剩什么（下一棒）

1. **把参数族包成定机**：`bridgeFull` 的参数是 `(W, mb, mn, kb, kn, nA, a, v, q)` 一族；
   `LoopSpec.STEP` 要**一台**定机 → 需要「查表机」把 `(mn, kn)` 从带子上解出来、
   把 `oneStep ▸ bridge` 包成参数由带子决定的机。`bridge_hlink` 已给「参数给定时这一趟逐字接上」。
2. **迭代不变量**：`A` 每趟长一格（`A' = A ++ [(a,false)]`），所以要一条
   「第 i 趟 `|A| = i` 且格值界 `p.1 + 2 ≤ W`」的不变量（`hA` 必须逐趟传下去）。
3. `LoopSpec` 实例化（`b` 步 + `test_halt`），再往上就是 `simLoopTM` 的总账。

## 7. 验证命令（照旧）

```bash
export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeFull.lean
```
零 sorry / 零 admit；公理只 `propext` / `Quot.sound` / `Classical.choice`。
