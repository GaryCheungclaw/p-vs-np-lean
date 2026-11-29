# NOTES_E4_BRIDGE —— `bridge_hlink` 交接卡（E4 线）

**文件**：`PvsNP/BridgeHlink.lean`（`namespace PvsNP.BridgeHlink`）
**状态**：`lake env lean PvsNP/BridgeHlink.lean` 全绿（0 error）；零 `sorry` / 零 `admit`；
`#print axioms` 实查：`bridge_hlink` 只依赖 `propext, Classical.choice, Quot.sound`。

---

## 0. 先说清本棒改了路线（重要）

开工时按 E3 的五段/六段**物理接法**在 `PvsNP/BridgeFull.lean` 里把
`stageA / stageB / stageC / stageD / stageE1 / stageE2 / stageF` 全部证绿（见 §3），
但 `git log` 一查：**E2 线已经在 `PvsNP/StepBridge.lean` 交了另一套更省的桥**
（`toX ▸ toZ ▸ navLpass ▸ navLthenR`，闭式步数 `6W + 2W|A| + 2k + 9`）：

```
bridge_run / bridge_run_full / bridge_noHalt（StepBridge.lean:1428 / 1522 / 1531）
```

而 `StepBridge.lean:20` 与 `NOTES_E2_BRIDGE.md §3.1` 都把**唯一缺口**标成 `bridge_hlink`。
所以本棒不再重复造 `bridge`，改为把那一格补上 —— 交付物 `BridgeHlink.lean`。

## 1. 交的东西（全部绿）

| 定理 | 内容 |
|---|---|
| `replicate_shift_o` | `o^(k+1) ++ X = o^k ++ o :: X` |
| `encCellW_ne_nil` / `encCellW_tail` | `(encCellW W v).tail = o^v ++ z :: w^(W-(v+2))` |
| `encCellsW_head` | `encCellsW W ((m,false)::A) = encCellW W m ++ encCellsW W A` |
| `encCellsW_snoc_f` | `encCellsW W (A ++ (a,false)::(k,true)::[]) = encCellsW W A ++ (encCellW W a ++ (encHeadW W k ++ []))` |
| `encCellsW_snoc_t` | 同上但 `(a,true) :: (k,false)` |
| **`oneStepOut_right_brRin`** | **(A)** `(oneStepOut W q m k a v A L R6).right = brRin W m k a A R6` |
| **`oneStepIn_right_brRout`** | **(B)** `(oneStepIn W m m k a k A L R6).right = brRout W m k a A R6` |
| **`bridge_hlink`** | `oneStep ▸ bridge` 从第 `i` 趟入口走到第 `i+1` 趟入口，**逐字 = `LoopSpec.step_run` 形状** |

### `bridge_hlink` 的准确形

```
theorem bridge_hlink (W q m k a v) (A) (L R6) (y) (Ys₃)
    (hq : q+2 ≤ W) (haW : a+2 = W) (hv : v+2 ≤ W)
    (hk : k+2 ≤ W-1) (hm : m+2 ≤ W-1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1+2 ≤ W)
    (hy : (encCellW W m).tail.reverse = y :: Ys₃) (hYs : ∀ c ∈ Ys₃, c ≠ s) (hyne : y ≠ s) :
  (oneStep.seq bridge).run (oneStepSteps W q m k a v A + 1 + brT W m k a A Ys₃)
      ⟨Sum.inl (oneStepIn W q m k a v A L R6).state, …left, …head, …right⟩
    = ⟨(oneStep.seq bridge).accept, (oneStepIn W m m k a k A L R6).left, …head, …right⟩
```

证法：`seq_round`（`Search5Run.lean:231`）一次；
`oneStep` 那半用 `StepB.oneStep_run_aux`（`.1` run / `.2` safe，前提 `hq haW hv hk hm hA`）；
`bridge` 那半用 `bridge_run` / `bridge_noHalt`，右侧先用 `← (B)` 折回 `brRout`。

## 2. 下一步（接 `LoopSpec` 只差填字段）

`LoopSpec`（`SimLoopTM.lean:199`）要的三条：

* `STEP := oneStep.seq bridge`
* `hs := oneStepSteps W q m k a v A + 1 + brT W m k a A Ys₃`
* `step_run := bridge_hlink …`（逐字）
* `step_safe := (seq_round …).2`（本文件没单独交，但 `seq_round` 的合取第二项就是它）

剩下的都是「把 `entry`/`hA`/`hy`/`hYs` 从 layout 那边接出来」的账，
不是机件问题。

## 3. 另：`BridgeFull.lean`（六段物理接法，已绿，未串）

按 E3 的五段方案做时发现**少一段**：写完新格还得**走回锚点**，否则头不回到 `o`。
定成六段 + 步数：

| 段 | 机 | 步数 |
|---|---|---|
| A | `rightBy (W+1)` | `W+1` |
| B | `fillW W (encCellW W mn)`（写镜像格） | `W` |
| C | `rightBy (W·|A|+W)` | `W*nA+W` |
| D | `rightBy W` | `W` |
| E1 | `fillW W (encCellW W kn)` | `W` |
| E2 | `fillW (kn+3) (tSeg kn)`（小写入器） | `kn+3` |
| F | `leftBy (backLen)`（走回锚点） | `W*nA + 5W + kn + 4` |

`backLen W nA kn := W*nA + 5*W + kn + 4`；`bridgeTM` 已定义（右嵌套 `seq`）；
每段都有整趟 `run` 引理（`stageA`…`stageF`）+ `leftBy_run_state`。
**没做的**：七层 `seq` 串接（`bridge_run_full`）。卡点是「每段入口状态都是 `⟨0⟩` 而串接后是 `Sum.inl …`」，
需要一层 `seq_round` 的嵌套归纳 —— E2 已交了功能等价的 `bridge_run`，故本棒没继续投这里。

**垫片前提（E3 §3.4 的卡点）**：`hJ : J.length + kb = W + kn`，即尾段 `R6 = J ++ R6'` 且
残留段变长 `kn - kb` 正好被新格 `W` 吃掉。`PolyLayout` 里没有对应引理，按参数写并注明来源 = 垫片算术。
