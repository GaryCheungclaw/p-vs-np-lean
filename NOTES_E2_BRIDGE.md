# NOTES_E2_BRIDGE —— `bridge` 交接卡

**文件**：`PvsNP/StepBridge.lean`（`namespace PvsNP.StepBridge`）
**状态**：`lake env lean PvsNP/StepBridge.lean` 全绿；零 `sorry` / 零 `admit`；未新增公理。
**要读的上下文**：`NOTES_E1_SIMLOOP.md` §3/§4、`scratch/diff_E1.md`、`scratch/diff_E2.md`（选型）。

---

## 1. 这一棒补的是什么

E1 已交 `LoopSpec.run` / `cost` 闭式 / `noHalt`，缺口是 `hlink`：**一步的落点 → 下一步的起点**。
本棒造出 `bridge`：`oneStepOut` 的带形 → `oneStepIn` 的带形（`q' := m, m' := m, A' := A, a' := a, v' := k`）。

选型理由见 `scratch/diff_E2.md`：`oneStepOut` 的 `left`/`head` 与 `oneStepIn` **逐字相同**，
状态格已经是下一步要的 `m`，所以只剩「翻两格标记位」+「走回去」，**不需要** `fillW`/`fillL` 那套定宽改写。

## 2. 机件与定理（全部绿）

### 2.1 已复用的三件（§1，上一棒的）

`navR` / `navRstop` / `navLpass` / `navLthenR` + 各自的 `run` / `run_state`（前缀不停机）。
本棒用到 `navLpass`（左走撞 `s` 再左一步）与 `navLthenR`（左走撞 `s` 再右一步）。

### 2.2 新写两台

| def | 语义 | 状态 |
|---|---|---|
| `toX : TM (Fin 3) ΓL` | 右走撞 `x` → 改 `z` → 左退一步 → 接受（`0` 走 / `1` 接受 / `2` 拒绝） | `toX_step_ns` / `toX_step_x` / `toX_run0` / `toX_run` / `toX_run_state` |
| `toZ : TM (Fin 3) ΓL` | 左走撞 `z` → 改 `x` → 左走一步 → 接受 | `toZ_step_ns` / `toZ_step_z` / `toZ_run0` / `toZ_run` / `toZ_run_state` |

主形：
```
toX_run (Ys) (hYs : ∀ c ∈ Ys, c ≠ x) (t) (ht : t ≠ x) (L) (a) (ha : a ≠ x) (R) :
  toX.run (|Ys|+3) ⟨0, L, a, Ys ++ t :: x :: R⟩ = ⟨1, Ys.reverse ++ a :: L, t, z :: R⟩

toZ_run (Ys) (hYs : ∀ c ∈ Ys, c ≠ z) (X) (L) (a) (ha : a ≠ z) (R) :
  toZ.run (|Ys|+2) ⟨0, Ys ++ z :: (X :: L), a, R⟩ = ⟨1, L, X, x :: (Ys.reverse ++ a :: R)⟩
```

### 2.3 桥的带形（§7）

```
brY1 W m k a A = (encCellW W m).tail ++ s :: ((encCellW W m ++ encCellsW W A ++ encCellW W a) ++ o^k)
brR1 W k   R6  = w^(W-(k+2)) ++ s :: (o^(k+1) ++ z :: R6)
brRin  W m k a A R6 = brY1 ++ o :: x :: brR1                       -- oneStepOut 的右文
brRout W m k a A R6 = (encCellW W m).tail ++ s :: ((encCellW W m ++ encCellsW W A
                        ++ encHeadW W a ++ encCellW W k) ++ s :: (o^(k+1) ++ z :: R6))  -- oneStepIn 的右文
brY2 W k a  = o^k ++ w^(W-(a+2))
brX3 W m a A = o^a ++ (encCellsW W A).reverse ++ (encCellW W m).reverse
brL2 W m a A L = brX3 ++ s :: ((encCellW W m).tail.reverse ++ o :: (s :: L))
brR2 W k a R6 = x :: ((brY2).reverse ++ o :: (z :: brR1))
Qbr = ((Fin 3 ⊕ Fin 3) ⊕ Fin 3) ⊕ Fin 3
bridge : TM Qbr ΓL = ((toX.seq toZ).seq navLpass).seq navLthenR
bridgeIn  W m k a A L R6 = ⟨Sum.inl (Sum.inl (Sum.inl 0)), s :: L, o, brRin ...⟩
bridgeOut W m k a A L R6 = ⟨Sum.inr (1 : Fin 3), s :: L, o, brRout ...⟩
```

### 2.4 四段（§7.2–7.4，每段先单独绿）

| 定理 | 内容 |
|---|---|
| `brP1` | `toX.run (|brY1|+3) ⟨0, s::L, o, brRin⟩ = ⟨1, brY1.reverse ++ o :: (s::L), o, z :: brR1⟩` |
| `brP2` | `toZ.run (|brY2|+2) ⟨0, brY1.reverse ++ o :: (s::L), o, z :: brR1⟩ = ⟨1, brL2, o, brR2⟩`（用 `brY1_reverse_eq` 拆反文） |
| `brP3` | `navLpass.run (|brX3|+2) ⟨0, brL2, o, brR2⟩ = ⟨1, Ys₃ ++ o :: (s::L), y, s :: (brX3.reverse ++ o :: brR2)⟩` |
| `brP4` | `navLthenR.run (|Ys₃|+3) ⟨0, Ys₃ ++ o :: (s::L), y, s :: (brX3.reverse ++ o :: brR2)⟩ = ⟨1, s::L, o, (encCellW W m).tail ++ s :: (brX3.reverse ++ o :: brR2)⟩` |

`brP3`/`brP4` 需要 `hy : (encCellW W m).tail.reverse = y :: Ys₃`（把镜像格倒序拆成 `y :: Ys₃`，
`y` = 状态格最后一格的符号），以及 `hYs : ∀ c ∈ Ys₃, c ≠ s`、`hyne : y ≠ s`。

### 2.5 主定理

```
bridge_run (W m k a) (A) (L R6) (y) (Ys₃) (hA : ∀ p ∈ A, p.2 = false)
  (hy) (hYs) (hyne) :
  bridge.run (brT W m k a A Ys₃) (bridgeIn W m k a A L R6) = bridgeOut W m k a A L R6

bridge_run_full : 上式 ∧ ∀ i < brT …, (bridge.run i (bridgeIn …)).state ≠ bridge.accept ∧ ≠ bridge.reject
bridge_noHalt  : (bridge_run_full).2
brT_eq (hm : m+2 ≤ W) (ha : a+2 ≤ W) (hA' : ∀ p ∈ A, p.1+2 ≤ W) :
  brT W m k a A Ys₃ = 6*W + 2*(W*|A|) + 2*k + 9
example : (bridge.run 27 (bridgeIn 3 0 0 0 [] [] [])).state = bridge.accept   -- by decide
```

**步数闭式：`6W + 2W|A| + 2k + 9`**（`brT` = 四段 + 三个 `seq` 缝各 1 步）。

## 3. 还没有的（下一棒照这个接）

### 3.1 `bridge_hlink`（唯一缺口）

需要两条**带形等式**（都还是纯列表代数，没证）：

```
(A) oneStepOut W q m k a v A L R6 .right = brRin W m k a A R6
    -- 需要：encCfgW 展开 + encCellsW_append 两次 + o^(k+1) = o^k ++ [o] + append 结合
(B) oneStepIn W m m k a k A L R6 .right = brRout W m k a A R6
    -- 需要：encCfgW 展开 + encCellsW_append 两次
```

有了 (A)(B)，`bridge_hlink` 就是**一次 `seq_round`**：

```
theorem bridge_hlink (W q m k a v) (A) (L R6) (y) (Ys₃)
    (hq : q+2 ≤ W) (haW : a+2 = W) (hv : v+2 ≤ W) (hk : k+2 ≤ W-1) (hm : m+2 ≤ W-1)
    (hA : ∀ p ∈ A, p.2 = false ∧ p.1+2 ≤ W) (hy) (hYs) (hyne) :
  (oneStep.seq bridge).run (oneStepSteps W q m k a v A + 1 + brT W m k a A Ys₃)
      ⟨Sum.inl (oneStepIn W q m k a v A L R6).state, (oneStepIn …).left, .head, .right⟩
    = ⟨Sum.inr bridge.accept,
       (oneStepIn W m m k a k A L R6).left, .head, .right⟩
```

- 需要 `import PvsNP.StepOneStep`（现文件只 `import PvsNP.SimLoopTM`，`oneStepIn`/`oneStepOut` 不在作用域）；
- `oneStep` 那半用 `StepOneStep.oneStep_run_aux`（前提 `hq/haW/hv/hk/hm`，且 `oneStepSteps` 步）+ 它的
  `h_safe`；`bridge` 那半用 `bridge_run` / `bridge_noHalt`；
- 左文/头符号两边逐字相同（`s :: L` / `o`），**唯一的转换是 (A)**；
- 出口用 `← (B)` 把 `brRout` 换回 `oneStepIn …`。
- 这条一旦落地，E1 的 `LoopSpec.step_run`（`STEP := oneStep.seq bridge`，`hs := oneStepSteps + 1 + brT`）
  与 `ChainJoin.joinTM` 就接上了，`hlink` 那一格正式解除。

### 3.2 前提账（必须如实往下传）

| 前提 | 出处 | 说明 |
|---|---|---|
| `haW : a + 2 = W` | `StepOneStep.oneStepOut_right` / `oneStep_run_aux` | 降级头格 `(a,false)` 的填充为空，**现有代码自带**，桥不改它 |
| `hk : k + 2 ≤ W - 1`、`hm : m + 2 ≤ W - 1` | 同上 | 单步机的编码前提 |
| `hA : ∀ p ∈ A, p.2 = false` | 本棒的 `brY1_ne_x` | 桥第 1 段「右扫到第一个 `x`」要求 `A` 里没有标记格（否则会撞到别人的 `x`） |
| `hy / hYs / hyne` | 本棒 `brP3`/`brP4` | 镜像格倒序非空（`W ≥ 2`）+ 里面没有 `s` |

## 4. 风格/坑（留给下一个改这个文件的人）

- **`rw` 的 `++` 结合律**：`simp only [List.append_assoc]` 是把 `(A++B)++C` **右**归一；要反过来用 `←`。
- **`omega` 不做非线性**：涉及 `W * |A|` 的目标先 `generalize W * A.length = wa at *` 再 `omega`。
- **`Fin` 证明项重写**会 "motive is not type correct" → 用 `simp only [hW1]`（证明无关）而不是 `rw`。
- 语句里 `∀ (k) (Xs), hyp → body` 的**匿名**前提 omega 看不见 → 写成命名 binder `(hXs : …)`。
- `toX_run0` / `toZ_run0` 是「扫完但还没动手」的前缀形，`_run` = `_run0` + 一步，`_run_state` 从 `_run0` 取 `state = 0`。
