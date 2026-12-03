# CARD S2-N118 · 修 D11：给 `AlgCollapseWitness` 加 `0 < nbits`

## 0. 交接卡

工作目录：`~/.openclaw/workspace-main/projects/frontier/p-vs-np-lean/`
HEAD：`a790218`（`lake` 在 `~/.elan/bin/lake`，先 `export PATH="$HOME/.elan/bin:$PATH"`）

## 1. 要修什么（D11，N115 已登记）

`AlgBarrierConditional.lean:65`：

```lean
def AlgCollapseWitness (A : List Bool → Bool) : Prop :=
  ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool), A = @algOracleBit p nbits m inst f
```

问题：**`nbits = 0` 时 `algOracleBit` 退化成常值函数**（N109 已机检：`encQuery p 0 m x j = []`，
空串上取值只由 `f 0⃗` 决定）。让这种退化 oracle 当「代数坍缩世界」的见证，是把屏障说弱了。

D11 的影响面（N115 已数）：9 个使用点（`AlgBarrierConditional` 8 处 + `SecondStepLedger:141`），
外加这个使能 `def` 本身。

## 2. 任务：改 `AlgCollapseWitness` 加 `0 < nbits`，并把下游全部修绿

### ① 改定义
```lean
def AlgCollapseWitness (A : List Bool → Bool) : Prop :=
  ∃ (p nbits m : ℕ) (inst : Fact p.Prime) (f : (Fin m → Bool) → Bool),
    0 < nbits ∧ A = @algOracleBit p nbits m inst f
```

### ② 修下游（8 + 1 处）
逐个 `lake env lean` 过。凡是原来靠 `obtain ⟨p, nbits, m, inst, f, hA⟩` 解构的地方，
现在要多解构一个 `hnb`。**不许把 `hnb` 丢掉不用**（如果丢掉了，说明该处根本不需要
`nbits > 0`，那就在注释里写明为什么，而不是默默消掉）。

### ③ 加一条守门定理（把 D11 钉死）
```lean
theorem algCollapseWitness_ne_zero :
    AlgCollapseWitness A → ∃ p nbits m inst f, 0 < nbits ∧ A = @algOracleBit p nbits m inst f
```
（其实这就是定义展开，写成定理是为了让「见证里必有正位宽」可被 `#check` 到。）

### ④ 若某条定理因此变强/变弱，逐条说明
改完 `AlgBarrierConditional` 的 8 条主定理，签名里凡是出现 `AlgCollapseWitness` 的，
结论强度有没有变？**逐条**在汇报里写一句（变强 / 不变 / 变弱）。变弱的不许留，要么回退该条，要么写明理由。

### ⑤ 文档同步
`SECOND_STEP_STATUS.md` 的 D11 条目后面追加一行「已修，commit xxx」。

## 3. 硬约束

- 零 `sorry` / `admit` / 新 `axiom`；公理只许 `propext` / `Classical.choice` / `Quot.sound`
- 允许改：`PvsNP/AlgBarrierConditional.lean`、`PvsNP/SecondStepLedger.lean`、`SECOND_STEP_STATUS.md`
- **不许动**：`AlgStatement.lean` 的 `Algebrizing` 定义、`AlgWorldSeparation.lean`、`SavitchCore.lean`、`NondetTM.lean`、`CfgCode.lean`、`MobiusInversion.lean`（别的线在写）
- 每个改过的文件单独 `lake env lean` 过；改完补 `lake build PvsNP.AlgBarrierConditional`（只这一个模块，`SecondStepLedger` 依赖它）
- 单独一次 commit
- 若发现「加 `0 < nbits` 会导致某条定理证不出来」，**不许绕过**（比如把 `hnb` 塞进一个 `have _ := hnb`），照实报告并说明是哪条、为什么

## 4. 汇报格式

1. commit + 改了哪些文件、各几行
2. ⑤ 新守门定理签名
3. 8 条主定理逐条：变强 / 不变 / 变弱
4. 有没有哪条因为加了 `0 < nbits` 反而证不出（有就详细说）
5. 两个 lean 命令的退出码
