# L167 · 可停机的 `blockSim` 变体 `blockSimFin`（缺件 B：落地 gadget）

上游：`NOTES_L152_INBRIDGE.md` §4「缺件 B」。本文件是那份清单里**推荐的第 1 条出路**的机器级实现。
代码：`PvsNP/MulVarBlockFin.lean`（306 行，零 sorry / 零 admit，`EXIT=0`）。

## 1. 交付表

| 名称 | 作用 |
|---|---|
| `phStep : Ph → Ph` | 相位推进表（`r0→r1→…→m3→r0`，`halt` 不动） |
| `blockSim_step_ph` | `blockSim` 一步后的相位 = `phStep` 推进一格（**无条件**，停机态也成立） |
| `blockSim_run_ph` | 任意 `j` 步后的相位 = `phStep^[j]` 起点相位 |
| `phStep_11` / `phStep_mul11` | 相位 11 步一循环 |
| `phStep_lt11` / `phStep_r0_dvd` | **相位是 `r0` ⇒ 步数是 11 的倍数** |
| `blockSimFin` | **可停机的块模拟机**（状态类型不变，只多一个落地分支） |
| `blockSimFin_step_agree` | 落地分支不触发时，一步与 `blockSim` 逐字相同 |
| `blockSimFin_guard_ne` | 前 `11*N` 步落地分支**从不触发** |
| `blockSimFin_run_agree` | 前 `11*N` 步 `blockSimFin` 与 `blockSim` **逐字相同** |
| **`blockSimFin_ph_ne`** | **义务 ①**：`j ≤ 11*N` 时相位 `≠ halt` ⇒ `Station.safe` 零前提 |
| **`blockSimFin_exit`** | **义务 ②**：第 `11*N + 1` 步落地 `accept`，带子与 `blockSim` 第 `11*N` 步**逐字相同** |
| **`blockSimFin_station`** | `Station (blockSimFin …) In Out (fun n => 11*N n + 1)` |

`#print axioms` 检查：三条主定理只依赖 `[propext, Classical.choice, Quot.sound]`，**无 `sorryAx`**。

## 2. 机器定义（关键：状态类型不换）

```lean
def blockSimFin (M : TM Q Γ) (e : Γ → Blk4) (dec : Blk4 → Γ) : TM (BState Q Γ) (Option Bool) where
  start := (blockSim M e dec).start
  accept := (blockSim M e dec).accept
  reject := (blockSim M e dec).reject
  blank := none
  inp := fun b => some b
  δ := fun st cell =>
    if st.ph = Ph.r0 ∧ st.q = M.accept then      -- 落地分支：块边界 + 被模拟机已 accept
      ((blockSim M e dec).accept, cell, Dir.stay) -- 写回原格、不动头 ⇒ 带子不动
    else (blockSim M e dec).δ st cell             -- 其余 11 分支逐字复用
```

**为什么不加 `Ph` 的 `fin` 相位**：`Ph` 是 `BState` 的字段类型，加相位就得换状态类型，
`bz` / `st0` / `ofTap_bz` / 整个 `MulVarBlockSim` 的接口全要重做。落地条件
「相位 `r0`（块边界）且 `q = M.accept`」在 `BState` 里**已经可以表达**，所以一台同型机器就够。

**为什么 `Dir.stay` 而不是 `r0` 的正常动作**：正常 `r0` 步会写格 + 右移一格，落地带子就
比 `blockSim` 第 `11*N` 步的带子多偏一格，`Out` 得跟着变形状。落地分支 `Dir.stay`
⇒ 带子**逐字不动**，`Out n` 就是 `bz (padCfg (M.run N) i j)` 的三元组。

**为什么落地点是 `11*N + 1` 而不是 `11*N`**：`r0` 相位出现在块**边界**（第 `11k` 步），
所以「发现被模拟机已 accept」最早只能在第 `11N` 步之后那一步。`Station` 的步数函数
是自由参数，取 `fun n => 11 * N n + 1` 即可。若强行要 `11*N`，就得在 `m3` 分支落地，
那要额外证「`m3` 步时状态里的 `q` 等于 `(M.run (k+1) c).state`」（块内 4 步 `q` 演进），
本文件用 `r0` + `+1` 绕开了这笔开销。

**为什么不用「数补白格」**：`padCfg` 的 `M.blank` 在 Enc10 实例里编码成 `some false`
而不是 `none`，右端补白**不是** `none` 尾巴，检测不到干净的边界；且 `j' + k ≥ N` 只是
不等式，对不上精确的 `11N`。落地条件挂在**被模拟机的停机状态**（`q = M.accept`）上，
是唯一不用计数器的可靠信号。

## 3. 两条义务

**义务 ①**（`blockSimFin_ph_ne`）：`j ≤ 11*N ⇒ 相位 ≠ halt`。
证法：`blockSimFin_run_agree`（前 `11N` 步与 `blockSim` 逐字相同）+ `blockSim_run_ph_ne`。
`run_agree` 的核心是 `blockSimFin_guard_ne`：相位 `r0` ⇒ `j` 是 11 的倍数（`phStep_r0_dvd`）
⇒ `q = (M.run (j/11) c).state`（`blockSim_run_aux`）⇒ 由「此前不停机」得 `q ≠ accept` ⇒ 分支不触发。

**义务 ②**（`blockSimFin_exit`）：`run (11*N+1) = ⟨accept, 落地带子⟩`。
证法：前 `11N` 步相同 ⇒ 第 `11N` 步配置是 `bz (padCfg (M.run N c) i j)`，其
`state.ph = r0`、`state.q = (M.run N c).state = M.accept`（`hacc`）⇒ 落地分支触发 ⇒
`step = move accept … Dir.stay` ⇒ 状态 `accept`、带子不动。

## 4. `Station` 模板（`station_of_blockSim` 的同款，机器换成 `blockSimFin`）

`Station` 的机器参数是结构字段，写死了 `blockSim M e dec`，所以 `station_of_blockSim`
**不能**直接套到 `blockSimFin` 上（它证出来的结论机器不对）。本文件重写了同款三格模板
（`blank_none` / `exit` / `safe` 结构逐字一样），唯一新内容是上面两条相位义务。

```lean
theorem blockSimFin_station (M e dec) (hdec)
    (cIn : ℕ → Cfg Q Γ) (N Out) (iF jF : ℕ → ℕ) (hN) (hstart) (hhalt) (hacc)
    (hland : ∀ n, blockSim.run (11 * N n) (bz (padCfg (cIn n) N N))
               = bz (padCfg (M.run (N n) (cIn n)) (iF n) (jF n)))     -- blockSim_run_full 直接给
    (hout  : ∀ n, PaddedTape (Out n) ⟨(bz … (iF n) (jF n)).left, .head, .right⟩) :
    Station (blockSimFin M e dec) (fun n => tap (bz (padCfg (cIn n) (N n) (N n)))) Out
      (fun n => 11 * N n + 1)
```

前提说明（都是**可满足**的，不是假定理）：

* `hland` = `blockSim_run_full` 的结论，`iF / jF` 由调用方**命名** `blockSim_run_full`
  取到的补白数；
* `hout` 必须针对**同一个** `iF/jF`：`PaddedTape` 要求 `Out.left` 精确等于落地带的左文，
  而不同补白给出不同长度的左文（补白格是 `some false` 不是 `none`），所以补白数必须钉死；
* `safe` **零额外前提**（义务 ①）。

## 5. 与 `NOTES_L152_INBRIDGE.md` §4 的对照

§4 写的两条义务逐字对上：

1. 「前 `11*N` 步相位仍 `≠ halt`」= `blockSimFin_ph_ne` ✅
2. 「第 `11*N` 步落在 `accept`」= `blockSimFin_exit` ✅（步数读了 `11*N + 1`，理由见 §2）

⇒ §4 推荐的出路 1（`blockSimHalt`）**已完成**；`Station` 侧不再需要「不要求 `accept` 的
`SegContract`」（出路 2）。

## 6. 复现

```bash
export PATH="$HOME/.elan/bin:$PATH"
nice -n 10 lake env lean PvsNP/MulVarBlockFin.lean   # EXIT=0
```
