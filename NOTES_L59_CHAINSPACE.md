# L59 · 链侧空间账：`hCsp` 槽（从交接带起跑的 `chainTM` 空间界）

交付文件：`PvsNP/SliceFamilyChainSpace.lean`（EXIT=0，零 sorry，公理只有 `propext/choice/Quot.sound`）。
不改任何已存在 `.lean`；`hPsp` 槽没抢。

---

## §0 结论表

| 槽 | 内容 | 状态 |
|---|---|---|
| `hCsp`（链从交接带跑，每步 `≤ 预算`） | `chainTM_space_padded_entry` + 真 `Bpar` 两条实例 | ✅ **已填**（机器层无剩余前提，见 §3） |
| `hPsp`（前端末端装进预算） | `frontTM (Hof …) CT` 跑完 `frontSteps` 步的空间 | ⬜ **仍缺**（前端线的 `(Hof ▸ CT)` 复合空间；`CT` 站归 CT 线，别抢） |
| `sliceMachineForAll_space` 的 `hCsp` 槽 | `frontChain_space_le_handoff` 直接产出 | ✅ 已填（整链预算 `Bsp0 + Bf`） |

一句话：**链那侧（枚举 + 判定循环）从交接带起跑的空间界，仓库里原本只有「理想入口」版
（`chainTM_space_le_accept*`，从 `encInput` 起）；本文件把「理想入口 → 交接带」的空白差补掉，
`hCsp` 现在可以无条件供给（对真 `Bpar`）。**

---

## §1 式子（为什么能填）

设 `n := |encInput m tab 0^m|`（`entryTape` 那条带子的长度，`tab = l.flatMap CodeBits.unary`）。

1. **理想链界**（已有，本文件只引用）：
   `chainTM_space_le_accept_Bpar_configCount_S`（`HaltBound.lean`）：

   ```
   ∀ i ≤ (m+1) + (Σl + |l|) + 1 + configCount (|l|+23) 3 (n^dT5 + dT5),
       space(chainTM.run i (chainTM.init (encInput m tab 0^m)))  ≤  n^dT5 + dT5
   ```

2. **交接带只差远端空白**：`ChainFront.export` 直接给
   `PaddedTape (entryTape B l (mOf x)) ⟨L, hd, R⟩`。
   抬成格局是 `Padded`（`padded_of_paddedTape`）。

3. **格数差沿 run 不增**（已有 `EnumChain.padded_space_run`）：

   ```
   space(chainTM.run j 交接带)  ≤  space(chainTM.run j 理想入口) + (交接带格数 − 理想入口格数)
   ```

4. **差值白给**：交接带的格数 `= 前端最后一步的格数`（同一块带子），
   而前端空间账 `hPsp : frontSpace ≤ Bf` 恰好管它。于是

   ```
   space(chainTM.run j 交接带)  ≤  (n^dT5 + dT5) + Bf          （j ≤ 上面的 N）
   ```

   这就是 `chainTM_handoff_space_Bpar`。

5. **多项式形状**（喂 T9 / `sliceMachineForAll_space`）：
   `hPsp` 若给成 `frontSpace ≤ n^e`，则由算术 `chain_total_bound`
   （`n^d + d + n^e ≤ n^D + D`，条件 `1 ≤ d,e`、`d+1 ≤ D`、`e+1 ≤ D`）：

   ```
   space(chainTM.run j 交接带)  ≤  n^D + D                    （D ≥ dT5+1 且 D ≥ e+1）
   ```

   这就是 `chainTM_handoff_space_Bpar_pow`。

### 装配（`hCsp` 槽塞进 `frontChain_space_le`）

```
frontChain_space_le_handoff：
  前端 p x 步把 x 送到 entryTape（PaddedTape 级） + 理想链 s 步 ≤ Bsp0 + 前端 hPsp ≤ Bf
  ⇒ 整链 (P.seq chainTM) 跑 p x + 1 + s 步内，每步 space ≤ Bsp0 + Bf
```

它内部就是 `frontChain_space_le`：`hPsp` 槽填 `Bf ≤ Bsp0+Bf`（`omega`），
`hCsp` 槽由 `chainTM_space_padded_entry` 直接产出。

---

## §2 本文件交付（逐条）

| 定理 | 作用 |
|---|---|
| `init_state` | `(M.init x).state = M.start`（`cases x <;> rfl`） |
| `ofTap_entryTape` | `ofTap start (entryTape B l m) = chainTM.init (encInput m tab 0^m)` |
| `padded_of_paddedTape` | 三元组 `PaddedTape` ⇒ 格局 `Padded`（同状态） |
| **`chainTM_space_padded_entry`** | 核心：理想 `≤ Bsp` + 交接带 `Padded` ⇒ 交接带 `≤ Bsp + 交接带格数` |
| `chainTM_handoff_space_Bpar` | 真 `Bpar`、理想预算 `n^dT5+dT5`、交接带格数 `≤ Bf` ⇒ `≤ n^dT5+dT5+Bf` |
| `chain_total_bound` | 算术 `n^d + d + n^e ≤ n^D + D`（`n=0,1` 靠 `D`；`n≥2` 靠 `2·n^max ≤ n^max+1`） |
| `chainTM_handoff_space_Bpar_pow` | `hCsp` 的多项式形状：`≤ n^D + D` |
| `frontChain_space_le_handoff` | `hCsp` 槽装配进 `frontChain_space_le`（整链 `≤ Bsp0+Bf`） |

---

## §3 两个槽各缺什么（精确）

### `hCsp` —— **已填**（本文件），剩余「零机器层前提」

- 链侧对真 `Bpar` 的 `hCsp` 已无条件成立：`chainTM_handoff_space_Bpar_pow` 的全部前提是
  ①`PaddedTape (entryTape Bpar l m) ⟨L,hd,R⟩`（前端线供给，`ChainFront.export` 就是它）、
  ②`L.length+1+R.length ≤ n^e`（前端空间账 `hPsp` 的下半截）。
  不再缺任何「链自己」的机器事实。
- ⚠️ 口径提醒：`s`（链跑多少步）要取 §1 那条 `N = (m+1)+(Σl+|l|)+1+configCount(|l|+23) 3 (n^dT5+dT5)`，
  不是随便的 `s`；`frontChain_space_le_handoff` 里 `hideal` 的 `s` 必须与被证的整链步数一致。

### `hPsp` —— **仍缺**（前端线 / CT 线，本文件不碰）

- 要的是 `(frontTM (Hof (coeffsOf q)) CT).run (frontSteps …) (init x)` 的 `space ≤ 预算`。
- 它 = `Hof` 站空间 ▸ `CT` 站空间的 `seq` 复合（`SliceFamilyFrontSpace2.seq_space_of_parts`
  认 `ofTap` 起步的前端各站）——**前半 `Hof` 有 `HTM_space_le`，后半 `CT` 站归 CT 那条线**。
- 一旦 `hPsp` 给成 `≤ x.length^e`，把 `D` 取成 `max (dT5+1) (e+1)` 即可用
  `chainTM_handoff_space_Bpar_pow` 把 `hCsp` 抬成同一个 `n^D + D` 形状，
  再喂 `sliceMachineForAll_space`（`e+2 ≤ D'` 那条算术它会自己收）。

---

## §4 复现

```
export PATH="$HOME/.elan/bin:$PATH"
lake env lean PvsNP/SliceFamilyChainSpace.lean   # EXIT=0
```
