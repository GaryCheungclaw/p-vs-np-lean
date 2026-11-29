# E6 · `bridge` 变一台定机（`BridgeDet`）交接卡（2026-11-29，接 `d839fc1`）

## 0. 一句话状态

- **定机成立了**：`bridgeDet := oneStep.seq bridge : TM (Qone ⊕ Qbr) ΓL` ——
  两台机的状态空间本来就是**闭的**（`Qone = QstepA ⊕ Qrest`、`Qbr = ((Fin 3⊕Fin 3)⊕Fin 3)⊕Fin 3`，
  都**不含** `W / mb / mn / kb / kn / nA`），所以「参数族」其实只是**定理假设**里的带形，
  机器本身一台就够。`bridgeDet_run` + `bridgeDet_safe` 已给（逐字口径）。
- **查表机**：`decodeCell`（数开头 `o`，格值 = 数 − 1）+ `readHdr = navR`（真机，`W+1` 步
  从状态槽扫到格子区第一格）；`next_hdr_m / next_hdr_a / next_hdr_k` 证明
  **出口带子上解出来的就是下一趟的参数**（参数由带子提供，不由外部给）。
- **迭代不变量**：`invA_len`（`|Aof i| = |A₀| + i`）、`invA_run`（值界逐趟保持）、
  `invA_cells`（`|encCellsW W (Aof i)| = W * (|A₀| + i)`，**显式界**）、
  `grow_pres / grow_len_nA`（一趟之内 `hA` / `hAn` 的传递，新格靠 `a + 2 = W`）。
- 零 sorry / 零 admit；只用了既有引理，无新公理。文件 313 行，只新增本文件，**没改任何已有 `.lean`**。

编译：`export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeDet.lean` → 0 error。

## 1. 定机为什么本来是定的（关键发现）

E5 §6 说「`bridgeFull` 是参数族，`LoopSpec.STEP` 要一台定机」。真正查下来：

| 机 | 状态空间 | 依赖参数？ |
|---|---|---|
| `StepB.oneStep`（`StepOneStep.lean:631`） | `Qone = QstepA ⊕ Qrest`（全 `Fin _` 嵌套） | ❌ |
| `StepBridge.bridge`（`StepBridge.lean:1096`） | `Qbr = ((Fin 3⊕Fin 3)⊕Fin 3)⊕Fin 3` | ❌ |
| `BridgeFull.bridgeTM`（E5 物理六段） | `Qbr W kn nA = Fin (kn+3+2) ⊕ Fin (backLen W nA kn + 2)` | ✅ **是**（计数器编码在状态里） |

所以：「参数族」这个限制只属于 **E5 的物理六段版**（`rightBy K` / `leftBy K` 的 `K` 进了状态类型）；
E2/E4 那条 `oneStep ▸ bridge` 路线**天生就是定机**。本文件把这件事写成定理：
`bridgeDet` 的定义里一个参数都没有（`bridgeDet_noParams : bridgeDet = oneStep.seq bridge`，rfl），
参数只出现在 `bridgeDet_run` 的假设（带形）里。

## 2. 查表：`(mn, kn)` 从带子上读回来

- 格编码 `encCellW W v = o^(v+1) z w^(W-(v+2))`；`decodeCell` 数开头连续 `o` 的个数。
  - `decodeCell_encCellW / decodeCell_encHeadW : decodeCell = v + 1`（头格/普通格）；
  - `decode_first_cell : decodeCell (encCellsW W ((m,false)::A)) = m + 1` → **`mn = 减一`**；
  - `decode_tSeg : decodeCell (o^(k+1) ++ z :: R) = k + 1` → **`kn` 从残留段读**。
- **`readHdr_run`（真机）**：`navR.run (W+1)` 从 `⟨0, s::L, o, (encCellW W q).tail ++ s :: 格子区⟩`
  走到 `⟨1, s :: ((状态槽 tail).reverse ++ o :: s :: L), o, 格子区尾巴⟩` ——
  即**只凭带子**定位到「格子区第一格」，步数 `W+1`（`readHdr_steps`）。这就是查表机的那一段。

## 3. 不变量（`A` 每趟长一格）

`Aof A a i`：第 `i` 趟的 `A`（`Aof (i+1) = Aof i ++ [(a i, false)]`，即 E5 的 `A'` 口径）。

| 引理 | 内容 |
|---|---|
| `invA_len` | `(Aof A a i).length = A.length + i` ← **`|A| = |A₀| + i`** |
| `invA_run` | `∀ i, ∀ p ∈ Aof i, p.2 = false ∧ p.1 + 2 ≤ W`（初值 `hA` + `∀ i, a i + 2 ≤ W`） |
| `invA_cells` | `(encCellsW W (Aof i)).length = W * (A.length + i)` ← **显式界** |
| `grow_pres` | 一趟之内 `hA` 传下去（新格 `(a,false)` 用 `ha : a + 2 ≤ W`） |
| `grow_len_nA` | 一趟之内 `hAn` 传下去（`nA + 1`） |

`decide` 小例：`Aof [] (·↦3) 0/1` 长度 0/1、`Aof [(1,false)] 3` 长度 4、
`encCellsW 4 (Aof [] 1 3)` 长度 12、`decodeCell (encCellW 4 2) = 3`、`readHdr` 步数 5。

## 4. 还剩什么（下一棒）

1. **数值写回**：本棒只做了「读」（decode）+「定位」（readHdr），**没有**「把读到的值
   原地写进状态槽」。要做的话，`StepCopy2.copyRun_run` 就是现成的 unary 复制原语
   （`copyRun.run ((k+1)*(2*pad+8)+(pad+2*k+8))` 把 `o^(k+1)` 复制出去），接一段 `navL` 到
   状态槽即可。**这是把 §2 从「读得出」升级成「机内自解参数」的最后一块。**
2. **两条路线的口径差**（务必看）：
   - E2/E4 路线（本文件 `bridgeDet_run`）：闭状态空间，但**下一趟入口 `oneStepIn W m m k a k A`**
     —— `m` 不前进、`A` 不长。也就是说这条路**没有** `|A| = i` 的累进。
   - E5 路线（`bridgeFull`）：`A' = A ++ [(a,false)]`、`m' = mn`、`k' = kn`（累进），
     但状态空间带 `kn / nA`。
   要把两者合起来：要么把 E5 六段改成**符号驱动**（`navR`/`navL` 版，状态闭），
   要么把计数器放到**带子上**。这一步没做（属于「重证六段」，超本棒范围）。
3. `LoopSpec` 实例化（`b` 步 + `test_halt`）—— 要等第 1/2 条定了才有意义。

## 5. 验证命令（照旧）

```bash
export PATH="$HOME/.elan/bin:$PATH" && lake env lean PvsNP/BridgeDet.lean
```
零 sorry / 零 admit；只 `propext` / `Quot.sound` / `Classical.choice`（经既有引理）。
