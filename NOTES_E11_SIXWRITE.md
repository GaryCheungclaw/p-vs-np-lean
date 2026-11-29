# E11 · sixWrite 收尾 + 重铺机

本棒只做「能赢的部分」：把 E10 交的两个缺口补掉一个半。

## 0. 一句话结论

* **`writeBackClean_noHalt`** ✅ 绿（§1）→ **`sixWrite_run`** ✅ 绿（§2，整趟逐字，步数显式）。
  「六段 ▸ writeBackClean」现在是一条**真能跑完的链**，只剩入口那 `2W` 个符号的几何（§3 给了补它的最小机）。
* **`reemitTM`** ✅ 绿（§3）：原地把 `2W` 格改写成 `tail ++ [s,o] ++ tail`，`2W` 步到接受态、
  `2W+1` 步口径同样、状态 = 位置（**无计数器**），带 `reemit_run` / `reemit_noHalt` / W=4 的 `decide` 小例。
* 文件：`PvsNP/SixWrite.lean`（新，240 行）。**没改任何已存在的 `.lean`。**

## 1. `writeBackClean_noHalt`

```lean
theorem writeBackClean_noHalt (W k : ℕ) (hW : k + 2 ≤ W - 1) (L R : List ΓL) :
    ∀ i < writeBackSteps W k + 1 + (W + 2), …state ≠ accept ∧ …state ≠ reject
```

结构就是 `writeBackClean = writeBack.seq cleanUp` 的三段：

| 步数段 | 用谁 | 状态形 |
|---|---|---|
| `i ≤ writeBackSteps` | `TM.seq_run_inl_from` + E9 `writeBack_noHalt` | `Sum.inl _`（`inl_ne_inr` 直接杀） |
| 交接那一步 | `writeBack_run` + `TM.seq_step_accept` | `Sum.inl writeBack.accept` |
| `writeBackSteps+1+j`（`j < W+2`） | `EnumLoop.seq_run_inr_any`（**无条件**）+ `copyClean_noHalt` | `Sum.inr (cleanUp.run j …).state` |

坑（下一棒别再踩）：目标里的 `cleanUp.start` / `cleanUp.accept` / `cleanUp.reject` 是 **def 投影**，
`Sum.inr.inj` 和对 `copyClean_noHalt` 的 `exact` 都要先
`rw [show cleanUp.start = (0:Fin 4) from rfl, …]`（`rfl` 能过：`cleanUp` 是结构字面），
外加 `(W-1)-(k+1) = W-k-2`（omega）。最后 `simp only [TM.seq]` 把 `Sum.inr cleanUp.accept` 露出来。

## 2. `sixWrite_run`（整趟逐字）

```lean
theorem sixWrite_run … (hmb3 : mb + 3 ≤ W) … :
  (sixWrite W mb mn kb kn nA a).run
      (bridgeSteps W nA kn + 1 + (writeBackSteps W mb + 1 + (W + 2)))
      ⟨Sum.inl (Sum.inl 0), s :: (w^(W-1) ++ x :: s :: L₀), o, brInRight …⟩
    = ⟨Sum.inr (Sum.inr 2), o^(mb+1) ++ (s :: L₀), z,
        w^(W-mb-2) ++ z^(mb+3) ++ (w^(W-mb-2) ++ ([s] ++ encCellW W mn ++ 六段余下 ++ (y :: R6s)))⟩
```

* **多一格前提 `hmb3 : mb + 3 ≤ W`**：`writeBack` 的槽是 `W-1` 宽，比格子（`W`）多要一格
  （`writeBackClean_run'` 的 `hW : k+2 ≤ W-1`）。这是真约束，不是笔误。
* 三段：`brP1` 跑 `bridgeSteps`（`brP1_run` 的两半）→ 1 步交接（`TM.seq_step_accept`）→
  `writeBackClean_run'`（E9 的无条件版）跑 `writeBackSteps + 1 + (W+2)`。
* 出口右文 = `writeBackClean_run'` 的 `w^(W-k-2) ++ z^(k+3) ++ R`，其中 `R` 就是六段出口右文
  去掉 `o^mb ++ z ::` 前缀后的尾巴（`[s] ++ encCellW W mn ++ …` 那段）。这正是 §3 要「重铺」的目标形。
* 坑：`sixWrite` 是 def → 证明里先 `simp only [sixWrite]`；`A ▸ B |>.run` 解析会把 `|>` 吃到参数里，
  一律写 `((…).seq writeBackClean).run`；入口状态在复合机里是 `Sum.inl (Sum.inl 0)`（双层）。
* `hacc`（`(brP1.run t c).state = brP1.accept`）：`rw [hmain', brP1_accept]` 后 **`rfl` 就过**
  （`leftBy K` 的 accept 是 `⟨K, by omega⟩`，和 `brP1_run` 出口那个 `⟨backLen …⟩` 定义相等）。

## 3. 重铺机 `reemitTM`（补断点 1 的最小件）

断点（E10 §3）：六段入口右文要 `(encCellW W mb).tail ++ s :: o :: ((encCellW W mb).tail ++ 尾巴)`，
而 `readHdr` 出口右文是 `(encCellW W v).tail ++ encCellsW W t` —— 差的就是「把那 `2W` 格重铺一遍」。

```lean
def reemitStr (W mb : ℕ) : List ΓL := (encCellW W mb).tail ++ [s, o] ++ (encCellW W mb).tail
def reemitTM  (W mb : ℕ) : TM (Fin (2*W + 2)) ΓL := fillW (2*W) (reemitStr W mb)
```

* `reemitStr` 长 `(W-1) + 2 + (W-1) = 2W`（`reemitStr_length`）。
* 就是 `fillW`：**状态 = 已写格数**，所以没有任何计数器；`2W` 步走到接受态，`2W+1` 步时
  已 halt（`step_of_halted` 原地）。
* `reemit_run`（逐字，`tail'.length + 1 = 2W` 时）：
  `run (2W) ⟨0, L, a, tail' ++ b :: R⟩ = ⟨⟨2W,_⟩, (reemitStr W mb).reverse ++ L, b, R⟩`
  —— 写过的 `2W` 格在左文里以 `.reverse` 出现，头落在第 `2W+1` 格（符号 `b`）。
* `reemit_noHalt`：`∀ i < 2W` 不撞两出口（**注意严格 `< 2W`**：第 `2W` 步就是 accept）。
* W=4, mb=1：`reemitStr 4 1 = [o,z,w,s,o,o,z,w]`，8 步写完，`decide` 过。

## 4. 整条 `readHdr ▸ reemit ▸ 六段 ▸ sixWrite` 的精确接法（没写完的那半）

已知（E10 + 本文件）：

1. `readHdr` 出口：左 `s :: (encCellW W q).tail.reverse ++ o :: s :: L`，
   右 `(encCellW W v).tail ++ encCellsW W t`，头在右文首格。**接缝 A**：把右文头 `2W` 格交给
   `reemitTM W mb`（`tail' := (encCellW W v).tail ++ encCellsW W t` 取前 `2W-1` 格，`b` = 第 `2W` 格），
   跑 `2W` 步 → 右文变成 `(reemitStr W mb) ++ (剩下)`，头跳到原第 `2W+1` 格。
   * 这需要 `readHdr` 出口右文长度 ≥ `2W`，即 `(W-1) + W|t| ≥ 2W`，也就是 `|t| ≥ 2`
     （t 是格子区，通常非空）。**这一格几何要显式立一条引理**：`(W-1)+W·|t| ≥ 2W ↔ |t| ≥ 2`。
   * 重铺之后右文 = `o^mb ++ z :: (w^(W-mb-2) ++ ([s] ++ o :: ((encCellW W mb).tail ++ 剩下)))`
     —— 正好是六段入口要的 `tail ++ s :: o :: (tail ++ 余下)` 形（`encCellW_tail_eq` 一次改写）。
2. 六段入口左文要 `s :: (w^(W-1) ++ x :: s :: L₀)`（槽），而 `readHdr` 出口左文是
   `s :: (encCellW W q).tail.reverse ++ o :: s :: L` —— **断点 2（E10 已证死）**：
   `(encCellW W q).tail.reverse = w^(W-q-2) ++ z :: o^q`，位置 `W-q-2 < W-1` 上是 `z` 不是 `w`。
   ⇒ 所以整条链**还差一次左文重铺**（对称的一台 `fillL` 机型：把 `w^(W-1) ++ x` 写回左文那 `W` 格），
   或者按 E10 §5 的「把 readHdr 停点改成锚 `s` 左边一格」另开新机。
3. 只要这两台重铺机（右 `fillW` / 左 `fillL`）都接上，`readHdr ▸ reemit ▸ 六段 ▸ sixWrite` 的
   `run` 就是三段 `run_add` + 一次 `seq_step_accept` 的机械活，步数 = `readHdrSteps + 2W + bridgeSteps
   + 1 + (writeBackSteps + 1 + (W+2))`。

## 5. 文件里的名字

| 名字 | 说明 |
|---|---|
| `writeBackClean_noHalt` | `writeBackSteps + 1 + (W+2)` 步不撞出口 |
| `sixWrite_run` | 六段 ▸ writeBackClean 整趟逐字（多一格前提 `mb+3 ≤ W`） |
| `reemitStr` / `reemitTM` | 重铺机的字面 / 机形（`fillW (2W)`） |
| `reemitStr_length` | `2W` |
| `reemit_run` | `2W` 步逐字 |
| `reemit_run_succ` | `2W+1` 步同结果（halted 静止） |
| `reemit_noHalt` | `i < 2W` 不撞出口 |

## 6. 坑（省下一棒时间）

* `rw [h]` 在 `.state` / `.left` 投影里匹配不上被 `simp only [sixWrite]` 摊开后的结构字面 →
  直接用 `rfl` 收（投影 + 字面是定义相等）。
* `Sum.inr.inj h` 只在 h 的两边**句法**都是 `Sum.inr _` 且尾项句法相同才过；
  差一个 `cleanUp.start`/`0` 就先 `rw [show … from rfl]` 把 def 投影换掉。
* `simp only [List.append_assoc]` 不会把 `z :: (a ++ b)` 和 `(z :: a) ++ b` 归一 → 补
  `List.cons_append`；`W-(mb+2)` vs `W-mb-2` 要显式 `show … from by omega`。
* `List.length [s, o]` 用 `simp only` 不降（`length_singleton` 不适用）→ 用 `List.length_cons` /
  直接 `simp`。

## 7. 公理 / 判据

```
writeBackClean_noHalt : [propext, Classical.choice, Quot.sound]
sixWrite_run          : [propext, Classical.choice, Quot.sound]
reemit_run            : [propext, Classical.choice, Quot.sound]
reemit_noHalt         : [propext, Quot.sound]
```

零 sorry、零 admit。只跑了 `lake env lean PvsNP/SixWrite.lean`（`BridgeWhole.olean` 是补建的，
用 `lean -o .lake/build/lib/lean/PvsNP/BridgeWhole.olean`）。
