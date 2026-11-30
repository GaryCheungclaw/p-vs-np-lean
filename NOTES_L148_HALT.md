# NOTES_L148_HALT — `step6` 三支「沿途不停机」实数账（回锚 / 重编码 / 引擎相 + 复合胶水）

> 新文件：`PvsNP/UniversalStep6Halt.lean`（507 行，**不改任何已存在 `.lean`**）。
> gate：`lake env lean PvsNP/UniversalStep6Halt.lean` → **EXIT=0**；
> `#print axioms` 全部 `[propext, Classical.choice, Quot.sound]`（**无 `sorryAx`**，零 sorry/admit）。

---

## §1 四条义务的判定（本轮机检）

| 支 | 义务 | 判定 | 落在哪个引理 |
|---|---|---|---|
| **回锚**（`wAnchor`，1 步） | `∀ j < 1, ¬ halted` | ✅ **证成** | `wAnchor_no_halt`（+`wAnchor_not_halted`） |
| **引擎相**（`deltaEngine6`，`7w+3` 步 + 切相 + 补锚） | `∀ j < 7w+5, ¬ ea6.halted` | ✅ **证成**（像带具体起点，无条件） | `stay_no_halt_image`（链条：`deltaEngineTM_state_seven_two` → `deltaEngineTM_no_halt_image` → `deltaEngine6_no_halt_image` → `ea6_sync`） |
| **重编码**（`symRecode`，`12w+4` 步） | `∀ i < 12w+4, ¬ halted` | ✅ **证成** | `symRecode_state_prev`（**倒数一步态 = `(0,11)`**）+ `symRecode_no_halt_image` |
| **移位**（`shiftRightSameFrame` / `asymShift`，`2|bs|+4` 步） | `∀ j < 2|bs|+4, ¬ halted` | ⏳ **未证**；**已交关键一块**：`asymCarry_state_prev_ne`（携带相倒数一步态 = `carryA _ ≠ ⟨8⟩`，见 §6） | — |

胶水（"捏成一条"的那层）也证成了：

* `wire_no_halt`：三段各自的「本段不停」+ 各段落点 ⇒ 复合机 `wire M w` 在前 `k+1+m+1+1` 步**全程不停**。
  证明走 `TM.not_halted_run_le`：取倒数一步（第 `k+1+m+1` 步，态 `Sum.inr wAnchor.start`，非终止），倒推。
* `right_no_halt_of` / `left_no_halt_of`：**`RightNoHalt` / `LeftNoHalt` 化归成两条段义务**
  （移位不停 + 重编码不停）。⇒ 现在缺的只有「移位」那一条。

## §2 各支怎么弄出来的（都是计数，不是新数学）

### 2.1 回锚（1 步）
`wAnchor.start = 0 ≠ accept = reject = 1` ⇒ `j = 0` 那一格非终止，`j < 1` 只剩 `j = 0`。

### 2.2 引擎相（`7w+3` 步）
1. `deltaEngine_run_any_pen`（已有的 `pen`）给第 `7w+1` 步态 `wr q a (3w-1)`；
2. 再走一拍 `step_wr_go` ⇒ **第 `7w+2` 步态 = `wr q a (3w)`**（`deltaEngineTM_state_seven_two`）；
3. `wr ... ≠ haltAccept / haltReject`（`deltaEngineTM_wr_not_halted`）⇒ 第 `7w+2` 步不停
   ⇒ `TM.not_halted_run_le` 给 `j ≤ 7w+2` 全不停；
4. 第 `7w+3` 步态 = `haltAccept`（`deltaEngine_run`），对 `ea6` 而言 `inl haltAccept` **不是**终止态
   （`ea6` 的终止态是 `inr 1` 和 `inl haltReject`）；
5. `ea6_sync`（归纳，`ea6_step_inl` 逐字同步）把 `j ≤ 7w+3` 的态抬成 `inl (引擎态)`；
6. 第 `7w+4` 步 = `ea6_step_accept` ⇒ `inr 0`（非终止）。
⇒ `j < 7w+5` 全不停 = `StayNoHalt U w c₀` 的像带实例（`c₀ = cfgSym f6 (engStart … none)`）。

⚠️ 注意 `deltaEngine6_run`（L101）的右尾是 **`none :: post`**，没有 `b` 参 —— 本文件按它的形状取 `b := none`。

### 2.3 重编码（`12w+4` 步）
照抄 `symRecode_run` 的六段相位链，**截去最后一拍**（`runOne` + `stepRetDone`）：
步数拆 `12w+3 = 5w + (1 + (4w + (1 + (v+1+(w-v-1)) + (1 + 2w))))`（原证明是 `…+ (1 + (2w+1))`），
末段 `walkL11_run` 直接落在 **`(0,11)`**（`symRecode_state_prev`）。
`(0,11) ≠ (0,9) = accept = reject` ⇒ `TM.not_halted_run_le`（`k = 12w+3`）给 `i < 12w+4` 全不停。

## §3 L144 那三条 `Prop` 作为全称命题是**假**的（重要）

`step6_no_halt_concrete` 的三条义务按 L144 的**全称**写法不成立，所以"消假设"必须换形状：

* `StayNoHalt U w c₀` 对**任意** `c₀` 假：取 `c₀.state = (deltaEngine6 U w).reject` ⇒ `j = 0` 即停机。
  ⇒ 本文件交的是**具体（像带）起点**版本 `stay_no_halt_image`，无条件。
* `RightNoHalt w m …` / `LeftNoHalt w m …` 对 `m > 12w+4` 假：重编码实际 `12w+4` 步就接受，
  复合机会提前切进 `wAnchor` 并停机（停机时刻 `≈ k+12w+7 < k+1+m+2`），
  于是 `∀ j < k+1+m+2, ¬ halted` 在尾部破。
  ⇒ 正确的形状是 **`m ≤ 12w+4`**（真实重编码步数）——本文件的 `right_no_halt_of` / `left_no_halt_of`
  把它化成「段义务」，`m` 的正性由调用方按 `m = 12w+4` 取。

## §4 缺口：移位（`2|bs|+4`）——卡在哪、下一步怎么走

**卡点**：`shiftRightSameFrame = mapTM σ σ asymShiftR`、`asymShiftR = asymShift.mirror`，
所以移位不停机可**化归**到 `asymShift` 的不停机（`mapTM`/`mirror` 都保状态、保停机性）。
真正缺的是 `asymShift` 的**倒数一步状态**：它的 `2|bs|+4 = (|bs|+1) + (|bs|+3)`，
最后 `|bs|+3` 步由 `asymBack_run` 负责，而 `asymBack_run` 的尾部又是 `asymCarry_run`
（`cells.length + 2` 步，末步 `step2` 落 `⟨8⟩` = 接受态）。⇒ **倒数一步态 = `carryA x`**
（`carryA x = ⟨2+x⟩ ≤ ⟨7⟩ ≠ ⟨8⟩`，非终止），只要把它写成引理：

```lean
theorem asymCarry_state_prev_ne (v a : Sym6) (cells l₀ X : List Sym6) (ha : a ≠ mkA) (hc : …) :
    ((asymShift).run (cells.length + 1)
      ⟨carryA v, cells ++ (mkA :: l₀), a, X⟩).state ≠ ⟨8, by omega⟩
```
（按 `asymCarry_run` 的归纳：`cells = []` 时 `run 1 = step` 给 `carryA a`，`2+a ≤ 7`；
`cells = c :: …` 时 `run (n+1+1) = run (n+1) (step …)`，`ih` 接力。）

再配 `asymBack` 的倒数一步（`bs = []` 走 `3` 步、`bs = bs'++[z]` 走 `2 + (|bs'|+2)` 步，
倒数一步同样是 `carryA`），最后用 `mapTM_halted` / `mirror` 搬到两条移位机上即可。
——本轮机检额满，这条留作 L149。

## §5 一句话回报

* 四支：**回锚 ✅ / 引擎相 ✅ / 重编码 ✅ / 移位 ⏳（卡在 `asymCarry_run` 的倒数一步态，配方已写死在 §4）**。
* `step6_no_halt_concrete` 的三条假设：**引擎相已完全消掉**（`stay_no_halt_image`，无条件）；
  右/左两支化归到「移位 + 重编码」两条（重编码也已交付），**只剩移位**。
* 另：L144 那三条 `Prop` 的全称形状是**假的**（§3），调用方须用 `m ≤ 12w+4` 与具体起点。


---

## §6 追加（同日第二提交）：移位段的「携带相倒数一步」

**已机检**（`asymCarry_state_prev_ne`，EXIT=0，公理 ⊆ {propext, Classical.choice, Quot.sound}）：

```lean
theorem asymCarry_state_prev_ne (v a : Sym6) (cells l₀ X : List Sym6) (ha : a ≠ mkA)
    (hc : ∀ x ∈ cells, x ≠ mkA) :
    ((asymShift).run (cells.length + 1)
      ⟨carryA v, cells ++ (mkA :: l₀), a, X⟩).state ≠ (⟨8, by omega⟩ : Fin 10)
```
证明照 `asymCarry_run` 的归纳（`cells = []` 时 `run 1 = step` 给 `carryA a`，`carryA v = ⟨2+v⟩ ≤ ⟨7⟩`；
`cells = c :: …` 时 `run (n+1+1) = run (n+1) (step …)`，`ih` 接力），零新数学。

**为什么就差这一块还补不上整条移位**（给 L149 的交接）：

1. `asymShift` 的倒数一步在 `asymBack_run` 的 `cons` 分支里，而那一支的左表是
   `u.tailD [] ++ (mkA :: p0)`（`u = bs'.reverse ++ [b]`）——把 `⟨⟨0⟩, bs.reverse ++ (b :: mkA :: p0), mkB, rest⟩`
   前 2 步（`asymShift_step0_mark` → `asymShift_step1`）后的左表**对齐**到 `u.tailD ++ (mkA :: p0)`
   需要 `headD_tail_cons6` / `tailD_tail_cons6`（`UniversalShiftAsym.lean:213/218`）那套簿记，
   且 `bs' = []` 与 `bs' ≠ []` 两况形状不同（`u.tailD` 在 `bs' = []` 时是 `[b]`）。本轮未走完。
2. 若这一步补上，`asymShift` 的 `2|bs|+3` 态 = `carryA _` ⇒ `TM.not_halted_run_le` 直接给
   `∀ j < 2|bs|+4, ¬ asymShift.halted`。
3. 两条移位机**不需要各自重证**：
   * 左支（`lw6`，起点 `⟨⟨0⟩, mkA :: p0, b, bs ++ (mkB :: rest)⟩`）= `asymShift` 本体，**直接可用**；
   * 右支：`shiftRightSameFrame = mapTM σ σ asymShiftR`，`asymShiftR = asymShift.mirror`，
     而 `asymShift` 的起点 `c := ⟨⟨0⟩, mkA :: p0.map σ, b, bs ++ (mkB :: rest.map σ)⟩` 满足
     `cfgSym σ (mirrorCfg c) = ⟨⟨0⟩, bs ++ (mkA :: rest), b, mkB :: p0⟩`（照 `shiftRightSameFrame_run`
     里 `hin` 的同一计算），停机性走 `halted` 只看状态（`mapTM` 不改 `accept/reject`）+ `TM.mirror_halted`。

⇒ L149 的活：`asymBack_state_prev_ne`（`cons` 分支簿记）→ `asymShift_state_prev_ne` → 两条移位机。
