# L166 · 移位段沿途不停机（`step6` 不停机链最后一格）

**新文件 `PvsNP/UniversalShiftHalt.lean`（零 sorry / 零假定理，EXIT=0，公理 ⊆ {propext, Classical.choice, Quot.sound}）。**
不改任何已存在 `.lean`。

## 干了什么

L148（`NOTES_L148_HALT.md` §6）留的最后一格：`asymBack_run` 的 `cons` 分支簿记 ⇒ 移位段
「倒数一步态 = `carryA _`（非终止）」。这一格已补上，并顺势把**整条移位段**的不停机证完。

### 交付清单（均在 `PvsNP.UnivShiftHalt`）

| 定理 | 内容 |
|---|---|
| `asymCarry_prev_carryA` | 携带相跑 `\|cells\|+1` 步后态**仍是 `carryA _`**（L148 的 `asymCarry_state_prev_ne` 的形态加强版：给出 `carryA` 形 ⇒ `≠ accept`、`≠ reject` 全免费） |
| `asymBack_cons_penult_not_halted` | **§6 交接的那一格**：`asymBack_run` 的 `cons` 分支第 `\|bs'\|+3` 步（总步数的倒数一拍）不停机。簿记照抄 `asymBack_run`（`u = bs'.reverse ++ [b]`、`hcfg`/`htail`/`hhead`/`s1`/`s2`/`hlenu`），把 `asymCarry_run` 换成截一拍的形态版 |
| `asymBack_no_halt` | 回搬段 `\|bs\|+3` 步全程不停（`bs = []` 两拍显式；`cons` 走上一行 + `TM.not_halted_run_le`） |
| `asymScan_no_halt` | 右扫段 `\|bs\|+1` 步全程不停（落态 `⟨0⟩`） |
| **`asymShift_no_halt`** | **★ 左支移位 `2\|bs\|+4` 步全程不停（无条件）**：`j ≤ \|bs\|+1` 走扫描、其余 `run_add` 拆到回搬段 |
| **`shiftRF_no_halt`** | **★ 右支 `shiftRightSameFrame` 全程不停（无条件）**：`mapTM`/`cfgSym σ` 不动 `halted` 的状态判据，镜像走 `TM.mirror_halted` 转回左支 |
| `left_no_halt_uncond` | `LeftNoHalt w m b bs rest p0`：`left_no_halt_of` 的 `hnh1`（移位不停）**已消掉**，只剩重编码三条 |
| `right_no_halt_uncond` | 同右支 |

## 关键点（给下一位）

1. **`concat` 不是 `++ [z]` 的定义相等**：`obtain ⟨bs', z, rfl⟩ := List.eq_nil_or_concat bs`
   之后目标是 `bs'.concat z`，得先 `rw [List.concat_eq_append]`（否则 `hnh` 的 cfg 对不上）。
2. **`[]` 的 `reverse`/`append` 是定义相等的**：`( [] ).reverse ++ l` 直接 `show` 成 `l` 即可，
   多写 `simp only [List.reverse_nil, List.nil_append]` 反而报 “simp made no progress”。
3. **`TM.mirror_run` 要给显式配置**：`TM.mirror_run M j <cfg>`，传 `_` 时 Lean 要把
   `mirrorCfg ?m` 与字面配置反演，会失败；显式写 `⟨...⟩` 即可。
4. 右支传递链：`shiftRF.halted (cfgSym σ X) ↔ asymShiftR.halted X`（defeq，直接 `:= hh`）
   → `mirror_run` 换掉 `X` → `asymShift.halted (asymShift.run j c₀)`，再用左支结论打枪。

## 现在的状态（`step6_no_halt_concrete` 的假设）

`step6_no_halt_concrete` 要 `hstay` / `hright` / `hleft`：

* `hstay`：L148 已无条件给出（`stay_no_halt_image`）。
* `hright` / `hleft`：**移位段那一条已消**（本文件 `left_no_halt_uncond` / `right_no_halt_uncond`），
  只剩重编码段自己的三个参数 `hrec : symRecode.run m … = c₂`、`hnh2`、`hacc2`。
  这三条在 `UniversalStep6Halt.lean` 已有对应实体（`symRecode_run` + `symRecode_no_halt_image`
  + `symRecode_state_prev`），把它们按 `hfit/hw/hav` 实例化即可（装配层的事，非本格）。

**结论：移位段沿途不停机已成；`RightNoHalt`/`LeftNoHalt` 的移位假设已清空（清零假设里少一条）。**
