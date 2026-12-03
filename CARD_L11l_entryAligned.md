# CARD L11l · 端到端（一）：`realTM15p` 入口直通 `popRd`（非空）/ `base`（空）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchEntryAligned.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchEntryAligned.lean`｜**30 分钟**
- 背景：L11a 给了 `realTM14` 入口闭式；L11f 修 back（`realTM15`）；L11i 修布局（`realTM15p`：postPush 左移）。
  本卡在 `realTM15p` 上把入口走完：**非空输入 → popRd，空输入 → base**。

## 只读这几个
- `PvsNP/SavitchPopAlignFix.lean`（`realTM15p` / `delta15p` / `popAlign_nonempty` / `popAlign_empty`）
- `PvsNP/SavitchDriverEntry.lean`（`consume_run` / `entry_run` 的证法结构，**照抄思路**）
- `PvsNP/SavitchDriverBackFix.lean`（`entry_run15` / `realTM15`）

## 任务（180–260 行）

1. **前 `2|x|+4` 步与 realTM15 一致**：
   `theorem delta15p_eq_delta15_off_postPush (q : Fin 108) (g : Alph)
      (hq : phOf13 q ≠ .p11 .postPush) : delta15p q g = delta15 q g`
   由此把 `entry_run15` 的前缀搬过来：
   `theorem entry_prefix (x : List Bool) : realTM15p.run (2 * x.length + 4) (init x) = realTM15.run (2 * x.length + 4) (init x)`
   （提示：`TM.run` 归纳 + 每步只在非 postPush 相位；推进到 t=2|x|+4 时相位是 `.p11 .postPush`，之前都不是。若搬不动，就照 L11a 结构对 `realTM15p` 重证 consume，报告里说明。）
2. **非空终点（验收 1）**：
   ```lean
   theorem entry_popRd (b : Bool) (bs : List Bool) :
       realTM15p.run (2 * (b :: bs).length + 6) (realTM15p.init (b :: bs)) =
         ⟨st13 (.p11 (.p10 .popRd)) (lastSym ((b :: bs).map realTM15p.inp)),
          ((b :: bs).map realTM15p.inp).reverse.tail,
          headSym ((b :: bs).map realTM15p.inp).reverse,
          [blankA]⟩
   ```
   （`lastSym` 用 `SavitchDriverEntry.lastSym`；若 `tail/headSym` 形态不好写，改写成 `((b :: bs).map inp).reverse = a :: t` 的变量形式，报告说明。）
3. **空输入终点（验收 2）**：
   ```lean
   theorem entry_empty_base :
       realTM15p.run 6 (realTM15p.init []) =
         ⟨st13 (.p11 (.p10 .base)) SG.bl, [], blankA, [blankA]⟩
   ```
   （5 步到 popTst 后 1 步进 base；数字对不上以实测为准。）
4. **数字（必须有 `≠`）**：
   - `x=[true]`：**8 步**到 popRd，state.val = **23**（20+3）；`x=[]`：6 步到 base，val = 44
   - `popTst=64`、`popRd=20`、`base=44`；证 `64 ≠ 20`、`44 ≠ 20`
   - 右带恒为 `[blankA]`（长度 1 ≠ 0）

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchPopAlignFix` + `PvsNP.SavitchDriverEntry` + `PvsNP.SavitchDriverBackFix`
- 不改任何已有文件
- 闭式证不动就降级为具体 0/1/2 符号三案 + 诚实标注，禁止假定理

## 判据
两条命令 EXIT=0；`entry_popRd` 与 `entry_empty_base` 真证；`64 ≠ 20`

## 报告（≤ 10 行）
非空→popRd 成没成（首句）｜空→base 成没成｜前缀搬运法还是重证｜数字 8/6、23/44｜
commit｜行数｜EXIT｜公理表｜降级与否
