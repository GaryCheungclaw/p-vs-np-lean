# CARD L11i · 修布局缺口：`postPush` 带左移一步（不新增相位），并给出对齐后的编码形状

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchPopAlignFix.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchPopAlignFix.lean`｜**25 分钟**
- 背景：L11d 证了缺口（push 后头顶空白 4，popTst 要栈顶 3，4≠3）；L11e 给了 `enc13`。
  本卡把修法落成**候选 A：`postPush` 不再 `stay`，改成 `Dir.left`**（零新相位、零新状态）。

## 只读这几个
- `PvsNP/SavitchDriverBackFix.lean`（`realTM15` / `delta15` / `entry_run15`）
- `PvsNP/SavitchEnc13Shapes.lean`（`enc13` / `enc13_popTst` 形状定理）
- `PvsNP/SavitchPushLayoutGap.lean`（`push_one_layout` / `layout_gap_witness`，缺口证据）

## 任务（130–190 行）

### 1. 候选 A 机器
```lean
/-- 只把 postPush 一臂改成左移：其余逐字 delta15。 -/
def delta15p (q : Fin 108) (g : Alph) : Fin 108 × Alph × Dir :=
  match phOf13 q with
  | .p11 .postPush => (st13 (.p11 (.p10 .popTst)) (carryOf13 q), g, Dir.left)
  | p => delta15 q g

def realTM15p : TM (Fin 108) Alph := { realTM15 with δ := delta15p }
```

### 2. 左移的精确构型（验收 1）
```lean
theorem step_postPush_left (c : SG) (a : Alph) (t r : List Alph) :
    realTM15p.step ⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .popTst)) c, t, a, blankA :: r⟩
theorem step_postPush_left_nil (c : SG) (r : List Alph) :
    realTM15p.step ⟨st13 (.p11 .postPush) c, [], blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .popTst)) c, [], blankA, blankA :: r⟩
```
（`TM.move` 的 `left` 支：右带 = 当前头符 `blankA` :: 原右带。</br>
**这就是差项的来源：左移必然把当前空白推进右带。**）

### 3. 行为修正（验收 2，核心）
```lean
-- 栈非空：popTst 现在读到栈顶（非空白）→ popRd，不再误判空
theorem popAlign_nonempty (c : SG) (a : Alph) (t r : List Alph) (ha : a ≠ blankA) :
    realTM15p.run 2 ⟨st13 (.p11 .postPush) c, a :: t, blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .popRd)) c, t, a, blankA :: r⟩
-- 栈空：仍进 base
theorem popAlign_empty (c : SG) (r : List Alph) :
    realTM15p.run 2 ⟨st13 (.p11 .postPush) c, [], blankA, r⟩ =
      ⟨st13 (.p11 (.p10 .base)) c, [], blankA, blankA :: r⟩
```
`≠` 证据：`base` 状态字 `44 + c` vs `popRd` `20 + c`（**44 ≠ 20**）；修前（realTM15 的 postPush=stay）同一构型 2 步落 base。

### 4. 对齐后的编码形状（验收 3，诚实登记）
`enc13`（L11e）的 `popTst` 口右带是 `scratch.map symOf`；候选 A 的右带必然多一格空白：
```lean
theorem enc13_popTst_shifted (n : ℕ) (c : SG) (a : Alph) (t r : List Alph) :
    -- 左移后的实际右带 = blankA :: r，与 enc13 的 scratch 差一格
    (⟨st13 (.p11 (.p10 .popTst)) c, t, a, blankA :: r⟩ : Cfg (Fin 108) Alph) ≠
      enc13 n ⟨c, .p11 (.p10 .popTst), a :: t, r⟩
theorem right_len_shift (t r : List Alph) :
    (blankA :: r).length = r.length + 1
```
文件头写清：**对齐 = 机器走左移 + `enc13` 的 `popTst` 口定义改成 `blankA :: scratch`**（编码要跟机器一起改；本卡只登记，不改 L11e 文件）。

### 5. 数字
`#eval`：`blankA = 4`、`symOf z1 = 3`、base = 44+c、popRd = 20+c；`4 ≠ 3`、`44 ≠ 20`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchDriverBackFix` + `PvsNP.SavitchEnc13Shapes` + `PvsNP.SavitchPushLayoutGap`
- 不改任何已有文件

## 判据
两条命令 EXIT=0；`popAlign_nonempty`（非空→popRd）真证；`popAlign_empty` 真证；`44 ≠ 20`

## 报告（≤ 10 行）
候选 A 成立吗（首句）｜非空/空两案｜左移带来的右带差项｜`44≠20`｜
commit｜行数｜EXIT｜公理表｜对 enc13 的修改建议
