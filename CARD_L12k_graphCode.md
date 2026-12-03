# CARD L12k · 输入编码（一）：图 ↔ 比特串的解析与往返（n ≤ 3 机检）

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchGraphCode.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchGraphCode.lean`｜**22 分钟**
- 背景：规格层总定理（L12j）已把「递归判定 = 可达性」钉住。剩下的一环是**输入**：
  机器吃的是比特串，规格层吃的是图。本卡定义解析/编码并机检往返（从小 n 开始，不贪大）。

## 只读这几个
- `PvsNP/SavitchSpecK1.lean`（`Adj` 的类型约定 `Fin n → List (Fin n)`）
- `PvsNP/SavitchSpecGeneral.lean`（只是 `#check`，确认 `reachZ` 签名）

## 任务（120–170 行）

1. **数据包**：
   ```lean
   structure GraphData where
     n : ℕ
     adj : Fin n → List (Fin n)
   ```
2. **编码/解码（固定 n，n ≤ 3 用好算的形式）**：
   ```lean
   def encode3 (g : Fin 3 → List (Fin 3)) : List Bool   -- n=3 时 3 + 9 = 12 位
   def decode3 (bs : List Bool) : Option (Fin 3 → List (Fin 3))
   theorem decode3_encode3 (g) : decode3 (encode3 g) = some g
   theorem decode3_wrong_len (bs) : bs.length ≠ 12 → decode3 bs = none
   ```
   （位序自定，写进注释；`decide` 能过的优先 `decide`。）
3. **一般 n 的长度公式（验收 1）**：
   ```lean
   def codeLen (n : ℕ) : ℕ := n + n * n
   theorem codeLen_three : codeLen 3 = 12
   ```
4. **与可达性接口（验收 2）**：给一条把解码与 `reachZ` 串起来的例子定理：
   ```lean
   theorem decode3_triangle_reach :
       -- 三角形编码解出来，reachZ 1 0 2 = true
   ```
   （具体图在文件里构造，`#eval` 打编码串。）
5. **数字**：`#eval`：`codeLen 1 = 2`、`codeLen 2 = 6`、`codeLen 3 = 12`；
   证 `(12:ℕ) ≠ 6`、`(2:ℕ) ≠ 1`。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import `PvsNP.SavitchSpecGeneral` + `PvsNP.SavitchSpecK1`
- 不改任何已有文件；位序说明写进文件头

## 判据
两条命令 EXIT=0；`decode3_encode3` 真证；`codeLen 3 = 12`；`12 ≠ 6`

## 报告（≤ 9 行）
往返成没成（首句）｜位序｜长度公式三值｜三角形接口｜数字｜
commit｜行数｜EXIT｜公理表
