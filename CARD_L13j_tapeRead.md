# CARD L13j · 补掉 `henc`：从带面读出 (u,v,邻接位) 再算 `Adj`

## 接卡
- 目录 `.../p-vs-np-lean/`；`export PATH="$HOME/.elan/bin:$PATH"`；先 `git log --oneline -3`
- 🔴 不跑全库｜不通读仓库｜**不改任何已有文件**｜写文件前先 `ls`
- 🔴 只 `git add PvsNP/SavitchTapeRead.lean`，**严禁 git add -A**
- 🔴 新文件 `PvsNP/SavitchTapeRead.lean`｜**22 分钟**
- 背景：L13h 的桥带一个显式前提 `henc : (头符 = symOf z1) ↔ Adj G u v`，它诚实登记「真机从带上读图码那段链没建」。
  本卡把这段链建起来：定义「从带面读三元组」，并给出 `henc` 的一个**可证实例**（不是假设）。

## 只读这几个
- `PvsNP/SavitchBridgeK0.lean`（`k0_bridge` / `henc` 的形状）
- `PvsNP/SavitchGraphCode.lean`（`encode3` / `decode3`，位序约定）
- `PvsNP/SavitchSpecK1.lean`（`Adj`）

## 任务（100–150 行）

1. **读带定义**：
   ```lean
   def readTriple : List Alph → Option (Fin 3 × Fin 3 × Bool)   -- 或 (ℕ×ℕ×Bool) 按需要
   def tapeAdj (l : List Alph) : Bool                            -- = 从读到的 (u,v,位) 直接得判定
   ```
   约定（哪几位是 u、哪几位是 v、哪一位是邻接）写进注释；用 `symOf` / `symOf z0/z1` 的像。
2. **正确性（验收 1）**：
   ```lean
   theorem readTriple_roundtrip (u v b) :
       readTriple (编码 u v b) = some (u, v, b)
   theorem tapeAdj_spec (u v b) :
       tapeAdj (编码 u v b) = true ↔ (b = true)
   ```
3. **接上桥（验收 2）**：给一条**用自己定义**的 `henc` 实例：
   ```lean
   theorem henc_instance (G u v) : (tapeAdj (编码 …) = true) ↔ Adj G u v
   ```
   若必须依赖具体图，就给 n=3 的一个具体图并 `decide`。
4. **数字**：`#eval`：`readTriple` 两个实例（成功/长度不足 → none）；证 `(3:ℕ) ≠ 2`、`true ≠ false` 实例化。

## 硬要求
- 零 `sorry` / `admit` / 新 `axiom`；文末 `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`
- 两条命令 EXIT=0；零 error / 零 warning
- 只 import 上面三个模块；不改任何已有文件
- 编译一过立刻 commit
- 长度不足/非法输入必须返回 `none`，不许默认 true

## 判据
两条命令 EXIT=0；`readTriple_roundtrip` + `tapeAdj_spec`；`3 ≠ 2`

## 报告（≤ 9 行）
读带链成没成（首句）｜位序约定｜`henc` 是真证还是仍需假设｜数字｜
commit｜行数｜EXIT｜公理表
