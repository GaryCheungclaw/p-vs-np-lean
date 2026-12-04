# CARD D1 — 深度 ≤3 全门形状 PARITY 无条件下界的收口（三件拼一条）

仓库：`/Users/qwer3/.openclaw/workspace-main/projects/frontier/p-vs-np-lean`
新文件（各自单独编译，均 ≤320 行）：
- `PvsNP/Depth3LowerCNF.lean`（88 行）：CNF3 一般-n 无条件下界 + 紧性
- `PvsNP/Depth3DNFPart.lean`（303 行）：电路 → DNF3 提取 + DNF 半边界
- `PvsNP/Depth3AllGates.lean`（320 行）：CNF 半边 + **主定理** `depth3_all_gates_uncond`
- `PvsNP/Depth3CapstoneSmoke.lean`：非空性检验（n=2 XOR，CNF/DNF 各一）

## 结论（全部零 sorry / 零新 axiom）
1. `cnf3_lower_uncond : 2^(n-1-⌊n/2⌋) ≤ C.length`（CNF3 形、clause 宽 ≤2、算 PARITY_n，n≥2）
2. `depth3_all_gates_uncond : 2^(n-1-⌊n/2⌋) ≤ sizeC c`（任意深度 ≤3、归一化后宽 ≤2 的电路，n≥2）
3. `tight_depth3 : (parity3Gen n).length = 2^(n-1-⌊n/2⌋)` ——与上界 `2^(⌈n/2⌉-1)` 逐 n 相等
4. `#eval` n=2..7：（1,1,1）(2,2,2)（2,2,2）（4,4,4）（4,4,4）（8,8,8）——下界/上界/构造项数全相等
5. 非空性：n=2 的 XOR CNF/DNF 电路 sizeC=4、depthC=2，前提 `by decide` 全过，得 `1 ≤ 4`

## 诚实边界
- 宽度 ≤2 是前提（`widthOK`：归一化后每个「孩子全为文字」的 ∧/∨ 门 ≤2 孩子）；**宽度 >2 未覆盖**。
- 空门退化由 `no_nil_term` / `no_nil_clause` 排除，不是额外假设。
- 宽度前提写在 `normA c` 上（`evalC_norm`/`sizeC_norm` 保求值、保规模）。

## 复现
```
export PATH="$HOME/.elan/bin:$PATH"
for f in Depth3LowerCNF Depth3DNFPart Depth3AllGates Depth3CapstoneSmoke; do
  timeout 250 lake env lean -o .lake/build/lib/lean/PvsNP/$f.olean PvsNP/$f.lean
  # 检查 grep -c "error:" == 0
done
```
