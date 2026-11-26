# T9Loop11 — 收口机 closeFixTM

## 1. 差异表（backOut 出口 vs oneStepIn 入口，逐字）
`#eval`（W=5, A=[], a=3, k=1, m=2, q=1）实测：两条带长度 24 = 24，差异 **4 位**（0 基）：
| 位 | 出口 | 入口 | 内容 |
|---|---|---|---|
| 7, 8 | `encCellW W k` | `encCellW W m` | 镜像格装的是源值 k，要当前状态 m |
| 14 | 格块倒数第二格旗标 `z` | `x` | `(a,true)` 头格 → `(a,false)` 普通格 |
| 17 | 格块末格旗标 `x` | `z` | `(k,true)` 头格 → `(k,false)` 普通格 |
第一处不同在 idx 7（镜像格）。W=6, A=[(1,false)], a=4, k=m=1 时镜像格一致，只剩 2 位（idx 23、26，共 34 位）。
入口参数取 `q'=m, m'=m, k'=k, A'=A, a'=a, v'=k`。

## 2. closeFixTM
`state : ℕ` = 剩余步数，`accept = reject = 0`，8 段直线调度（区间判定，全加法无减法）：
1. 右走 W+1（`M ++ [s]`），保持
2. 右走 W，用 `encCellW W m` 覆写镜像格 ← 修差异 1
3. 右走 |BLK| = (|A|+2)W，保持
4. 左走 W-k-1，保持（跨镜像格上半）
5. 左走 1，写 `z`（x→z） ← 修差异 2/3 之一
6. 左走 W+k-a-1，保持
7. 左走 1，写 `x`（z→x） ← 修另半个旗标
8. 左走 |BLK|+a+1，保持（走回配置头）

总步数 `cfT = 8W + 2|A|W + 2`；改 2 格（镜像格 + 末格旗标对）。

## 3. 单段引理状态
- `cf_runR` / `cf_runL_keep`（通用走带）+ `cf_step1..8` 全绿
- **P1–P7 全绿**（已 commit）：右走覆写镜像格、走过格块、左走跨镜像格、两个单步翻旗标、左走跨格块
- **P8**（走回配置头，|BLK|+a+1 步）证明到最后一步列表重排：只差
  `replicate a o ++ (o :: X) = o :: (replicate a o ++ X)`（`replicate_cons_shift` / `cons_replicate_shift`）
- 八段 `run_add` 主链 + `oneStepIn` 逐字比对：已写，未跑绿

## 4. 两处结构性注意
- 出口带里 A 块在**右侧**区是 `encCellsW W A`（正向，见 `hrt8`）；若某处写 `.reverse` 就是错的
- `closeFixTM` 状态类型是 `ℕ`，`oneStepIn` 属于 `TM Qone`；两者**不能**直接 `▸` 复合，
  逐字相等只能在 `left/head/right` 三字段上陈述（本文件就是这么写的）
