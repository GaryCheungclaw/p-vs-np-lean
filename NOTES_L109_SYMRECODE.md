# L109 · `sym` 字段重编码机（S5/S7 缺件）—— 机检记录

**文件**：`PvsNP/UniversalSymRecode.lean`（新文件，514 行，不改任何已存在 `.lean`）
**gate**：`lake env lean PvsNP/UniversalSymRecode.lean` → **EXIT=0**（零 error，零 sorry / 零 admit / 零新 axiom）
**commit**：L109 三个（机+步引理 / run 级引理 / 主定理+ent6b 版）

## §0 结论（一句话）

**成了。** 一台 `TM (ℕ × ℕ) Sym6` 的机 `symRecode w`：头在入口块首格时，
右走 `5w` 读右邻格 `a`、左走 `4w` 回 `sym` 字段首格、写 `w` 格（`v+1` 个 `phi true`
+ `w-v-1` 个 `phi false`，即 `enc6 (padU w (symIdx a))`）、再左走 `2w` 回块首；
总步数 **`12w + 4`**。

## §1 机 `symRecode w`（`Q = ℕ × ℕ`：`(剩余步数, 相位标记)`）

相位标记：`0` = 右走；`2+v` = 左走（携带邻格符号号 `v = symIdx a`）；
`20+(v+1)` … `21` = 写 `phi true` 递减；`20` = 写 `phi false`；`11` = 回走；
`accept = reject = (0,9)`。

> 关键取舍：写相的「one」标记用 **`20+j`**（不是 `7+j`），因为 `tag=11` 已被回走占用，
> 而 `k.length+1` 归纳里会路过 `tag=11`（若 base 用 7 会和回走冲突，机变假）。
> 计数器统一用 **`C`**（写相从 `w` 递减），这样 `w` 不出现在 `run` 步数里，
> 主定理里不用改写 `w`（`w` 同时出现在 `symRecode w` 和 `padU w _`，全局改写会炸）。

## §2 步引理（10 条，`TM.step` 级，全机检）

| 引理 | 相位 | 结论要点 |
|---|---|---|
| `stepR` | tag 0, `c≠0` | 写回本格、右移、`c-1` |
| `stepRead` | tag 0, `c=0` | `→ (4w, 2+symIdx a)`，原地 |
| `stepL` | tag≤4, `c≠0` | 写回、左移、`c-1`，标记不变 |
| `stepFieldStart` | tag≤4, `c=0` | `→ (w, 20+(t-1))` |
| `stepW1` | `21≤t`, `c≠0` | 写 `phi true`、右移、`(c-1,t-1)` |
| `stepW0` | `t=20`, `c≠0` | 写 `phi false`、右移、`(c-1,20)` |
| `stepWriteDone` | `t=20`, `c=0` | `→ (2w, 11)` |
| `stepRet` | `t=11`, `c≠0` | 写回、左移、`c-1` |
| `stepRetDone` | `t=11`, `c=0` | `→ accept (0,9)` |

（注：`stepW1` 要显式假设 `t ≠ 11`——`tag=11` 是回走专用，写相永不到达。）

## §3 run 级引理（list 归纳，全机检）

* `walkR_run`：`run (|k|+1)` 右走，头落 `k` 之后的 `x`。
* `walkL_run` / `walkL11_run`：`run (|k|+1)` 左走（`fillL` 模板），头落 `k` 之前的 `x`。
* `writeOnes_run` / `writeZeros_run`：写 `|k|+1` 格（计数器从 `C` 减到 `C-(|k|+1)`）——
  **计数器参数化**是关键，否则入口计数 `w` 对不上。
* `writeField_run`：从字段首格写 `w` 格 = `enc6 (padU w v)`（`F` 按第 `v` 格切开）。

## §4 主定理（两条，`_ent6b` 是装配用版本）

```lean
-- 字段级（头在入口块首格 = phi true）
theorem symRecode_run (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    (symRecode w).run (12 * w + 4)
      ⟨(5 * w, 0), l, phi true,
        ((padU w e.dst).tail.map phi ++ (phi true :: (padU w e.sym).tail.map phi)
          ++ (phi true :: (padU w e.dir).tail.map phi)
          ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩
      = ⟨(0, 9), l, phi true,
        ((padU w e.dst).tail.map phi ++ enc6 (padU w (symIdx a))
          ++ (phi true :: (padU w e.dir).tail.map phi)
          ++ (enc6 (padU w 0) ++ enc6 (padU w 0))) ++ a :: rest⟩

-- ent6b 级（装配直接用这个）
theorem symRecode_ent6b (w : ℕ) (e : Ent) (a : Sym6) (l rest : List Sym6)
    (hfit : EntFits w e) (hw : 4 ≤ w) (hav : symIdx a + 1 < w) :
    (symRecode w).run (12 * w + 4)
      ⟨(5 * w, 0), l, (ent6b w e).headD blankS, (ent6b w e).tailD [] ++ a :: rest⟩
      = ⟨(0, 9), l, (ent6b w ⟨e.dst, symIdx a, e.dir⟩).headD blankS,
          (ent6b w ⟨e.dst, symIdx a, e.dir⟩).tailD [] ++ a :: rest⟩
```

步数账：`5w`（右走）+ `1`（读）+ `4w`（左走）+ `1`（切相）+ `w`（写字段）
+ `1`（切相）+ `2w`（回走）+ `1`（停机）= **`12w + 4`**。

## §5 交接给 S10 装配

* 输入形状要求：**头在入口块 `T` 首格**，右邻格 `a` 紧跟在块后（即 `T ++ a :: rest`）。
  `layOf6` 里 `T` 后面跟的是 `mkA` 锚——**装配时要先确认邻格到底是谁**
  （L101 §3 的 S5 说 `R[0]`，那是「`mkA` 之后」的格；若邻格是 `mkA` 本身，
  `symIdx mkA = 2`（值得注意：`mkA` 数值 4 走 `_ => 2` 分支）——**这一点必须在 S10 明确**，
  本卡只保证「邻格内容原样重编码」，不判断锚该不该算作 `R[0]`）。
  已机检可用的辅助：`ent6b_split`（五字段展开）、`enc6_padU_cons`、`comp_some_eq`。
* 前置条件：`EntFits w e`、`4 ≤ w`、`symIdx a + 1 < w`。
* 落点：头回块首、`left` 原样、入口块除 `sym` 字段外一字不动 ⇒ 可直接 `TM.seq`
  接下一段（起点形状 = 终点形状）。
* 状态集：`ℕ × ℕ`（不是 `Fin n`）——计数 `w`/`5w` 是烘焙进 `δ` 的常数，
  用 `ℕ` 让 `list` 归纳可行（同 `fillR`/`walkR` 的既有做法）；如需 `Fin`，
  可 `reindex` 到 `Fin (12w+10)` 之类，本卡未做。

## §6 诚实边界

* 本卡**只做这一台机**，不碰 S1/S2/S4/S6/S8/S10。
* 未证：`symIdx` 与 `decSym`/`e3` 的语义对齐（`symIdx a` 是否等于 `stepByEntry.head`
  的编码值）——那属于 S10 的「解码一致性」接口。
* `EntFits` 的三个分量我只取了 `e.dst+1<w / e.sym+1<w / e.dir+1<w`
  （`obtain ⟨hd, hs, hdir⟩ := hfit`），没有别的前提。
