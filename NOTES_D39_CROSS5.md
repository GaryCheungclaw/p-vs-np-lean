# NOTES D39：相五改道 `crossR` + 整趟 `singleTM4_run`（**相五闭合，整趟到停机**）

验证：
```
export PATH=$HOME/.elan/bin:$PATH
lake env lean PvsNP/SingleFull4.lean                                 → EXIT=0
lake env lean -o .lake/build/lib/lean/PvsNP/SingleFull4.olean PvsNP/SingleFull4.lean → EXIT=0
```
零 sorry / 零 admit；**未改任何已存在 `.lean`**（新文件 `PvsNP/SingleFull4.lean`）。

公理（`#print axioms`）：`singleTM4_run` / `singleTM4_run_halted` / `cross4_run` /
`singleTM4_upto_65` / `decide_67_two` = `[propext, Classical.choice, Quot.sound]` ⊆ 允许集。

## 1. 决策（D38 §3.1 的三选一）→ 选 (b)

用现成的 `CrossR.crossR`（右带走带机，D32 已有 `crossR_run`）替 `crossTM`。

机器核对（这是决定性的，省掉了所有上游改动）：

| | 形 |
|---|---|
| `crossR_run` 入口 | `⟨0, hz :: P', hw, hw^(an-1) ++ hx :: (hw^c ++ [hz])⟩` |
| D38 `singleTM3_upto_65` 出口 | `⟨65+c+n, hz :: hz :: (hz^(a+b) ++ L), hw, hw^(a*b+c) ++ hx :: (hw^n ++ [hz])⟩` |

取 `P' := hz :: (hz^(a+b) ++ L)`、`an := a*b+c`、`c' := n` ⇒ **逐字命中**（`hz :: P'` 就是
`hz :: hz :: hz^(a+b) ++ L`，`an - 1 = a*b+c-1` 正好是头 `hw` 之后的 `hw` 个数）。

为什么不选别的：
* (a) 把 cross 提到模板重发之前 → 相二/三/四整链重证 + 相序重排；
* (c) 造桥机 → 新机 + 新 run 引理（≈ D32 那么大一份）；
* (b) 只改 δ 表两处 + 一台走带段（本节 §3 只有 ~90 行）。

## 2. 机器：`singleδ4` / `singleTM4`

`singleδ4 = singleδ3`，**只改块 `[65+c+n, 70+c+n)` 的两处**：

```
65+c+n  ( = crossR 的 0 )：读 hz → 69+c+n（= 块内 4，撞 hz 停）；
                            否则原符号右移一格、状态不动（走带）；
69+c+n  ( = 块内 4 )     ：→ 70+c+n（停机）。
```

块内 `1..3` 保留 `crossδ3` 的旧行为（`crossR` 不会走到，留着不碍事）。
`singleTM4 = { singleTM3 with δ := singleδ4 }`（相一~四的 δ 逐条不变）。

## 3. 成了什么

| 件 | 内容 | 状态 |
|---|---|---|
| `halted4_iff` | 停机 ⟺ 状态 `70+c+n` | ✅ |
| `step_agree42` / `step_agree43` | 状态 `< 65+c+n` 时与 `singleTM2`/`singleTM3` 一步相同 | ✅ |
| `run_agree42` / `run1_agree43` | 同上，整段 / 一步 | ✅ |
| `phase1_run4` / `phase1_exit4` / `switch9_4` / `singleTM4_upto_40` | 相一移植 | ✅ |
| `phase2_run4` / `switch32_4` | 相二（`rm1`）→ `43+c` | ✅ |
| `phase3_run4` / `switch52_4` | 相三（`addU`）→ `62+c` | ✅ |
| `switch53_4` / `step54_4` / `phase4_run4` | 相四（`rm2`）→ 相五块首 `65+c+n` | ✅ |
| `step4_right` / `walk4_run` / `step4_hz` / **`cross4_run`** / `step69_4` | 相五走带 | ✅ |
| **`singleTM4_upto_65`** | 整趟到块首 `65+c+n`（与 D38 同形） | ✅ |
| **`singleTM4_run`** | 整趟逐字 + 显式步数 + 到 `70+c+n` | ✅ |
| **`singleTM4_run_halted`** | 出口确实停机 | ✅ |
| `decide` 小例 | `run 2 → 71`、`run 3 → 72`、halted、`31 → 32` | ✅ |

### 主定理的形

```
K = (mulSteps a b + 1) + (roundMoveSteps (a*b) c + 1) + 1 + addSteps (a*b) c + 1
    + (roundMoveSteps (a*b+c) n + 2)                     -- D38 的四相步数
总步数 = K + ((a*b+c) + n + 2) + 1

entry a b L  ──总步数──▶
  ⟨70+c+n,
   hw :: (hw^(n-1) ++ hx :: (hw^(a*b+c-1) ++ hw :: hz :: hz :: (hz^(a+b) ++ L))),
   hz, []⟩                       -- 且 halted
```

相五步数 `(a*b+c) + n + 2` = `crossR_run` 的 `an + c + 2`（`an = a*b+c`、`c = n`）；
`+1` = 块内 `4 → 70+c+n` 的停机步。

## 4. 🔴 两处**订正**（D38 §3.1 的字面有误）

1. **`an` 不是 `a*b+c+1` 而是 `a*b+c`**。D38 写「`hw^(a*b+c)`」时把读头那格也算进了
   `hw^an`；但 `crossR_run` 的入口是「读头 `hw` + 右带 `hw^(an-1)`」，
   故 `an - 1 = a*b+c-1`，即 `an = a*b+c`。用 `a*b+c+1` 会让右带多出（或会要求
   `replicate (a*b+c-1) = replicate (a*b+c+1-1) = replicate (a*b+c)`）——**对不上**。
2. **`crossAll` 那套「copy 语义」根本不需要**。`crossR` 只走带、不改符号：出口左带
   `hw^c` 在最前，后面保留 `hx`、`hw^…`、`hz`。若下游需要「块被写到左带且原位被擦」，
   才要叠 ferry（D32 §3 的 ②）——本整趟**不需要**：机器只要**停机**，带内容逐字给出即可。

## 5. 踩坑（省下一棒）

1. **`rw` 会连你 `show` 右边一起改**（我写 `cfH … = ⟨…, replicate (a*b+c-1) …⟩`
   时 `a*b+c = (a*b+c-1)+1` 把 RHS 的 `a*b+c-1` 也改成 `(a*b+c-1)+1-1`）⇒
   **只改一边就用 `conv_lhs => rw […]`**。
2. **`omega` 看不见 `a*b ≥ 1`**（乘法当原子）：要 `have hab1 : 1 ≤ a*b := Nat.mul_pos …`
   放进上下文，`a*b+c-1` 这类截断减法才推得动。
3. **`rw [halted4_iff]` 后 `.state` 不归约**：得
   `show ¬ ((65 + c + n : ℕ) = 70 + c + n)`（`show` 走 defeq，能穿透投影）再 `omega`。
4. **`run 1 x` 与 `step x`**：`rw [step69_4]` 前要先 `rw [run_one4]`（`run_add` 之后
   外层是 `run 1`，不是 `step`）。
5. `rw [halted4_iff]` 若把目标化成 `X = X`，**`rw` 自己就用 rfl 关掉目标**——后面再写
   `rfl` 会报 `no goals`。
6. `cfH q L (x :: r)` → `⟨q, L, x, r⟩` 用 `cfH_cons`；但 `replicate k hw ++ …` 不是 cons，
   要先 `rep_succ' k (hk : 1 ≤ k)`（`SingleFull` 里现成）把它变成 `hw :: …`。

## 6. 还剩什么（全零）

**没有了。** 相一到相五 + 全部相接都在 `singleTM4` 上闭合，整趟到停机 `70+c+n`，
步数显式。下一棒若要的是「决策语义」（accept/reject 分开），那是新需求，不是欠账。
