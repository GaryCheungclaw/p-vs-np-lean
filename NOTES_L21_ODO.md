# L21 · 里程表发位机（`PvsNP/ExactBlockOdo.lean`）· 仿真真值 + 分段账 + 状态

> 2026-11-29 22:16 派单（L21b）。**开工即发现另一条 L21 线正在写同一个文件**
> （22:2x 提交 `e0f2f0c`「56 条单步引理」，22:31 还在追加），所以本条线**没有并行写 Lean**，
> 只做两件不冲突的事：① 把机器语义**逐行转写成 Python 仿真**，钉死所有 run 定理该写的数字；
> ② 在**已提交版本**的快照上另开 `/tmp` 副本编译，把验证过的设置段分段引理落进来（`ffb5b03`）。
>
> **一句话**：机器是对的。`tick 数 = n^d`、`缓冲 = 1^n ␣ x 1^{n^d+d} ␣`、`带宽 = 2d+dn+1`、
> `设置段 = 4n+7+d`（仿真逐例核对）。设置段已入库 3 条分段引理；tick 段与出口定理仍未做（见 §5）。

## 1. 方法与复跑

把 `odoTM` 的 `constD`/`constW`/`δ`/`wr` 表逐行转写成 Python（下面是**完整可跑**的仿真核心），
以机器实际行为为唯一真值来源。脚本：`/tmp/sim_odo.py`、`/tmp/an1.py`、`/tmp/dump_odo.py`。

```python
c0,c1,cX,cH,cC = 0,1,2,3,4
LEFT,RIGHT,STAY = -1,1,0

def constD(d,n,g):
    if n==0: return (('emp0',None), g, STAY) if g==c0 else (('oQ1',None), g, RIGHT)
    if n==1: return (('oQ2',None), g, STAY) if g==c0 else (('oQ1',None), g, RIGHT)
    if n==2: return (('oQ3',None), g, LEFT)
    if n==3: return (('oQ4',None), g, STAY) if g==c0 else (('oQ3',None), g, LEFT)
    if n==4: return (('oQ5',None), g, RIGHT)
    if n==5: return (('oQ6',None), c1, RIGHT)
    if n==6: return (('oQ7',None), c0, LEFT) if g==c0 else (('oQ6',None), c1, RIGHT)
    if n==7: return (('oQ8',None), g, LEFT)
    if n==8: return (('oQ9',None), g, STAY) if g==c0 else (('oQ8',None), g, LEFT)
    if n==9: return (('bud0',None), cH, LEFT)
    if n==10:
        if g==cX: return (('oQ10',None), g, RIGHT)
        if g==c1: return (('oQ11',None), cX, RIGHT)
        return (('oQ16',None), g, LEFT)
    if n==11: return (('oQ12',None), c1, STAY) if g==c0 else (('oQ11',None), g, RIGHT)
    if n==12: return (('oQ13',None), g, STAY) if g==cC else (('oQ12',None), g, LEFT)
    if n==13: return (('oQ15',None), g, RIGHT)
    if n==14: return (('oQ24',None), g, RIGHT)
    if n==15: return (('oQ10',None), g, RIGHT) if g==cH else (('oQ15',None), g, RIGHT)
    if n==16:
        if g==cX: return (('oQ16',None), c1, LEFT)
        if g==c1: return (('oQ16',None), g, LEFT)
        return (('oQ17',None), g, LEFT)
    if n==17:
        if g==c1: return (('oQ18',None), cX, RIGHT)
        if g==cX: return (('oQ17',None), g, LEFT)
        if g==cC: return (('oQ14',None), g, STAY)
        return (('oQ20',None), g, RIGHT)
    if n==18: return (('oQ19',None), cH, STAY) if g==c0 else (('oQ18',None), g, RIGHT)
    if n==19: return (('oQ13',None), g, STAY) if g==cC else (('oQ19',None), g, LEFT)
    if n==20:
        if g==cX: return (('oQ20',None), g, RIGHT)
        if g==c1: return (('oQ21',None), cX, RIGHT)
        if g==cH: return (('oQ22',None), g, LEFT)
        return (('emp0',None), g, STAY)
    if n==21:
        if g==c1: return (('oQ25',None), g, STAY)
        if g==cH: return (('oQ22',None), g, LEFT)
        return (('emp0',None), g, STAY)
    if n==22:
        if g==cX: return (('oQ22',None), c1, LEFT)
        if g==c1: return (('oQ22',None), g, LEFT)
        return (('oQ23',None), g, RIGHT)
    if n==23:
        if g==c1: return (('oQ23',None), g, RIGHT)
        if g==cH: return (('oQ20',None), g, RIGHT)
        return (('emp0',None), g, STAY)
    if n==24: return (('oQ20',None), g, RIGHT) if g==cH else (('oQ24',None), g, RIGHT)
    if n==25: return (('oQ24',None), g, STAY) if g==cC else (('oQ25',None), g, LEFT)
    if n in (26,27,28): return (('oQ%d'%n,None), g, STAY)
    if n==29: return (('oQ26',None), g, STAY)
    raise Exception('constD out of range %d' % n)

def constW(n,g):
    if n in (0,1): return False if g==c0 else True
    if n==5: return (g==c1)
    if n==6: return None if g==c0 else (g==c1)
    if n==21: return True if (g==c1 or g==c0) else None
    if n==29: return False
    return None

def delta(d,q,g):
    if q < 30: return constD(d,q,g)
    if q < 30+d:
        if q+1 == 30+d: return (('oQ17',None), cC, RIGHT)
        return (('q+1',q+1), c1, LEFT)
    if q+1 < 30+2*d: return (('q+1',q+1), g, STAY)
    return (('oQ29',None), g, STAY)

def wr(d,q,g):
    if q < 30: return constW(q,g)
    if q < 30+d: return None
    return True

def state_id(x,d):
    if isinstance(x,int): return x
    nm,v = x
    if v is not None: return v
    if nm=='emp0': return 30+d
    if nm=='bud0': return 30
    if nm=='oQ29': return 29
    return int(nm[2:])

def move(d, st, l, a, r, dr):          # a = 写后留在原格的符号
    if dr == STAY:  return st,l,a,r
    if dr == LEFT:  return (st,[],c0,[a]+r) if l==[] else (st,l[1:],l[0],[a]+r)
    if dr == RIGHT: return (st,[a]+l,c0,[]) if r==[] else (st,[a]+l,r[0],r[1:])
```

入口取 `oinit x`（`x = [True]*n`）：`state 0, l=[], head=c1, right=[c1]*(n-1), buf=[]`；
`27/28` 停机，`26` = ASK（`O ≡ False` 落 `no = 28`），其余 `δ/wr` 走一步。计数循环：

```python
while True:
    if st in (27,28): break
    q2,g2,dr = delta(d,st,g); w = wr(d,st,g)
    if w is not None: emits[st] += 1; buf.append(w)
    st2 = state_id(q2,d)
    if st2 == 26: break                      # 停在 ASK，buf 就是查询串
    st,l,g,r = move(d, st2, l, g2, r, dr)    # ← 传 g2（写后符号），不是 g
    steps += 1
```

> ⚠️ 踩坑：`move` 第 4 参必须传 `δ` 返回的**写后符号** `g2`。传错（传读到的 `g`）会让
> `d=1,n=2` 直接发散，看起来像机器坏了，其实是仿真器 bug。

## 2. 数值真值（`x = 1^n`，`steps` = 到 ASK 的步数）

| d \ n | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| **1** | 16 | 29 | 44 | 61 | 80 |
| **2** | 56 | 128 | 242 | 404 | 620 |
| **3** | 111 | 312 | 763 | 1608 | 3015 |
| **4** | 184 | 648 | 2234 | 6340 | 15108 |

* 缓冲真值数 `= n^d + 2n + d`，`|buf| = n^d + 2n + d + 2`（`d=1..4, n=1..5` 全部等号）。
* 最大带宽（`left.length+1+right.length`）`= 2d + d·n + 1`（全部等号）⇒ `≤ 2d(n+1)`。
* 步数上界：采样点全满足 `steps ≤ 4·d·(n+1)^{d+1}`（含 `n=1` 角）⇒ `O(d·n^{d+1})`。

## 3. 精确规格（run 定理该写的形状）

按**发位状态**记账（`emits[state]` 逐例核对）：

| 状态 | 发射 | 次数 | 说明 |
|---|---|---|---|
| `oQ0` | `true` | 1 | 输入首格 |
| `oQ1` | `true` / 空白处 `false` | `n` + 1 | 第一遍：`1^n ␣` |
| `oQ5`,`oQ6` | `bitOf g` | `n` | 第二遍：`x`（同时把块改写成 `1^n`） |
| `oQ21` | `true` | **`n^d`** | 里程表 tick（每次 tick 恰好一个） |
| `30+d+j`（空支链） | `true` | **`d`** | 收尾（`x=[]` 同链） |
| `oQ29` | `false` | 1 | 最后一个 `␣` |

⇒ `buf = 1^n ␣ x 1^{n^d+d} ␣`，即 `codeQuery s x (n^d+d)` 去掉 `codeTail s`。
接 `codeEmitOTM (codeTail s)`（`oseq`）即 `PrintsExactQueryAt s (fun n => n^d + d)`；
取 `d := s.d` 得 `PrintsExactQuery s`。

**tick 段的两个不变量**（仿真多例核对）：

* 第 `k` 块（`k` 从 0 起 = 最低位）每 `n^k` 个 tick 变一次 ⇒ 周期 `1,2,4,8,…`（`n=2`）；总 tick `n^d`。
* 单 tick 最大步数 `= (d+1)·n + 3d + 1`（`n ≥ 2`；`n = 1` 时 `3d+3`）。

## 4. 设置段（`oinit x → oQ17`）：已入库的分段引理（`ffb5b03`，EXIT=0）

`n = x.length`、`odoAll n := replicate n c1`：

| 段 | 引理 | 步数 | 入口 → 出口 |
|---|---|---|---|
| 第一遍 | `odo_p1_run` | `L.length+2` | `⟨oQ0,[],c1,L⟩` → `⟨oQ2, L.rev++[c1], c0, []⟩`，buf `+= 1^{|L|+1} ␣` |
| 回卷 | `s_oQ2_c0` | 1 | `⟨oQ2, b::l, c0, R⟩` → `⟨oQ3, l, b, c0::R⟩` |
| 左扫 | `w3_run` | `L.length+2` | `⟨oQ3, L, g, r⟩` → `⟨oQ4, [], c0, (g::L).rev ++ r⟩` |
| 回卷① | `odo_rew1_run` | `n+3` | `⟨oQ2, odoAll n, c0, []⟩` → `⟨oQ5, [c0], c1, odoAll (n-1) ++ [c0]⟩` |

辅助：`odoAll_ne`（全 `c1` 无空白）、`odoAll_succ`、`odoAll_length`、`odoAll_append_c1`
（`odoAll n ++ [c1] = c1 :: odoAll n`）、`odoAll_rev_cons`（`(c1 :: odoAll n).rev ++ t = c1 :: (odoAll n ++ t)`）。

### 剩余缺口（精确形状，已仿真核对，写的时候照抄即可）

1. **第二遍 `oQ5 → oQ7`（`n+1` 步，发 `x`）**：
   入口 `⟨oQ5, [c0], c1, odoAll (n-1) ++ [c0]⟩`，出口 `⟨oQ7, odoAll (n-1) ++ [c0], c1, [c0]⟩`。
   切法：1 步 `s_oQ5_cons` + 扫描引理
   `w6_run : orun (k+2) ⟨oQ6, l, c1, replicate k c1 ++ [c0]⟩ = ⟨oQ7, replicate k c1 ++ l, c1, [c0]⟩`（buf `+= replicate (k+1) true`）。
   ⚠️ `n = 1` 时 `oQ5` 的右邻就是空白，出口头是 `c0` 而不是 `c1`，要单独一支（1 步 `s_oQ6_blank`）。
2. **回卷② `oQ7 → oQ9`（`n+1` 步）**：`s_oQ7` + `w8_run :
   orun (k+1) ⟨oQ8, replicate k c1 ++ [c0], c1, r⟩ = ⟨oQ9, [], c0, replicate k c1 ++ r⟩`；
   ⚠️ 这里 `k = n-1`，所以步数是 `n`（不是 `n+1`），`oQ9` 那一步另算 1。
3. **预算链 `bud0 → oQ17`（`d` 步）**：`δ` 在 `q.val ≥ 30` 上不认常量表，要写
   `d_bud : (odoTM d).δ (bud d i hi) g = if i+1 = d then (oQ17, cC, right) else (bud (i+1), c1, left)`、
   `wr_bud = none`，然后对「剩余 `c1` 个数 `k`」归纳（**不能对 `d` 归纳**，`Fin (2d+31)` 会变型）：
   出口 `⟨oQ17, [cC], (replicate k c1 ++ cH :: band).head, …tail⟩`。
4. **总装 `odo_setup_run`（`4n+7+d` 步）**：`(n+1)+(n+3)+(n+1)+(n+1)+1+d`，用 `OTM.orun_add` 串 §4+§5.1–5.3。
5. **tick 段 / `odo_counts` / `odo_run` / `odo_space` / `printsExactQueryAt_odo`**：未做。
   `odo_counts` 的**准确陈述**是「第 `k` 块周期 `n^k`，总 tick `n^d`」——**不是**「第 `k` 块长 `n^k`」
   （`d` 个块长度全是 `n`；仿真实测 `n=2,d=3` 三块都是 2 格，周期 1/2/4）。按字面写会得到假定理。

## 5. 状态与交接

* `ffb5b03`：设置段 4 条引理 + 6 条列表辅助入库，`lake env lean PvsNP/ExactBlockOdo.lean` **EXIT=0**，
  零 `sorry`/零 `admit`（证明只用 `rw/simp/omega/induction/decide`，未单独跑 `#print axioms`——
  该模块没有 olean，`#print axioms` 需要临时追加后重编）。
* **并发提醒**：`e0f2f0c`（56 条单步引理）是另一条 L21 线在 22:2x 提交的；本线只在其后**追加**，未改其内容。
  若两条线还要继续，**请派单方指定单一归属**，否则仍会撞车。
* 参考：`NOTES_L17_BLOCKDN_SIMREVIEW.md` §7（里程表方案的原始建议与数值验证方法）、
  `PvsNP/ExactBlockD1.lean` §12–§13（`oseq` + `printsExactQueryAt_succ` 的出口模板）。

---

# 追加（L21c：设置段收口 + 空输入 + 绕回出口）— `5a346f9` / 见 git log

`lake env lean PvsNP/ExactBlockOdo.lean` → **EXIT=0，零 sorry**（本轮新增 3 段）。
`#print axioms odo_setup_run / odo_empty_run / odo_wrap_run` ⊆ `{propext, Classical.choice, Quot.sound}`。

## A. 本轮入库（文件：`PvsNP/ExactBlockOdo.lean` §6–§10）

| 段 | 引理 | 步数 | 入口 → 出口 |
|---|---|---|---|
| 第二遍扫描 | `w6_run` | `M.length+2` | `⟨oQ6,l,g,M++␣⟩` → `⟨oQ7, 1^{\|M\|}++l, c1, ␣⟩`，buf `+= (g::M).map bitOf` |
| 第二遍总装 | `odo_p2_run` | `n+1` | `⟨oQ5,[␣],c1,1^{n-1}␣⟩` → `⟨oQ7, 1^{n-1}␣, c1, ␣⟩`，buf `+= 1^n` |
| 回卷②扫描 | `w8_run` | `k+2` | `⟨oQ8, 1^k␣, g, r⟩` → `⟨oQ9, [], ␣, 1^k ++ (g::r)⟩` |
| 回卷②总装 | `odo_rew2_run` | `n+1` | `⟨oQ7, 1^{n-1}␣, c1, ␣⟩` → `⟨oQ9, [], ␣, 1^n␣⟩` |
| 预算链 δ/wr | `d_bud_step` / `d_bud_last` / `wr_bud` | — | `if h : i+1 < d` 形式，保持 `Fin` 良型 |
| 预算链一步 | `s_bud` / `s_bud_last` / `s_bud_last_one` | 1 | `⟨bud i,[],␣,R⟩` → `⟨bud (i+1),[],␣,c1::R⟩`（末步 `cC` + 右移） |
| 预算链前 k 步 | `bud_run` | `i` | `⟨bud0,[],␣,cH::R⟩` → `⟨bud i,[],␣,1^i++cH::R⟩` |
| 预算链总装 | `bud_run_ge2` | `d` | `⟨bud0,...⟩` → `⟨oQ17,[cC],c1,1^{d-2}++cH::R⟩`（`d ≥ 2`） |
| **设置段** | `odo_setup_run` | `4n+7+d` | `oQ0` → `oQ17`，带子 `cC 1^{d-1} cH 1^n ␣`，buf `1^n ␣ 1^n`（`d ≥ 2`） |
| **设置段(d=1)** | `odo_setup_run_one` | `4n+8` | `oQ0` → `oQ17`，带子 `cC cH 1^n ␣` |
| 空支链 | `d_emp`/`wr_emp`/`s_emp`/`s_emp_last`/`emp_run`（及 `_gen` 一般带子版） | `i` | `⟨emp j,...⟩` → `⟨emp (j+1),...⟩`（原地发 `true`） |
| **空输入出口** | `odo_empty_run` | `d+2` | `x=[]`：`⟨oQ0,[],␣,[]⟩` → `⟨oQ26,[],␣,[]⟩`，buf `␣ 1^d ␣` |
| **绕回出口** | `odo_wrap_run` | `d+2` | `⟨oQ21,l,␣,R⟩` → `⟨oQ26,l,␣,R⟩`，buf `+= 1^{d+1} ␣` |
| 列表辅助 | `odo_rep_cons_append`、`odoAll_reverse`、`map_bitOf_odoAll`、`bitOf_c1` | — | — |

## B. 仿真对照（Python 逐行转写 `δ`/`wr`，`n=1..5 × d=1..4`，20/20 例逐例等号）

| 量 | 真值 | 实测 |
|---|---|---|
| 设置段步数 | `4n+7+d` | 20/20 ✓（`(d=1)` 时 `4n+8`） |
| `oQ17` 带子 | `cC 1^{d-1} cH 1^n ␣` | 20/20 ✓ |
| `oQ17` 缓冲 | `1^n ␣ 1^n`（`2n+1` 位） | 20/20 ✓ |
| 空输入步数/缓冲 | `d+2` / `␣1^d␣` | 4/4 ✓ |
| 绕回出口步数/缓冲 | `d+2` / `+= 1^{d+1}␣` | 20/20 ✓ |
| 到 ask 的缓冲 | `1^n ␣ 1^n 1^{n^d} 1^d ␣`，即 `\|buf\| = 2n+n^d+d+2`、`#true = 2n+n^d+d` | 20/20 ✓ |
| `oQ21` 发射的 `true` 数 | `n^d` | 20/20 ✓（stop+wrap；carry 不发） |
| `oQ21` 进位次数 | `(n^d-n)/(n-1)`（`n ≥ 2`） | 20/20 ✓ |
| 相邻 tick 步数最大值 | `≤ (d+1)n+3d+1`（`d ≥ 2`；`n=2` 时取等） | ✓（见 C.3 的例外） |

## C. 三条对旧任务书/旧陈述的**更正**（照这个走，别按字面）

1. 🔴 **`printsExactQueryAt_odo`（`d ≥ 1` 时 `PrintsExactQueryAt s g`）字面是假命题。**
   `PrintsExactQueryAt` 要求缓冲逐字 `= codeQuery s x (g |x|) = unary |x| ++ x ++ unary (g |x|) ++ codeTail s`，
   而本机只打到 `unary n ++ x ++ unary (n^d+d)`——**`codeTail s` 一位都没有**（`codeTail` 非空，见 `CodeOracleRoute.lean:48`）。
   正确做法（与 `ExactBlockD1.printsExactQueryAt_succ` 同构）：把 `odoTM s.d` 与 `codeEmitOTM (codeTail s)`
   用 `oseq` 拼起来再证 `PrintsExactQueryAt`。两者步数相加仍多项式（`odo_run + s.d+|codeTail s|`）。
2. 🔴 **`odo_run ≤ 4d(n+1)^{d+1}` 在 `(n,d)=(1,1)` 是假**：实测 17 > 16。
   建议口径：`≤ 4d(n+1)^{d+1} + 2`（或 `(4d+1)(n+2)^{d+1}`，20 例都成立）。
3. 🔴 **「单 tick 最大步数 `= (d+1)n+3d+1`」只在 `d ≥ 2` 且部分参数取等，`d = 1` 时是假**：
   `d=1,n=2` 实测最大 tick 间隔 **9** > 声明 8。建议只作为 `d ≥ 2` 的上界使用，或改用实测上界。

## D. tick 段剩余缺口（未做；形状已按仿真核对，可直接照抄陈述）

1. **复制阶段**（`oQ17` → 第一次进 `oQ21`）：`d-1` 轮「消耗 1 格预算 + CD 写 `cH` + C1/C2/C3/C6/CU 复制 `n` 格」；
   每轮出口仍是 `oQ17`，直到 `g = cC` 时经 `oQ14/oQ24` 进 `oQ20`。
2. **tick 段不变量**（要做成定理的那个）：
   「带子 = `cC 1^{d-1} cH 1^n cH 1^n … cH 1^n ␣`（`d` 个块，每块长 `n`，块值 = 左侧 `cX` 个数）；
   第 `k` 块（从最右数）每 `n^k` 次 tick 进位一次；总 tick 数 `n^d`」——
   **块长全是 `n`**，不是 `n^k`；`n^k` 是**周期**。这条陈述用仿真实测过（见 B 表后两行）。
3. **出口**：已入库 `odo_wrap_run`（最后 tick 撞空白 → `oQ26`，`d+2` 步）。
4. **`odo_space`**（带宽；全部仿真实测，20/20 一致）：
   * `oQ17` 处带子 `cC 1^{d-1} cH 1^n ␣` ⇒ 宽 `d + n + 1`；
   * 最终（ask）带子 `cC cH 1^n cH 1^n … cH 1^n X^n ␣`（`d` 个块，最左块 `cH` 后紧跟）⇒ 宽 **`d*n + 2*d + 1`**
     （例：`n=4,d=4` 宽 25、`n=2,d=3` 宽 13、`n=1,d=1` 宽 4）。
   若要陈述成 `odo_space ≤ 2d+dn+1` 之类，注意右边是 `dn+2d+1 = d(n+2)+1`，故 `≤ d(n+2)+1` 恰好取等，别写成 `2d+dn+1`（多 0 没问题，但取等口径是 `d(n+2)+1`）。

## E. 一条必须知道的适用范围（下一棒必读）

本轮的 `odo_setup_run` / `odo_setup_run_one` **只对全 `1` 输入块**成立
（`⟨oQ0, [], c1, odoAll (n-1)⟩`）。`PrintsExactQueryAt` 要对**任意 `x`**，
此时输入块是 `x.map inp`（`inp false = cX`），块里有 `cX` 不是 `1`。

好消息：机器**不依赖块内容**——`δ` 在 `oQ0..oQ9` 上对任意非空白格都走同一条路，
只有**发射位**变成 `map bitOf`。要做的一般化（形状已核对，机械照抄）：

| 引理 | 陈述（`g₀` = 块首格，`T` = 块尾，`n = T.length+1`） | 步数 |
|---|---|---|
| `odo_p1_run_gen` | `⟨oQ0,[],g₀,T⟩` → `⟨oQ2, T.reverse++[g₀], c0, []⟩`，buf `+= 1^{n}␣` | `T.length+2` |
| `odo_rew1_run_gen` | `⟨oQ2, T.reverse++[g₀], c0, []⟩` → `⟨oQ5,[c0],g₀, T++[c0]⟩` | `T.length+4` |
| `odo_p2_run_gen` | `⟨oQ5,[c0],g₀, b::(T'++[c0])⟩` → `⟨oQ7, 1^{n-1}++[c0], c1, [c0]⟩`，buf `+= (g₀::T).map bitOf` | `T'.length+3` |
| 之后 | `odo_rew2_run` / `s_oQ9` / `bud_run_ge2` **原样可用**（第二遍把块全改写成 `1^n`） | — |

* `odo_p1_run_gen` 的证明只需把 `s_oQ0_nil/s_oQ0_cons` 的 `(by decide)` 换成 `hg : g ≠ c0`，
  `p1_walk` 本来就是一般头。
* 注意 `n = 1`（块只有一格）时 `T = []`，`oQ5` 的右邻直接是空白 ⇒ 第二遍只有 2 步，
  要单独一支（和 `odo_p2_run` 的 `n=1` 支同构）。
* 出口缓冲：`1^n ␣` ++ `x` ++ `1^{n^d+d} ␣`（`x = (g₀::T).map bitOf`）——即
  `unary n ++ x ++ unary (n^d+d)`，**不含 `codeTail s`**（见 C.1）。

## F. 2026-11-29 L21e 进度（`ExactBlockOdo.lean`，2 次 commit）

### F.1 十个 error 全部修掉（`7460000`，`EXIT=0`）

网关断连留下的 10 个 error（1833 起）根因是**两处系统性 off-by-one**，不是排版：

* **`odoBlk_eq`**：`Nat.zero_sub` 用错（应为 `Nat.sub_zero`）；`if_neg` 只吃到第一个
  `if b = 0`（a、b 是元变量），`odoHead`/`odoTail` 要各吃一次；`(k+1)-1 = k` 得
  用 `show ... by omega` 显式给（`Nat.succ_sub_one` 匹不上 `k + 1 - 1`）。
* **`run_O5_X` / `run_O1_X` / `run_O1_block`（原陈述是假的）**：
  `orun k ⟨head cX, right = X^k ++ rest⟩` 在 `k` 步后 head 是**最后一个 `X`**，
  不是 `rest` 的头。正确陈述是 `k+1` 步、`X^{k+1} ++ l`。已改为「扫一段列表 `m`」
  的形状（无 `pred`、无 `Nat.succ_sub_one`）：

  ```
  run_O5_X  : orun (|m|+1) ⟨oQ24, l, g, m ++ cH :: b :: t⟩ = ⟨oQ24, m.reverse ++ g :: l, cH, b :: t⟩   (g ≠ cH, m 全 cX)
  run_O1_X  : orun (|m|+1) ⟨oQ20, l, cX, m ++ b :: t⟩        = ⟨oQ20, m.reverse ++ cX :: l, b, t⟩        (m 全 cX)
  run_O1_block : orun (k+2) ⟨oQ20, l, cX, X^k ++ c1 :: b :: t⟩ = ⟨oQ21, cX :: (X^k ++ cX :: l), b, t⟩
  ```
* `run_O5`/`run_return` 的 `k+2` 步数**是对的**（`cC` 一步 + 扫 `X` 一步/格 + `cH` 一步），
  只改证明：`k=0` 单独一支；`k=j+1` 走 `run_O5_X`；`run_return` 末尾多余的 `rfl` 删掉
  （`rw` 已闭目标 → 原来报 `No goals`）。
* `run_OB`：`nil` 支 `[] ++ [cC]` 要先 `simp only [List.nil_append, List.reverse_nil]`
  （rfl 级等式但不同构，`rw` 匹不上）；`cons` 支 `s_OB_cons` 的门槛是**头符号** `g ≠ cC`，
  原来误传了 `ha : a ≠ cC`（`ih` 才需要 `ha`）。
* 教训（可复用）：`rw [show x = y by omega]` 会**顺手改掉目标里所有 `x`**，把别处的
  `replicate (j+1)` 变成 `replicate (1+j)`，后面的 `rw` 就匹不上；要改步数就
  `have h := ...; rw [h] at hLean`（只改引理那一份），或用 `conv_lhs`。

### F.2 tick 段算术底座（`c732f7c`）

`odoInc_bound`（每位 `< n` 保持）与 `odoInc_val`（成功时值恰 `+1`）已成，零 sorry。
这两条正是「总 tick = `n^d`」的归纳核心。

### F.3 第 2/3/4/5 条：未完成，卡点如下（**没写任何假陈述**）

* **第 2 条（`_gen` 一般化）**：§E 的表已核对无误，纯机械，但需要 4 个新引理 +
  `n = 1` 特支；本轮时间不够没动。`odo_p1_run_gen` 的骨架在 §E 里是可直接照抄的。
* **第 3 条（单 tick 上界 + `tick_carry`）**：TM 级「一步 tick」需要的拼装链已经全在
  文件里（`run_O1_block` → `s_O2_1` → `run_return`），但**入口带形的 if 拆分**
  （`odoHead`/`odoTail` 在 `b = 0` 与 `b > 0` 两支、`odoSuf` 的 `[]` 支）
  是主要工作量；`run_return` 的 `htape` 还要在「已写入的那个 `X`」上对位，
  即 `w = [新写的 X] ++ [cH] ++ X^{d-1}`。算术侧（`n^d` 总 tick、
  `(n^d-n)/(n-1)` 进位总数）可用 `odoInc_val` + 长度/上界引理按归纳推进：
  还缺 `odoInc_length`、`odoVal_lt`（`odoVal n bs < n ^ bs.length`，需
  `Nat.mul_lt_mul_of_pos_left` + `Nat.mul_sub` 处理 `n * (n^k - 1)`）、
  `odoInc_none`（`none ↔ 每位 = n-1`，用于「`t < n^d` 时必成功」）。
* **第 4/5 条（`odo_run`/`odo_space`/`odoTM`/`printsExactQueryAt_odo`）**：依赖第 3 条
  才有意义（`odo_run` 的界要按 tick 段拼），本轮没起。出口仍按 C.1 口径：
  尾段用 `oseq` 拼 `codeEmitOTM (codeTail s)`，步数界 `4d(n+1)^{d+1} + 2`。

下次接班建议顺序：`odoInc_length` → `odoVal_lt` → `odoInc_none` → 算术版
`odoIter_val`（`t < n^d` ⇒ 值 = `t`）→ 再回头做 TM 级单 tick（先 `n ≥ 2, b = 0` 支）。

---

## G. 2026-11-29 L21f 进度（`ExactBlockOdo.lean`，`5c04fbb`，`EXIT=0`）

### G.1 本轮入库（全绿、零 sorry）

| 引理 | 形状 | 步数 |
|---|---|---|
| `tick_prefix` | `tickCfgJ d n j (b::bs) buf` → `⟨oQ24, [], cC, X^{d-1} ++ cH :: (tickP n j ++ (X^{b+1} ++ c1 :: r))⟩`，`r = X^{n-b-2} ++ odoSuf n bs` | `(b+1) + 1 + ((b+1) + \|tickW d n j\| + 2)` |
| `tick_carry_step` | `tickCfgJ d n j ((n-1)::b₂::bs)` → `tickCfgJ d n (j+1) (b₂::bs)`（buf 不变，**不发 `true`**） | `3n+3` |
| `tick_end_step` | `tickCfgJ d n j (b::bs) buf`，`b+1 < n` → `tickCfgJ d n 0 (0^j ++ (b+1)::bs) (buf ++ [true])` | `2b + j(n+1) + 2d + 6` |
| `tick_carry_k` | `tickCfgJ d n j ((n-1)^k ++ b₂::bs)` → `tickCfgJ d n (j+k) (b₂::bs)`，`b₂ < n`（buf 不变） | `k*(3n+3)` |
| `tick_one` | `tickCfgJ d n j ((n-1)^k ++ b::bs) buf`，`b+1 < n` → `tickCfgJ d n 0 (0^{j+k} ++ (b+1)::bs) (buf++[true])` | `k*(3n+3) + (2b + (j+k)(n+1) + 2d+6)` |
| `tick_walkback` | `⟨oQ25, X^{b+1} ++ tickW d n j ++ [cC], c1, r⟩` → `⟨oQ24, [], cC, X^{d-1} ++ cH :: (tickP n j ++ (X^{b+1} ++ c1 :: r))⟩` | `(b+1) + \|tickW d n j\| + 2` |

**注意 `tick_end_step` 的 buf**：每 tick 发一个 `true`，所以出口 buf 是 `buf ++ [true]`
（进位步不发）。tick 段总输出 = `n^d` 个 `true`。

### G.2 本轮踩到的语法坑（下一棒直接抄，别重踩）

1. **`rw [OTM.orun_add]` 会同时拆内层**：目标 `orun (a+b) c` 拆完后出现 `orun (b+1) c`
   这类**内层也可拆**的子项，`rw` 会把它们一起拆掉，导致步数形状跑偏
   （曾出现 `orun 2 (orun |tickW| (orun (b+1) …))`）。要一步一拆就用
   **`conv_lhs => rw [OTM.orun_add]`**（只拆最外层）。本轮 `tick_prefix`/`tick_end_step`
   全部改用这个写法才过。
2. **`replicate` 的 `↑1` 形状**：`c1 :: (X^m ++ l)` 转成 `X^{m+1} ++ l` 必须
   `rw [cons_replicate_shift, replicate_c1_cons_append, show m + 1 = m' by omega]`；
   反向（`X^{b+1}` → `cX :: (X^b ++ l)`）用 **`← replicate_cX_succ_cons b L`**。
   直接拿 `replicate_c1_cons_append` 在「`c1 :: …` 在左」的目标上会 Type mismatch。
3. **`odoBlk` 与 `odoHead/odoTail` 的桥**用 `odoBlk_eq`，但**必须先把块写成
   `X^{b+1} ++ (X^{n-b-1} ++ R)` 形状**（先 `hc1`、`← replicate_cX_succ_cons`、
   再 `hblk`），否则 `odoBlk_eq` 的模式 `odoHead :: odoTail` 匹配不上
   （目标里是 `odoHead :: (odoTail ++ suf)`，括号结构不同）。
4. **`run_O5` 的步数是 `k+2`**：传 `k := d-1` 时目标里常是 `d+1`，
   先 `rw [show d + 1 = (d - 1) + 2 from by omega]`。
5. `tickCfgJ` 是 `def`，**参数里的 `replicate 0 0 ++ …` 不归约**：先
   `simp only [List.replicate_zero, List.nil_append]`（simp 能进参数里），
   再 `simp only [tickCfgJ]`；`rw [show …]` 在未展开的 `def` 参数上是找不到的。
6. 结尾 `[] ++ W` 要 `List.nil_append`。

### G.3 剩余缺口（精确下一棒）

**(a) ~~进位链~~ 已完成**（`tick_carry_k`），**(b) 一整 tick 也已完成**（`tick_one`）。
`tick_one` 的出口 `0^{j+k} ++ (b+1) :: bs` 正是 `odoInc` 的语义（首个 `< n-1` 位加一、
前面各位归零），所以接下来只差把 `tick_one` 迭代 `n^d - odoVal n ds` 次：

```
theorem tick_loop (hn) (hd) (O) (t : ℕ) (ds) (hds : odoVal n ds + t = n ^ ds.length ...)
```

下面 (a)(b) 原文保留作说明：

```
theorem tick_carry_k (hn : 2 ≤ n) (O) (j k b₂) (hb₂ : b₂ < n) (bs) (buf) :
  orun (k * (3n+3)) (tickCfgJ d n j (replicate k (n-1) ++ b₂ :: bs) buf)
    = tickCfgJ d n (j+k) (b₂ :: bs) buf
```

**(b) 合起来 = 一整 tick**：`tick_carry_k` 后接 `tick_end_step`（`j := j+k`）：

```
orun (k*(3n+3) + (2b + (j+k)(n+1) + 2d + 6))
     (tickCfgJ d n j (replicate k (n-1) ++ b :: bs) buf)          -- b < n-1
   = tickCfgJ d n 0 (replicate (j+k) 0 ++ (b+1) :: bs) (buf ++ [true])
```

**(c) tick 主循环 `tick_run`**：对 `n^d - odoVal n ds` 做**强归纳**（`Nat.strong_induction_on`），
每一步用 (b)（`b < n-1` 支）或「全 `n-1` 且 `bs = []` ⇒ 溢出」支（`odo_wrap_run`）。
单 tick 步数上界 `≤ 8(d+1)(n+1)`，故 `n^d` 个 tick 的总界
`8(d+1)(n+1)·n^d`（比要求的 `4d(n+1)^{d+1}+2` 弱，最终界要靠 `d·(n+1)^{d+1}`
归纳重算；先把**正确性**（走到溢出状态）拿下来，界最后再收紧）。
`odoVal` 侧现成可用：`odoInc_val` + `odoVal_lt` + `odoInc_none`（§13 全绿）。

**(d) 仍缺的算术**：`odoVal n bs = n^len - 1 ⇒ 每位 = n-1`（进位计数 `(n^d-n)/(n-1)`
要用；`omega` 做不了，得用模/整除或对 `odoVal_all_last` 做逆向归纳——
`odoVal_all_last : odoVal n bs + 1 = n^bs.length` 只在全 `n-1` 时成立，
所以该引理应当**先证方向「全 `n-1` ⇒ 值 = n^len-1」**（对 `length` 归纳，用
`odoVal` 的 cons 公式），再证逆向（逐位：若某位 `< n-1` 则值 `< n^len - 1`）。

**(e) `odo_run`/`odo_space`/`odoTM`/`printsExactQueryAt_odo`**：仍按 §C.1 口径，
尾段 `oseq` 拼 `codeEmitOTM (codeTail s)`，**本机不发尾段**（不许写假陈述）。
入口 `tickCfgJ d n 0 (replicate d 0)` 与设置段出口的对位要另做一次带形换算。

## H. 2026-11-30 00:00–00:45 L21g 进度（`ExactBlockOdo.lean`，3 次 commit，EXIT=0）

### H.0 并发警告（重要）
23:54–23:57 有**另一条 L21 线在同一个文件上**提交（`5c04fbb` tick 段单 tick 收口 4 个 error 修掉、
`d957791`、`f7167d1`），我等到它静默 5 分钟后才接手。**下次派活前先看 `subagents list` 的 active。**

### H.1 已入库（全绿、零 sorry，`lake env lean PvsNP/ExactBlockOdo.lean` EXIT=0）

| 名字 | 内容 |
|---|---|
| `tickCost d n bs` | 单 tick 步数（逐块累加：不满块 `2b+2d+6`，每个满块进位 `4n+4`）|
| `replicate_append_self_cons` | `a^j ++ a :: L = a^{j+1} ++ L`（任意类型）|
| `tick_one_zero` | 层 0 进、`j` 个满块进位后在层 `j` 收尾（一次 tick）|
| `tick_one_gen` | **一次 tick（`odoInc` 版）**：`j*(4n+4) + tickCost` 步，值 +1、发一个 `true` |
| `tick_one'` | 层 0 入口版（代价恰 `tickCost`）|
| `tickIter n t bs` | 正向迭代 `f^[t]`（`f bs = (odoInc n bs).getD bs`）+ `tickIter_zero/succ/succ'/bound/length/val/succ_of` |
| `tickSum d n t bs` | `t` 个 tick 的总步数（沿路径累加）|
| **`tick_carry`** | **总 tick 核心**：每位 `< n`、值 `+t < n^k` ⇒ `tickSum` 步后状态 `tickIter n t bs`、缓冲 `+ t` 个 `true` |
| `tickCost_le` / `tickSum_le` | `tickCost ≤ |bs|(4n+4)+2n+2d+6`；`tickSum ≤ t·(同)` |
| `List.eq_replicate_of_forall` | 每位都 `= a` ⇒ 列表 `= a^len` |
| **`odoVal_last_of`** | **值取满**：每位 `< n` 且 值 `+1 = n^k` ⇒ 每位 `= n-1`（补上 §G.7(d) 的逆向缺口）|
| `tick_final` | 全满 `(n-1)^d` ⇒ 最后一步撞空白：`(d-1)(3n+3)+n+(d+2)` 步到 `oQ26`，发 `true :: 1^d ␣` |
| **`tick_segment`** | **tick 段总装**：全 `0` 块型起 `tickSum(n^d−1) + (d-1)(3n+3)+n+(d+2)` 步到 `oQ26`，缓冲 `buf ++ 1^{n^d+d} ␣`（**无尾段**）|
| `odo_oseq_oinit` | `(M.oseq N).oinit x = embL (M.oinit x)` |
| **`odo_oseq_query`** | **出口连接器**：`odoTM d` 若 `K` 步到询问态、缓冲 `1^n␣x1^{n^d+d}␣`，则接 `oseq (codeEmitOTM (codeTail s))` 后（`K+1+|codeTail s|` 步）缓冲 `= codeQuery s x (|x|^d+d)` |

### H.2 还没做的（**没写任何假陈述**）

1. **复制段 `oQ17 → tickCfgJ 0 (0^d)`（`d-1` 轮）**：这是 `odo_run` 唯一的硬缺口。
   形状见 §D.1；每轮 = 消耗 1 格预算 + CD 写 `cH` + C1/C2/C3/C6/CU 复制 `n` 格，
   每轮出口仍 `oQ17`，`g = cC` 时经 `oQ14/oQ24` 进 `oQ20`。
   **有了它 + `odo_setup_run` + `tick_segment` 就立刻有 `odo_run`。**
2. **`odo_run`（≤ `4d(n+1)^{d+1} + 2`）**：步数 = `(4n+7+d) + 复制段 + tickSum + (d-1)(3n+3)+n+(d+2)`。
   tick 侧上界已备（`tickSum_le`，`t ≤ n^d`、块长 `d`）；复制段上界待定（每轮约 `5n+d+2`，`d` 轮）。
3. **`odo_space`（`d(n+2)+1`）**：带宽 = `left.length + 1 + right.length`，沿 §D.4 的带形逐段取 max；
   依赖 1（复制段的带形）。
4. **`tick_carry` 的「进位总数 `(n^d−n)/(n−1)`」**：需「值 = t ⇒ 各位是 `t` 的 `n` 进制展开」
   （即对 `n` 的 div/mod 做归纳，`n ≥ 2`）。本轮**没做**，只做到「总 tick `n^d`」
   （`tick_segment` 里 `n^d` 次 tick 全部落地、缓冲恰 `1^{n^d+d}`）。
5. **`printsExactQueryAt_odo`**：还差 (a) 上面第 1/2 条的整跑（含**任意 `x`** 的 `_gen` 一般化，见 §E）
   与 (b) 把 `odo_oseq_query` 的前提喂进去。**连接器本身已绿**，缺口纯在整跑。

### H.3 接班建议顺序
`oQ17→oQ20 复制段`（先 `d ≥ 2` 的单轮引理，再对轮数归纳）→ `odo_run` → `odo_space` →
`_gen` 一般化（§E 表）→ `printsExactQueryAt_odo`。

### H.4 追加（同轮，`b4d3ff0`）

| 名字 | 内容 |
|---|---|
| `odo_oseq_oinit` | `(M.oseq N).oinit x = embL (M.oinit x)` |
| `odo_oinit_unary` | `(odoTM d).oinit (1^n) = ⟨⟨oQ0 d, [], c1, odoAll (n-1)⟩, []⟩`（接 `odo_setup_run` 用）|
| **`odo_run_via_copy`** | **整跑骨架**：设置段 + 复制段（**假设 `hcopy : orun C (oQ17 态) = tickCfgJ 0 (0^d)`**）+ `tick_segment` ⇒ 到 `oQ26`，缓冲 `1^n ␣ 1^n 1^{n^d+d} ␣`。步数式已写好：`4n+7+d + C + tickSum + (d-1)(3n+3)+n+(d+2)` |
| `odoWidth` / `odoBlk_length` / `odoTail_length` / `odoSuf_length` / **`tickCfgJ_width`** | tick 段带宽 **恰 `d(n+2)+1`**（取等；`j` 个复位块在前、后接 `d-j-1` 个块）|

⇒ 剩余**唯一**硬缺口仍是 **`hcopy`（复制段 `oQ17 → oQ20`）**：
补上它 → `odo_run`；再补 `odo_space` 的逐相位（`tickCfgJ_width` 只是配置点，扫描中途带宽不变但要
「带子长度在移动下不变」的引理）；`_gen`（§E）→ `printsExactQueryAt_odo = odo_oseq_query ∘ odo_run`。

## H.5 追加（L21h 接班，`af81f48`，EXIT=0）：复制段扫描引理已入库

**本轮交给仓库的（全绿）**：

| 名字 | 陈述 | 步数 |
|---|---|---|
| `rep_cons_append` | `replicate k x ++ (x :: R) = replicate (k+1) x ++ R`（通用 `α`） | — |
| `walk15` | `⟨oQ15, l, g, W ++ cH :: b :: t⟩ → ⟨oQ10, cH :: (W.reverse ++ g :: l), b, t⟩`（`g ≠ cH`、`W` 全 `≠ cH`） | `\|W\|+2` |
| `run_oQ13_oQ15` | 同上但入口是 `⟨oQ13, [], cC, W ++ cH :: b :: t⟩`（先吃 `cC` 转 `oQ15`） | `\|W\|+2` |
| `run_oQ16_restore` | `⟨oQ16, replicate k cX ++ (cH :: a :: l0), cX, R⟩ → ⟨oQ17, l0, a, cH :: (replicate (k+1) c1 ++ R)⟩`（`k+1` 格 `cX` 复位成 `c1`） | `k+2` |
| `run_oQ17_cXwalk` | `⟨oQ17, W ++ [cC], cX, R⟩ → ⟨oQ14, [], cC, W.reverse ++ cX :: R⟩`（`W` 全 `cX`） | `\|W\|+2` |

🔴 **订正旧记录**：`run_oQ13_oQ15` 的代价是 **`|W|+2`**（`oQ13` 那一步把 `cC` 推到左边、head 落到 `W[0]`），
不是之前写的 `|W|+3`。`walk15` 同样 `|W|+2`（含撞 `cH` 的那一步）。

**Lean 工程坑（本轮踩到，务必记住）**：
1. **`orun` 的加法方向**：`orun (n+1) c = orun n (ostep c)`，`orun_add` 给出的拆法是
   `orun (a+b) c = orun b (orun a c)` ⇒ 拆 `1 + k` 时**第一条单步在 `ostep` 最里层**；
   拆 `1 + 1` 时两次 `orun_one` 得到 `ostep (ostep c)`，先 rw 的是**内层**。
   拆成 `1 + 1 + 1` 会变成 `orun (1+1) (orun 1 c)`，第二个 `orun_one` 找不到 → 必须先 `norm_num`/再拆。
2. **`(a :: W') ++ X` 不会自动归约**：目标里出现的是**未归约**的 `HAppend`（打印成 `a :: W' ++ X`），
   和引理里的 `a :: (W' ++ X)` 不匹配 ⇒ 单步 `rw` 前必须 `simp only [List.cons_append]`
   （空表情形 `simp only [List.nil_append]`）。
3. `subst h`（`h : a = cX`）会把列表模式变量 `a` **消掉**，后续语句引用 `a` 就报 `unknown identifier`；
   改用 `rw [h]` 只重写目标。
4. `List.replicate 0 x ++ Y` 也要 `simp only [List.replicate_zero, List.nil_append]`；
   `replicate 1 x ++ Y` 需 `List.singleton_append`；`a :: b :: (replicate k ++ R)` 与
   `replicate (k+2) ++ R` 的换形要用 `rep_cons_append`。
5. `simp only [...]` 在**没有可改项**时报硬错 `simp made no progress`（不是 warning）。

**仍未做（下一棒的硬缺口，顺序不变）**：
1. **`copyRound` / `copyLast` / `copySeg_run`（复制段 `oQ17 → oQ20`，`C` 步）** —— §D.1 的 8 相位拆解
   （P1..P8 代价：`1 / |right|+1 / N_j+1 / d+1 / 每次 2i+n+j(n+1)+N_j+d+5 / n+1 / n+1 / 1`，`N_j = d+n+1+j(n+1)`），
   本轮只备好了三块扫描（`run_oQ13_oQ15`、`run_oQ16_restore`、`run_oQ17_cXwalk`）+ 既有的
   `run_O5_X`/`s_O5_h`/`s_C1_*`/`s_CB_*`/`s_CU_*`/`s_CD*`/`s_C2_*`/`s_C3_*`。
   **注意**：`odo_run_via_copy` 里的 `hcopy` 要求终点带 **尾 `c0`**，实际机器终点**没有**尾 `c0`
   ⇒ 不要实例化 `odo_run_via_copy`，要新写 `odo_run`（可用 `orun_pad`/`padRel` 系列把无尾形态接上）。
2. **`odo_run`** 显式步数上界 `≤ 4d(n+1)^{d+1} + 2`（**不能用** `tickSum_le`，它给 `≈4dn^{d+1}+2n^{d+1}` 超界；
   两条可行路线见 §D 记录：进位计数 或 无除法全周期递归）。
3. **`odo_space`**：`tickCfgJ_width` 已有，缺「带长在移动下不变」+ 复制段带形。
4. **`printsExactQueryAt_odo`**：`odo_oseq_query ∘ odo_run`，前提 `d ≥ 1`；任意 `x` 需 §E 的 `_gen` 一般化。
