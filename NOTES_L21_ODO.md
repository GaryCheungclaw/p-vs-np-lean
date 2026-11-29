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
