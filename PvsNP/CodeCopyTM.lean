import PvsNP.SpaceAccount

/-!
# T6 · 表常驻复制机（`CodeCopyTM`）

解释器要在**同一条带子上**同时拥有
1. 「常驻的表」（转移表，随时可查），与
2. 「可用的工作区」（原输入 + 计数器，读写头在里面跑）。

本文件造一台**纯复制、零算术**的机器 `copyTM`，把表所在的那一段变成
「原件 + 副本」并排的两份，且**不碰右边的输入**。

## 为什么不是「搬到右边」

单带机上把一段长 `L` 的块整体搬到距离 `n` 处，最坏要 `Θ(L·n)` 步（每个符号都得来回走）。
那样「耗时线性」就不再成立。要做到**严格线性**，复制只能发生在**紧邻的格子里**：

* 表段在带上按**稀疏布局**写成 `pad bs`：每个符号后面留一格空白，
  即 `s₁ _ s₂ _ … s_L _`（这段空白由 T1 的布局预留，不额外占空间）；
* 机器从左到右走一趟，把每对里的「空位」填成左边那个符号：

```
pad  bs = [s₁, _, s₂, _, …, s_L, _]
dense bs = [s₁, s₁, s₂, s₂, …, s_L, s_L]
```

填完之后同一段里同时有**两份完整可读的表**（偶数格 = 原件、奇数格 = 副本），
而右边的 `cSep :: x`（分隔符 + 原输入）**一格都没动**。
所以「表常驻 + 工作区可用」与「原输入没被破坏」同时成立，步数恰好 `2L + 1`，
**空间一点没涨**（`|pad bs| = |dense bs|`）。

## 交付

* `copyTM`：3 个工作状态（`0` 走、`1` 拿着 false、`2` 拿着 true）+ 接受/拒绝。
* `copyTM_run`（**主定理**）：`2·|bs| + 1` 步后是接受态，
  带上是 `denseRev bs ++ L`（左）/`cSep`（头）/`x`（右）。
* `copyTM_content`：带子内容 = `dense bs ++ cSep :: x` —— 副本完整、输入未动。
* `selCopyOdd (dense bs) = bs`：副本按「每两格取第二格」读回来正是原块。
* `copyTM_space`：复制前后 `Cfg.space` 不变。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace Copy

/-! ## 一、字母表与布局 -/

/-- 复制机字母表：`0` 空白、`1` 位 false、`2` 位 true、`3` 分隔符。 -/
abbrev CA : Type := Fin 4

/-- 空白（= 稀疏布局里的「预留空位」）。 -/
def cBl : CA := 0
/-- 位 `false`。 -/
def cF : CA := 1
/-- 位 `true`。 -/
def cT : CA := 2
/-- 表段与工作区之间的分隔符。 -/
def cSep : CA := 3

/-- 位 → 符号。 -/
def symOf : Bool → CA
  | false => cF
  | true => cT

/-- 符号 → 位（只有 `cT` 是 `true`）。 -/
def bitOf (g : CA) : Bool := decide (g = cT)

theorem bitOf_symOf (b : Bool) : bitOf (symOf b) = b := by
  cases b <;> decide

/-- 稀疏布局：每个符号后面跟一格空白。 -/
def pad : List Bool → List CA
  | [] => []
  | b :: bs => symOf b :: cBl :: pad bs

/-- 稠密布局：每个符号重复两遍。 -/
def dense : List Bool → List CA
  | [] => []
  | b :: bs => symOf b :: symOf b :: dense bs

/-- 从右往左的稠密布局（对应读写头左侧的 zipper）。 -/
def denseRev : List Bool → List CA
  | [] => []
  | b :: bs => denseRev bs ++ [symOf b, symOf b]

theorem denseRev_reverse (bs : List Bool) : (denseRev bs).reverse = dense bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show (denseRev bs ++ [symOf b, symOf b]).reverse = symOf b :: symOf b :: dense bs
    rw [List.reverse_append, ih]
    rfl

theorem pad_length (bs : List Bool) : (pad bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [pad, ih, Nat.mul_succ]

theorem dense_length (bs : List Bool) : (dense bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [dense, ih, Nat.mul_succ]

/-! ## 二、机器 -/

/-- 状态：`0` 扫描、`1` 拿着 false、`2` 拿着 true、`3` 接受、`4` 拒绝。 -/
def hold : Bool → Fin 5
  | false => 1
  | true => 2

/-- 接受态。 -/
def stAcc : Fin 5 := 3

/-- **复制机**：走一趟，把 `s _` 填成 `s s`；碰到空白/分隔符就停（接受）。

转移表里只有 `Fin 4` 的相等判断，**没有任何算术**。 -/
def copyTM : TM (Fin 5) CA where
  start := 0
  accept := stAcc
  reject := 4
  blank := cBl
  inp := symOf
  δ := fun q g =>
    if q.val = 0 then
      if g = cF then (hold false, g, Dir.right)
      else if g = cT then (hold true, g, Dir.right)
      else (stAcc, g, Dir.stay)
    else if q.val = 1 then (0, cF, Dir.right)
    else if q.val = 2 then (0, cT, Dir.right)
    else (q, g, Dir.stay)

/-- 复制机的初始格局：头在稀疏表段的第一个符号上，右边是分隔符 + 原输入。 -/
def initCfg (bs : List Bool) (x : List CA) : Cfg (Fin 5) CA :=
  Cfg.mk (0 : Fin 5) [] ((pad bs ++ cSep :: x).headD cBl) ((pad bs ++ cSep :: x).tail)

theorem headD_cons_tail (l : List CA) (d : CA) (h : l ≠ []) : l.headD d :: l.tail = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

theorem initCfg_content (bs : List Bool) (x : List CA) :
    (initCfg bs x).content = pad bs ++ cSep :: x := by
  simp only [initCfg, Cfg.content, List.reverse_nil, List.nil_append]
  exact headD_cons_tail (pad bs ++ cSep :: x) cBl (by simp)

/-! ## 三、单步语义 -/

theorem halted_zero (l : List CA) (g : CA) (r : List CA) :
    ¬ copyTM.halted (Cfg.mk (0 : Fin 5) l g r) := by
  intro h
  rw [TM.halted] at h
  rcases h with h | h
  · exact absurd h (by simp [copyTM, stAcc])
  · exact absurd h (by simp [copyTM])

theorem halted_hold (b : Bool) (l : List CA) (g : CA) (r : List CA) :
    ¬ copyTM.halted (Cfg.mk (hold b) l g r) := by
  intro h
  rw [TM.halted] at h
  rcases h with h | h <;> cases b <;>
    exact absurd h (by simp [copyTM, stAcc, hold])

/-- 状态 0、读到 `cF`：右移，转「拿着 false」。 -/
theorem step_zero_false (l : List CA) (r : List CA) :
    copyTM.step (Cfg.mk (0 : Fin 5) l cF r) =
      Cfg.mk (hold false) (cF :: l) (r.headD cBl) r.tail := by
  have hnh := halted_zero l cF r
  rw [TM.step, if_neg hnh]
  cases r <;> rfl

/-- 状态 0、读到 `cT`：右移，转「拿着 true」。 -/
theorem step_zero_true (l : List CA) (r : List CA) :
    copyTM.step (Cfg.mk (0 : Fin 5) l cT r) =
      Cfg.mk (hold true) (cT :: l) (r.headD cBl) r.tail := by
  have hnh := halted_zero l cT r
  rw [TM.step, if_neg hnh]
  cases r <;> rfl

/-- 状态 0、读到分隔符：原地接受。 -/
theorem step_zero_sep (l : List CA) (r : List CA) :
    copyTM.step (Cfg.mk (0 : Fin 5) l cSep r) = Cfg.mk stAcc l cSep r := by
  have hnh := halted_zero l cSep r
  rw [TM.step, if_neg hnh]
  cases r <;> rfl

/-- 状态「拿着 false」：写 `cF`、右移、回状态 0。 -/
theorem step_hold_false (l : List CA) (g : CA) (r : List CA) :
    copyTM.step (Cfg.mk (hold false) l g r) =
      Cfg.mk (0 : Fin 5) (cF :: l) (r.headD cBl) r.tail := by
  have hnh := halted_hold false l g r
  rw [TM.step, if_neg hnh]
  cases r <;> rfl

/-- 状态「拿着 true」：写 `cT`、右移、回状态 0。 -/
theorem step_hold_true (l : List CA) (g : CA) (r : List CA) :
    copyTM.step (Cfg.mk (hold true) l g r) =
      Cfg.mk (0 : Fin 5) (cT :: l) (r.headD cBl) r.tail := by
  have hnh := halted_hold true l g r
  rw [TM.step, if_neg hnh]
  cases r <;> rfl

/-! ## 四、两格一小循环 -/

/-- 处理一个「符号 + 空位」对：走两格，左上下文多出两份该符号。 -/
theorem two_steps (b : Bool) (L : List CA) (rest : List CA) :
    copyTM.run 2 (Cfg.mk (0 : Fin 5) L (symOf b) (cBl :: rest)) =
      Cfg.mk (0 : Fin 5) (symOf b :: symOf b :: L) (rest.headD cBl) rest.tail := by
  cases b
  · show copyTM.step (copyTM.step (Cfg.mk (0 : Fin 5) L cF (cBl :: rest))) = _
    rw [step_zero_false, step_hold_false]
    simp [symOf]
  · show copyTM.step (copyTM.step (Cfg.mk (0 : Fin 5) L cT (cBl :: rest))) = _
    rw [step_zero_true, step_hold_true]
    simp [symOf]

/-! ## 五、主定理：`2·|bs|` 步走完稀疏块 -/

/-- **扫描主引理**：从稀疏块的第一个符号出发，`2·|bs|` 步后走完整段，
左上下文是稠密布局（逆序），状态回到 `0`，头停在 `rest` 的第一格。 -/
theorem run_pad (bs : List Bool) (L : List CA) (rest : List CA) :
    copyTM.run (2 * bs.length)
        (Cfg.mk (0 : Fin 5) L ((pad bs ++ rest).headD cBl) (pad bs ++ rest).tail) =
      Cfg.mk (0 : Fin 5) (denseRev bs ++ L) (rest.headD cBl) rest.tail := by
  induction bs generalizing L rest with
  | nil => rfl
  | cons b bs ih =>
    have e : 2 * (b :: bs).length = 2 + 2 * bs.length := by
      simp only [List.length_cons]; omega
    rw [e, TM.run_add]
    show copyTM.run (2 * bs.length)
        (copyTM.run 2 (Cfg.mk (0 : Fin 5) L (symOf b) (cBl :: (pad bs ++ rest)))) = _
    rw [two_steps b L (pad bs ++ rest)]
    rw [ih (symOf b :: symOf b :: L) rest]
    simp [denseRev]

/-! ## 六、收尾一步 + 主定理 -/

/-- **T6 主定理**：`2·|bs| + 1` 步后机器在**接受态**，带上是
`denseRev bs ++ L`（头左侧）/ `cSep`（头格）/ `x`（头右侧，**原样未动**）。 -/
theorem copyTM_run (bs : List Bool) (L x : List CA) :
    copyTM.run (2 * bs.length + 1)
        (Cfg.mk (0 : Fin 5) L ((pad bs ++ cSep :: x).headD cBl) (pad bs ++ cSep :: x).tail) =
      Cfg.mk stAcc (denseRev bs ++ L) cSep x := by
  rw [TM.run_add]
  rw [show copyTM.run (2 * bs.length)
      (Cfg.mk (0 : Fin 5) L ((pad bs ++ cSep :: x).headD cBl) (pad bs ++ cSep :: x).tail)
      = Cfg.mk (0 : Fin 5) (denseRev bs ++ L) cSep x from run_pad bs L (cSep :: x)]
  show copyTM.step (Cfg.mk (0 : Fin 5) (denseRev bs ++ L) cSep x) = _
  rw [step_zero_sep]

/-- **接受**：同一台机器从空左侧出发，`2·|bs| + 1` 步后停在接受态。 -/
theorem copyTM_accepts (bs : List Bool) (x : List CA) :
    copyTM.run (2 * bs.length + 1) (initCfg bs x) = Cfg.mk stAcc (denseRev bs) cSep x ∧
      copyTM.halted (Cfg.mk stAcc (denseRev bs) cSep x) := by
  have h : initCfg bs x =
      Cfg.mk (0 : Fin 5) [] ((pad bs ++ cSep :: x).headD cBl) ((pad bs ++ cSep :: x).tail) := rfl
  refine ⟨?_, Or.inl rfl⟩
  rw [h, copyTM_run]
  simp

/-! ## 七、副本完整性：两格取一格读回来就是原块 -/

/-- 从稠密副本里读「每两格的第二格」。 -/
def selCopyOdd : List CA → List Bool
  | _ :: a :: r => bitOf a :: selCopyOdd r
  | _ => []

/-- **副本完整**：填好的段里，奇数格逐字拼回来就是原块。 -/
theorem selCopyOdd_dense (bs : List Bool) : selCopyOdd (dense bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show bitOf (symOf b) :: selCopyOdd (dense bs) = b :: bs
    rw [bitOf_symOf, ih]

/-- 偶数格（原件）同样拼回原块。 -/
def selCopyEven : List CA → List Bool
  | a :: _ :: r => bitOf a :: selCopyEven r
  | _ => []

theorem selCopyEven_dense (bs : List Bool) : selCopyEven (dense bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show bitOf (symOf b) :: selCopyEven (dense bs) = b :: bs
    rw [bitOf_symOf, ih]

/-- **带子内容**：复制后整条带 = `dense bs ++ cSep :: x` ——
表段两份完整、分隔符和原输入一字未改。 -/
theorem copyTM_content (bs : List Bool) (x : List CA) :
    (copyTM.run (2 * bs.length + 1) (initCfg bs x)).content = dense bs ++ cSep :: x := by
  have h : initCfg bs x =
      Cfg.mk (0 : Fin 5) [] ((pad bs ++ cSep :: x).headD cBl) ((pad bs ++ cSep :: x).tail) := rfl
  rw [h, copyTM_run]
  simp [Cfg.content, denseRev_reverse]

/-! ## 八、空间：复制前后不变 -/

/-- **空间不涨**：复制只是把空位填满，`dense` 与 `pad` 一样长。 -/
theorem copyTM_space (bs : List Bool) (x : List CA) :
    (copyTM.run (2 * bs.length + 1) (initCfg bs x)).space = (initCfg bs x).space := by
  have h : initCfg bs x =
      Cfg.mk (0 : Fin 5) [] ((pad bs ++ cSep :: x).headD cBl) ((pad bs ++ cSep :: x).tail) := rfl
  rw [h, copyTM_run, ← Cfg.length_content, ← Cfg.length_content]
  have hleft : (Cfg.mk stAcc (denseRev bs ++ []) cSep x).content = dense bs ++ cSep :: x := by
    simp [Cfg.content, denseRev_reverse]
  have hright : (Cfg.mk (0 : Fin 5) [] ((pad bs ++ cSep :: x).headD cBl)
      ((pad bs ++ cSep :: x).tail)).content = pad bs ++ cSep :: x := by
    simp only [Cfg.content, List.reverse_nil, List.nil_append]
    exact headD_cons_tail (pad bs ++ cSep :: x) cBl (by simp)
  simp only [hleft, hright, List.length_append, List.length_cons, dense_length, pad_length]

end Copy
end PvsNP

#print axioms PvsNP.Copy.run_pad
#print axioms PvsNP.Copy.copyTM_run
#print axioms PvsNP.Copy.copyTM_content
#print axioms PvsNP.Copy.selCopyOdd_dense
#print axioms PvsNP.Copy.selCopyEven_dense
#print axioms PvsNP.Copy.copyTM_space
