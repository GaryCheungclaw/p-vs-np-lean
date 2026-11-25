import PvsNP.LookupTM

/-!
# 配置在带子上的编码（T3 的前置）

`LookupTM.lean` 的字母表 `ΓL = Fin 5`（`z=0` 空白/终止、`o=1` 一元记号、`s=2` 分隔符、
`x=3` 头部标记、`w=4` 已处理记号）。本文件把**一整台机器的配置**写进带子：

```
encCfg q cells = <状态段 encU q> s <格子...>
```

* 普通格子 `encCell v = encU v = o^(v+1) z`
* 读写头所在格子 `encHead v = o^(v+1) x`（唯一的 `x` 就是头）

解回来得到「状态号 + `(值, 是否头)` 的列表」，唯一 `x` 的位置再拆成 left / head / right。

判据：零报错、零 sorry、无新 axiom。
-/

namespace PvsNP
namespace Lookup
namespace CfgCodec

/-! ## 一、单格 -/

/-- 普通格子：`o^(v+1) z`（与 `encU` 同规约）。 -/
def encCell (v : ℕ) : List ΓL := encU v

/-- 头所在格子：`o^(v+1) x`。 -/
def encHead (v : ℕ) : List ΓL := List.replicate (v + 1) o ++ [x]

/-- 读一格（原始计数 = `v+1`）。 -/
def decCellC : List ΓL → Option (ℕ × Bool × List ΓL)
  | [] => none
  | c :: r =>
    if c = o then
      match decCellC r with
      | none => none
      | some p => some (p.1 + 1, p.2.1, p.2.2)
    else if c = z then some (0, false, r)
    else if c = x then some (0, true, r)
    else none

theorem decCellC_encCell : ∀ (v : ℕ) (r : List ΓL),
    decCellC (encCell v ++ r) = some (v + 1, false, r)
  | 0, r => by simp [encCell, encU, decCellC, z, o]
  | v + 1, r => by
    have h : encCell (v + 1) ++ r = o :: (encCell v ++ r) := by
      simp [encCell, encU, List.replicate_succ, List.cons_append]
    rw [h]
    simp [decCellC, o, decCellC_encCell v r]

theorem decCellC_encHead : ∀ (v : ℕ) (r : List ΓL),
    decCellC (encHead v ++ r) = some (v + 1, true, r)
  | 0, r => by simp [encHead, decCellC, z, o, x]
  | v + 1, r => by
    have h : encHead (v + 1) ++ r = o :: (encHead v ++ r) := by
      simp [encHead, List.replicate_succ, List.cons_append]
    rw [h]
    simp [decCellC, o, decCellC_encHead v r]

/-- 读一格，返回 `(值, 是否头, 剩下的)`。 -/
def decCell (l : List ΓL) : Option (ℕ × Bool × List ΓL) :=
  match decCellC l with
  | none => none
  | some p => some (p.1 - 1, p.2.1, p.2.2)

theorem decCell_encCell (v : ℕ) (r : List ΓL) :
    decCell (encCell v ++ r) = some (v, false, r) := by
  simp [decCell, decCellC_encCell]

theorem decCell_encHead (v : ℕ) (r : List ΓL) :
    decCell (encHead v ++ r) = some (v, true, r) := by
  simp [decCell, decCellC_encHead]

/-! ## 二、一串格子（带燃料的解析） -/

/-- 写一串格子（`h = true` 的那格用 `x` 收尾）。 -/
def encCells : List (ℕ × Bool) → List ΓL
  | [] => []
  | (v, h) :: t => (if h then encHead v else encCell v) ++ encCells t

/-- 读 `n` 格（`n` 是燃料，避免终止性纠缠）。 -/
def decCellsAux : ℕ → List ΓL → Option (List (ℕ × Bool) × List ΓL)
  | 0, l => some ([], l)
  | n + 1, l =>
    match decCell l with
    | none => none
    | some p =>
      match decCellsAux n p.2.2 with
      | none => none
      | some q => some ((p.1, p.2.1) :: q.1, q.2)

theorem decCellsAux_encCells : ∀ (vs : List (ℕ × Bool)) (r : List ΓL),
    decCellsAux vs.length (encCells vs ++ r) = some (vs, r)
  | [], r => by simp [encCells, decCellsAux]
  | (v, h) :: t, r => by
    have hsplit : encCells ((v, h) :: t) ++ r
        = (if h then encHead v else encCell v) ++ (encCells t ++ r) := by
      simp [encCells, List.append_assoc]
    rw [hsplit, List.length_cons]
    cases h with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      simp only [decCellsAux, decCell_encCell]
      rw [decCellsAux_encCells t r]
    | true =>
      simp only [if_true]
      simp only [decCellsAux, decCell_encHead]
      rw [decCellsAux_encCells t r]

/-! ## 三、整台配置：`<状态段> s <格子...>` -/

/-- 把配置写成带子：状态段 + 分隔符 + 格子串。 -/
def encCfg (q : ℕ) (vs : List (ℕ × Bool)) : List ΓL :=
  encU q ++ (s :: encCells vs)

/-- 读状态段。 -/
def decState (l : List ΓL) : Option (ℕ × List ΓL) := decU l

theorem decState_encU (q : ℕ) (r : List ΓL) : decState (encU q ++ r) = some (q, r) :=
  decU_encU q r

/-- 读整台配置（燃料 = 格子数）。 -/
def decCfg (n : ℕ) (l : List ΓL) : Option (ℕ × List (ℕ × Bool)) :=
  match decState l with
  | none => none
  | some p =>
    match p.2 with
    | [] => none
    | c :: r => if c = s then
        match decCellsAux n r with
        | none => none
        | some q => some (p.1, q.1)
      else none

theorem decCfg_encCfg (q : ℕ) (vs : List (ℕ × Bool)) :
    decCfg vs.length (encCfg q vs) = some (q, vs) := by
  have hcell : decCellsAux vs.length (encCells vs) = some (vs, []) := by
    simpa using decCellsAux_encCells vs []
  simp [decCfg, encCfg, decState_encU, s, hcell]


/-! ## 四、整台配置（`Cfg` 层）：编码 + 状态段/格子段的往返

已经证好的两块：

* `decCfg_encCfg`：`<状态段> s <格子串>` 读回来就是 `(状态号, 格子串)`；
* `decCellsAux_encCells`：格子串读回来就是原来那串 `(值, 是否头)`。

还差一块：按唯一的 `true` 把头标的位置拆成 `left / head / right`。定义写好了（`mkCells`），
但「拆」那一侧的归纳证明卡在燃料（fuel）的加法结合律上，换 `findIdx? + take/drop` 的写法更省事，
下一轮再做。**这一块不影响 T2/T5 已证的东西**，只影响「机器怎么在编码上找到读写头那格」。
-/

/-- 普通格 / 头格串：`left` 按「紧贴头者在前」，头用 `true` 标出。 -/
def mkCells (L : List ℕ) (h : ℕ) (R : List ℕ) : List (ℕ × Bool) :=
  L.map (fun v => (v, false)) ++ ((h, true) :: R.map (fun v => (v, false)))

/-- 把配置写成带子：状态段 + 分隔符 + 格子串。 -/
def encCfgOf {k m : ℕ} (c : Cfg (Fin k) (Fin m)) : List ΓL :=
  encCfg c.state.val
    (mkCells (c.left.map (fun g => g.val)) c.head.val (c.right.map (fun g => g.val)))

theorem encCfgOf_step {k m : ℕ} (c : Cfg (Fin k) (Fin m)) :
    decCfg (c.left.length + c.right.length + 1) (encCfgOf c)
      = some (c.state.val,
          mkCells (c.left.map (fun g => g.val)) c.head.val (c.right.map (fun g => g.val))) := by
  have hlen : (mkCells (c.left.map (fun g => g.val)) c.head.val
      (c.right.map (fun g => g.val))).length = c.left.length + c.right.length + 1 := by
    simp [mkCells]
    omega
  rw [encCfgOf, show c.left.length + c.right.length + 1
      = (mkCells (c.left.map (fun g => g.val)) c.head.val
          (c.right.map (fun g => g.val))).length from hlen.symm]
  exact decCfg_encCfg _ _

#print axioms PvsNP.Lookup.CfgCodec.decCellC_encCell
#print axioms PvsNP.Lookup.CfgCodec.decCellsAux_encCells
#print axioms PvsNP.Lookup.CfgCodec.decCfg_encCfg
#print axioms PvsNP.Lookup.CfgCodec.encCfgOf_step

end CfgCodec
end Lookup
end PvsNP
