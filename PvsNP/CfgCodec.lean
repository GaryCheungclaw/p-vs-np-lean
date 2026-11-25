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


/-! ## 四、拆出读写头那一格 -/

/-- 普通格 / 头格串：`left` 按「紧贴头者在前」，头用 `true` 标出。 -/
def mkCells (L : List ℕ) (h : ℕ) (R : List ℕ) : List (ℕ × Bool) :=
  L.map (fun v => (v, false)) ++ ((h, true) :: R.map (fun v => (v, false)))

/-- 按头标拆成 `(左格, 头值, 右格)`；左格保持输入顺序（紧贴头的在前）。 -/
def findHead : List (ℕ × Bool) → Option (List (ℕ × Bool) × ℕ × List (ℕ × Bool))
  | [] => none
  | (v, true) :: t => some ([], v, t)
  | (v, false) :: t => (findHead t).map (fun p => ((v, false) :: p.1, p.2.1, p.2.2))

/-- **拆头**：前缀全是普通格时，拆出来的就是原前缀。 -/
theorem findHead_append : ∀ (A : List (ℕ × Bool)) (h : ℕ) (R : List (ℕ × Bool)),
    (∀ p ∈ A, p.2 = false) → findHead (A ++ (h, true) :: R) = some (A, h, R)
  | [], h, R, _ => by simp [findHead]
  | p :: ps, h, R, hA => by
    obtain ⟨v, b⟩ := p
    have hb : b = false := hA (v, b) (by simp)
    have hps : ∀ q ∈ ps, q.2 = false := fun q hq => hA q (by simp [hq])
    subst hb
    simp only [List.cons_append, findHead, findHead_append ps h R hps, Option.map_some]

theorem findHead_mkCells (L : List ℕ) (h : ℕ) (R : List ℕ) :
    findHead (mkCells L h R) = some (L.map (fun v => (v, false)), h,
      R.map (fun v => (v, false))) := by
  have hA : ∀ p ∈ L.map (fun v => (v, false)), p.2 = false := by
    intro p hp
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
    rfl
  simpa [mkCells] using findHead_append (L.map (fun v => (v, false))) h
    (R.map (fun v => (v, false))) hA

/-! ## 五、整台配置（`Cfg` 层） -/

/-- 把配置写成带子：状态段 + 分隔符 + 格子串。 -/
def encCfgOf {k m : ℕ} (c : Cfg (Fin k) (Fin m)) : List ΓL :=
  encCfg c.state.val
    (mkCells (c.left.map (fun g => g.val)) c.head.val (c.right.map (fun g => g.val)))

/-- 读整台配置：`(状态号, 左格, 头格, 右格)`。 -/
def decCfgOf (n : ℕ) (l : List ΓL) : Option (ℕ × List ℕ × ℕ × List ℕ) :=
  match decCfg n l with
  | none => none
  | some p =>
    match findHead p.2 with
    | none => none
    | some q => some (p.1, q.1.map (fun p => p.1), q.2.1, q.2.2.map (fun p => p.1))

/-- **整台配置往返**（值层面；`Fin` 的具体界限由调用方保证）。 -/
theorem decCfgOf_encCfgOf {k m : ℕ} (c : Cfg (Fin k) (Fin m)) :
    decCfgOf (c.left.length + c.right.length + 1) (encCfgOf c)
      = some (c.state.val, c.left.map (fun g => g.val), c.head.val,
          c.right.map (fun g => g.val)) := by
  have hlen : (mkCells (c.left.map (fun g => g.val)) c.head.val
      (c.right.map (fun g => g.val))).length = c.left.length + c.right.length + 1 := by
    simp [mkCells]
    omega
  have hdec : decCfg (c.left.length + c.right.length + 1) (encCfgOf c)
      = some (c.state.val, mkCells (c.left.map (fun g => g.val)) c.head.val
          (c.right.map (fun g => g.val))) := by
    rw [encCfgOf, show c.left.length + c.right.length + 1
        = (mkCells (c.left.map (fun g => g.val)) c.head.val
            (c.right.map (fun g => g.val))).length from hlen.symm]
    exact decCfg_encCfg _ _
  have hfind := findHead_mkCells (c.left.map (fun g => g.val)) c.head.val
    (c.right.map (fun g => g.val))
  simp only [decCfgOf, hdec, hfind, Option.map_some]
  simp [List.map_map, Function.comp_apply]


/-- **头标唯一**：`mkCells` 出来的格子串里恰好一个 `true`。 -/
theorem countHead_mkCells (L : List ℕ) (h : ℕ) (R : List ℕ) :
    (mkCells L h R).countP (fun p => p.2) = 1 := by
  have h0 : ∀ (M : List ℕ), (M.map (fun v => (v, false))).countP (fun p => p.2) = 0 := by
    intro M
    induction M with
    | nil => simp
    | cons a t ih => simp [ih]
  simp [mkCells, List.countP_append, h0]


/-! ## 六、定宽格子（T3 用，避免「移位机」）

变长格子改值会改变长度，后面全要挪（一步 `O(n²)`，循环 `2^m` 轮直接爆）。这里给**定宽**版本：

```
encCellW W v = o^(v+1) z w^(W - (v+2))      （总长恰好 W）
```

* 值靠数 `o` 的个数读回来（同一个 `decCellC`）；
* 多出来的部分填 `w`（第 4 号符号 = 填充），解码后用 `skipW` 吃掉；
* **改写一格 = 原地写 `W` 个符号，长度不变，永不挪动**。

要求 `v + 2 ≤ W`（`W` 取机器符号数，调用方保证）。
-/

/-- 定宽格子。 -/
def encCellW (W v : ℕ) : List ΓL :=
  List.replicate (v + 1) o ++ (z :: List.replicate (W - (v + 2)) w)

theorem encCellW_length (W v : ℕ) (hv : v + 2 ≤ W) : (encCellW W v).length = W := by
  have h : W - (v + 2) + (v + 2) = W := Nat.sub_add_cancel hv
  simp [encCellW, List.length_append, List.length_replicate]
  omega

theorem encCellW_eq (W v : ℕ) :
    encCellW W v = encCell v ++ List.replicate (W - (v + 2)) w := by
  simp [encCellW, encCell, encU, List.append_assoc]

/-- 吃掉开头的填充符号 `w`。 -/
def skipW : List ΓL → List ΓL
  | [] => []
  | c :: r => if c = w then skipW r else c :: r

theorem skipW_replicate : ∀ (n : ℕ) (r : List ΓL), skipW (List.replicate n w ++ r) = skipW r
  | 0, r => by simp [skipW]
  | n + 1, r => by
    rw [List.replicate_succ, List.cons_append]
    simp [skipW, skipW_replicate n r]

/-- **定宽格子读回来**：值对，填充以 `skipW` 的形式留在尾巴上。 -/
theorem decCellW_encCellW (W v : ℕ) (hv : v + 2 ≤ W) (r : List ΓL) :
    decCell (encCellW W v ++ r)
      = some (v, false, List.replicate (W - (v + 2)) w ++ r) := by
  rw [encCellW_eq, List.append_assoc, decCell_encCell]


/-- 定宽头格：`o^(v+1) x w^(W-(v+2))`。 -/
def encHeadW (W v : ℕ) : List ΓL :=
  List.replicate (v + 1) o ++ (x :: List.replicate (W - (v + 2)) w)

/-- 定宽格子串。 -/
def encCellsW (W : ℕ) : List (ℕ × Bool) → List ΓL
  | [] => []
  | (v, h) :: t => (if h then encHeadW W v else encCellW W v) ++ encCellsW W t

/-- 读 `n` 个定宽格子（每格读完用 `skipW` 吃掉填充）。 -/
def decCellsAuxW : ℕ → List ΓL → Option (List (ℕ × Bool) × List ΓL)
  | 0, l => some ([], skipW l)
  | n + 1, l =>
    match decCell l with
    | none => none
    | some p =>
      match decCellsAuxW n (skipW p.2.2) with
      | none => none
      | some q => some ((p.1, p.2.1) :: q.1, q.2)

/-- `skipW` 不动没有前导 `w` 的串。 -/
theorem skipW_eq_self : ∀ (r : List ΓL), (∀ c ∈ r.take 1, c ≠ w) → skipW r = r
  | [], _ => by simp [skipW]
  | c :: t, h => by
    have hc : c ≠ w := h c (by simp)
    simp [skipW, hc]

theorem skipW_skipW : ∀ (l : List ΓL), skipW (skipW l) = skipW l
  | [] => by simp [skipW]
  | c :: t => by
    by_cases hc : c = w
    · simp [skipW, hc, skipW_skipW t]
    · simp [skipW, hc]

theorem skipW_encCellsW_cons (W : ℕ) (p : ℕ × Bool) (t : List (ℕ × Bool)) (r : List ΓL) :
    skipW (encCellsW W (p :: t) ++ r) = encCellsW W (p :: t) ++ r := by
  obtain ⟨v, h⟩ := p
  cases h with
  | false =>
    simp [encCellsW, encCellW, skipW, o, w, List.replicate_succ, List.cons_append]
  | true =>
    simp [encCellsW, encHeadW, skipW, o, w, List.replicate_succ, List.cons_append]

theorem decCellsAuxW_encCellsW (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)) (r : List ΓL),
      (∀ v ∈ vs, v.1 + 2 ≤ W) →
      decCellsAuxW vs.length (encCellsW W vs ++ r) = some (vs, skipW r)
  | [], r, _ => by simp [encCellsW, decCellsAuxW]
  | (v, h) :: t, r, hW => by
    have hv : v + 2 ≤ W := hW (v, h) (by simp)
    have hWt : ∀ q ∈ t, q.1 + 2 ≤ W := fun q hq => hW q (by simp [hq])
    have hsplit : encCellsW W ((v, h) :: t) ++ r
        = (if h then encHeadW W v else encCellW W v) ++ (encCellsW W t ++ r) := by
      simp [encCellsW, List.append_assoc]
    rw [hsplit, List.length_cons]
    cases h with
    | false =>
      simp only [Bool.false_eq_true, if_false, decCellsAuxW]
      rw [decCellW_encCellW W v hv]
      dsimp only
      rw [skipW_replicate]
      cases t with
      | nil => simp [encCellsW, decCellsAuxW, skipW_skipW]
      | cons p t' =>
        rw [skipW_encCellsW_cons, decCellsAuxW_encCellsW W (p :: t') r hWt]
    | true =>
      simp only [if_true, decCellsAuxW]
      have hx : decCell (encHeadW W v ++ (encCellsW W t ++ r))
          = some (v, true, List.replicate (W - (v + 2)) w ++ (encCellsW W t ++ r)) := by
        rw [show encHeadW W v = encHead v ++ List.replicate (W - (v + 2)) w from by
          simp [encHeadW, encHead, List.append_assoc]]
        rw [List.append_assoc, decCell_encHead]
      rw [hx]
      dsimp only
      rw [skipW_replicate]
      cases t with
      | nil => simp [encCellsW, decCellsAuxW, skipW_skipW]
      | cons p t' =>
        rw [skipW_encCellsW_cons, decCellsAuxW_encCellsW W (p :: t') r hWt]

/-! ## 七、定宽整台配置：`<状态格> s <格子串>` -/

/-- 定宽配置：状态格（定宽）+ 分隔符 + 格子串（定宽）。 -/
def encCfgW (W q : ℕ) (vs : List (ℕ × Bool)) : List ΓL :=
  encCellW W q ++ (s :: encCellsW W vs)

/-- 读定宽配置（燃料 = 格子数）。 -/
def decCfgW (W n : ℕ) (l : List ΓL) : Option (ℕ × List (ℕ × Bool)) :=
  match decCell l with
  | none => none
  | some p =>
    match skipW p.2.2 with
    | [] => none
    | c :: r => if c = s then
        match decCellsAuxW n r with
        | none => none
        | some q => some (p.1, q.1)
      else none

/-- **定宽配置往返**。 -/
theorem decCfgW_encCfgW (W q : ℕ) (vs : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hvs : ∀ v ∈ vs, v.1 + 2 ≤ W) :
    decCfgW W vs.length (encCfgW W q vs) = some (q, vs) := by
  have hq2 : decCell (encCfgW W q vs)
      = some (q, false, List.replicate (W - (q + 2)) w ++ (s :: encCellsW W vs)) := by
    rw [encCfgW]
    exact decCellW_encCellW W q hq (s :: encCellsW W vs)
  have hskip : skipW (List.replicate (W - (q + 2)) w ++ (s :: encCellsW W vs))
      = s :: encCellsW W vs := by
    rw [skipW_replicate]
    simp [skipW, s, w]
  have hcells := decCellsAuxW_encCellsW W vs [] hvs
  simp only [decCfgW, hq2, hskip]
  simp only [s, w, if_true, List.append_nil]
  have hc : decCellsAuxW vs.length (encCellsW W vs) = some (vs, []) := by
    simpa [skipW] using hcells
  rw [hc]

/-- 定宽头格长度。 -/
theorem encHeadW_length (W v : ℕ) (hv : v + 2 ≤ W) : (encHeadW W v).length = W := by
  have h : W - (v + 2) + (v + 2) = W := Nat.sub_add_cancel hv
  simp [encHeadW, List.length_append, List.length_replicate]
  omega

/-- 定宽格子串长度：每格恰好 `W`。 -/
theorem encCellsW_length (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (∀ v ∈ vs, v.1 + 2 ≤ W) →
      (encCellsW W vs).length = W * vs.length
  | [], _ => by simp [encCellsW]
  | (v, h) :: t, hW => by
    have hv : v + 2 ≤ W := hW (v, h) (by simp)
    have hWt : ∀ q ∈ t, q.1 + 2 ≤ W := fun q hq => hW q (by simp [hq])
    have ih := encCellsW_length W t hWt
    have hcell : (if h then encHeadW W v else encCellW W v).length = W := by
      cases h with
      | false => exact encCellW_length W v hv
      | true => exact encHeadW_length W v hv
    simp [encCellsW, hcell, ih, List.length_cons]
    ring

/-- 定宽整台配置的长度：状态格 `W` + 分隔符 1 + 格子串。 -/
theorem encCfgW_length (W q : ℕ) (vs : List (ℕ × Bool))
    (hq : q + 2 ≤ W) (hvs : ∀ v ∈ vs, v.1 + 2 ≤ W) :
    (encCfgW W q vs).length = W + 1 + W * vs.length := by
  simp [encCfgW, encCellW_length W q hq, encCellsW_length W vs hvs, List.length_cons]
  ring

/-- 普通定宽格子里没有 `x`（`x` 只用来标头）。 -/
theorem x_not_mem_encCellW (W v : ℕ) : x ∉ encCellW W v := by
  simp [encCellW, o, z, w, x]

/-- 全是普通格的格子串里没有 `x`。 -/
theorem x_not_mem_encCellsW (W : ℕ) :
    ∀ (vs : List (ℕ × Bool)), (∀ p ∈ vs, p.2 = false) → x ∉ encCellsW W vs
  | [], _ => by simp [encCellsW]
  | (v, h) :: t, hfalse => by
    have hh : h = false := hfalse (v, h) (by simp)
    have ht : ∀ p ∈ t, p.2 = false := fun p hp => hfalse p (by simp [hp])
    subst hh
    simp only [encCellsW, Bool.false_eq_true, if_false, List.mem_append, not_or]
    exact ⟨x_not_mem_encCellW W v, x_not_mem_encCellsW W t ht⟩

#print axioms PvsNP.Lookup.CfgCodec.x_not_mem_encCellsW
#print axioms PvsNP.Lookup.CfgCodec.encCfgW_length
#print axioms PvsNP.Lookup.CfgCodec.decCellsAuxW_encCellsW
#print axioms PvsNP.Lookup.CfgCodec.decCellW_encCellW
#print axioms PvsNP.Lookup.CfgCodec.countHead_mkCells
#print axioms PvsNP.Lookup.CfgCodec.decCellC_encCell
#print axioms PvsNP.Lookup.CfgCodec.decCellsAux_encCells
#print axioms PvsNP.Lookup.CfgCodec.decCfg_encCfg
#print axioms PvsNP.Lookup.CfgCodec.decCfgOf_encCfgOf

end CfgCodec
end Lookup
end PvsNP
