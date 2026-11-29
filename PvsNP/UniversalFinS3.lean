import PvsNP.UniversalFinS2

/-!
# L22 · 第 3 段：重编码收尾 / 行相位 / 整步

本文件在 `UnivFinS2` 之上交：

* **§1 `writeBits_go`**（S2 §3.2 卡住的那条）：陈述改成「已写 `written` / 未写 `taken`」
  的**结构归纳**（对 `taken` 归纳），把 `j` 从陈述里消掉，于是没有 `Fin` 证明依赖 `j`
  的 `motive is not type correct` 问题。推论 `refixTM_run`（`|定宽码|+1` 步）与空间账。
* **§2 行相位 `skipRowsTM`**（S2 §2.5 方案 (a)）：行块之间用**两格空白**分隔，
  「跳一行」= 走到连续两格空白，不需要数项数；只有行数 `k` 要计数（`2k` 个状态）。

判据：零 sorry / 零 admit / 零新 axiom；不改任何已存在 `.lean`。
-/

set_option linter.unusedSectionVars false

namespace PvsNP
namespace UnivFinS3

open PvsNP.UnivFinS1
open PvsNP.UnivFinS2

/-- 格局外延（`Cfg` 没自动生 `ext`）。 -/
theorem cfg_ext {Q Γ : Type} {c d : Cfg Q Γ} (h1 : c.state = d.state) (h2 : c.left = d.left)
    (h3 : c.head = d.head) (h4 : c.right = d.right) : c = d := by
  obtain ⟨s, l, h, r⟩ := c
  obtain ⟨s', l', h', r'⟩ := d
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

/-! ## §1 `writeBits_go`：写常数位串的多步引理 -/

/-- **一步（按 `bs[j]?` 表述）**：状态 `3+j` 写下 `bs[j]` 并右移。
（比 S2 的 `writeBits_step` 好用：结论只依赖 `bs[j]? = some b`，不必碰 `getElem` 证明。） -/
theorem writeBits_step_of_getElem? (bs : List Bool) (j : ℕ) (hj : j < bs.length) (b : Bool)
    (hb : bs[j]? = some b) (l : List (Option Bool)) (a c' : Option Bool)
    (r' : List (Option Bool)) :
    (writeBitsTM bs).step ⟨⟨3 + j, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨3 + j + 1, by omega⟩, some b :: l, c', r'⟩ := by
  have hh : ¬ (writeBitsTM bs).halted ⟨⟨3 + j, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, writeBitsTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [if_neg hh]
  rw [show (writeBitsTM bs).δ ⟨3 + j, by omega⟩ a
        = (⟨3 + j + 1, by omega⟩, some b, Dir.right) from by
    simp only [writeBitsTM]
    rw [dite_eq_left (show 3 + j < 3 + bs.length ∧ 3 ≤ 3 + j from ⟨by omega, by omega⟩)]
    simp only [Nat.add_sub_cancel_left]
    simp only [hb]]
  simp only [TM.move]

/-- **结构版 `writeBits_go`**：`bs = written ++ taken` 时，从状态 `3+|written|`
出发走 `|taken|` 步，正好把 `taken` 逐格写进左带（倒序），头停在右带剩 `rest`。
`taken` 那 `|taken|` 格出发时是空白（`replicate`）。 -/
theorem writeBits_go_gen (bs : List Bool) :
    ∀ (written taken : List Bool), (hbs : bs = written ++ taken) →
    ∀ (l : List (Option Bool)) (rest : List (Option Bool)),
    (writeBitsTM bs).run taken.length
        ⟨⟨3 + written.length, by
            have hlen : written.length + taken.length = bs.length := by
              rw [hbs, List.length_append]
            omega⟩, l, none, List.replicate taken.length none ++ rest⟩
      = ⟨⟨3 + bs.length, by omega⟩,
          taken.reverse.map some ++ l, none, rest⟩ := by
  intro written taken
  induction taken generalizing written with
  | nil =>
      intro hbs l rest
      have hw : written = bs := by
        have h : bs = written := by rw [hbs, List.append_nil]
        exact h.symm
      subst hw
      rfl
  | cons b t ih =>
      intro hbs l rest
      have hlen1 : written.length + (t.length + 1) = bs.length := by
        rw [hbs, List.length_append]; simp
      have hlen2 : (written ++ [b]).length + t.length = bs.length := by
        rw [hbs, List.length_append, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega
      have hlen : written.length < bs.length := by omega
      have hb : bs[written.length]? = some b := by
        rw [hbs]
        simp
      have hrep : List.replicate (t.length + 1) none ++ rest
          = none :: (List.replicate t.length none ++ rest) := by
        simp [List.replicate_succ]
      have hstep := writeBits_step_of_getElem? bs written.length hlen b hb l none none
        (List.replicate t.length none ++ rest)
      have hrun := ih (written ++ [b]) (by rw [hbs, List.append_assoc]; rfl)
        (some b :: l) rest
      have hcfg : (⟨⟨3 + written.length + 1, by omega⟩, some b :: l, none,
            List.replicate t.length none ++ rest⟩ : Cfg (Fin (bs.length + 4)) (Option Bool))
          = ⟨⟨3 + (written ++ [b]).length, by omega⟩, some b :: l, none,
            List.replicate t.length none ++ rest⟩ := by
        refine cfg_ext ?_ rfl rfl rfl
        exact Fin.ext (by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega)
      have step1 : (writeBitsTM bs).run (b :: t).length
              ⟨⟨3 + written.length, by omega⟩, l, none,
                List.replicate (b :: t).length none ++ rest⟩
          = (writeBitsTM bs).run t.length
              ⟨⟨3 + (written ++ [b]).length, by omega⟩, some b :: l, none,
                List.replicate t.length none ++ rest⟩ := by
        rw [show (b :: t).length = t.length + 1 from rfl, hrep]
        have e : (writeBitsTM bs).run (t.length + 1)
              ⟨⟨3 + written.length, by omega⟩, l, none,
                none :: (List.replicate t.length none ++ rest)⟩
            = (writeBitsTM bs).run t.length
              ((writeBitsTM bs).step ⟨⟨3 + written.length, by omega⟩, l, none,
                none :: (List.replicate t.length none ++ rest)⟩) := by
          rw [Nat.add_comm t.length 1]
          exact TM.run_add (writeBitsTM bs) 1 t.length _
        rw [e]
        exact congrArg (fun c => (writeBitsTM bs).run t.length c) (hstep.trans hcfg)
      rw [step1]
      refine hrun.trans ?_
      refine cfg_ext rfl ?_ rfl rfl
      simp [List.reverse_cons, List.append_assoc]

/-- **`writeBits_go`**：从状态 `3` 写整条 `bs`（`|bs|` 步）。 -/
theorem writeBits_go (bs : List Bool) (l : List (Option Bool)) (rest : List (Option Bool)) :
    (writeBitsTM bs).run bs.length
        ⟨⟨3, by omega⟩, l, none, List.replicate bs.length none ++ rest⟩
      = ⟨⟨3 + bs.length, by omega⟩, bs.reverse.map some ++ l, none, rest⟩ :=
  writeBits_go_gen bs [] bs (by simp) l rest

/-! ### §1.1 `refixTM_run`：写定宽码 `|定宽码|+1` 步 -/

/-- **`refixTM` 写完全码**：`|定宽码|` 步写完，再 1 步进接受态。 -/
theorem refixTM_run (c : Code) (w : ℕ)
    (l : List (Option Bool)) (rest : List (Option Bool)) :
    (refixTM c w).run ((fixedEnc c w).length + 1)
        ⟨⟨3, by omega⟩, l, none, List.replicate (fixedEnc c w).length none ++ rest⟩
      = ⟨⟨1, by omega⟩,
          (fixedEnc c w).reverse.map some ++ l, none, rest⟩ := by
  unfold refixTM
  have hbase := writeBits_go (fixedEnc c w) l rest
  rw [TM.run_add (writeBitsTM (fixedEnc c w)) (fixedEnc c w).length 1]
  rw [hbase]
  rw [show (writeBitsTM (fixedEnc c w)).run 1
        ⟨⟨3 + (fixedEnc c w).length, by omega⟩,
          (fixedEnc c w).reverse.map some ++ l, none, rest⟩
      = (writeBitsTM (fixedEnc c w)).step
        ⟨⟨3 + (fixedEnc c w).length, by omega⟩,
          (fixedEnc c w).reverse.map some ++ l, none, rest⟩ from rfl]
  rw [writeBits_accept]

/-- **`refixTM` 空间账**：跑完的已记录宽度 = `|左带| + |定宽码| + |右带|`。 -/
theorem refixTM_width (c : Code) (w : ℕ)
    (l : List (Option Bool)) (rest : List (Option Bool)) :
    PvsNP.UniversalSim.Cfg.width
        ((refixTM c w).run ((fixedEnc c w).length + 1)
          ⟨⟨3, by omega⟩, l, none, List.replicate (fixedEnc c w).length none ++ rest⟩)
      = l.length + (fixedEnc c w).length + rest.length := by
  rw [refixTM_run]
  simp [PvsNP.UniversalSim.Cfg.width, List.length_reverse, List.length_map]
  omega

/-! ## §2 行相位：`q` 行 `a` 项 = 项串上跳 `q·m + a` 项

**设计（与 S2 §2.5 方案 (a) 的差别，写清）**：S2 建议「行计数器 `k+3` 状态」。
这里用一条**更省证明**、状态数**仍是多项式**的等价路线：行相位**并入项相位**。
理由：代码 `rows.flatten` 的项串里，第 `q` 行第 `a` 项正好是第 `q·m + a` 项
（每行恰好 `m` 项，项间隔一格空白），所以「走到第 q 行」=「整条项串上跳 `q·m` 项」。
于是**不需要第二台机**：`fetchTM (k*m)` 直接服务（状态数 `2km+27` 而非 `2m+k+33`；
`k·m ≤ (k+m)²/4`，仍是多项式）。好处是行相位证明**零成本**：直接用 S2 的 `skipItems_go`。 -/

/-- 行块串：各行项串首尾相接（行与行之间自然只有一格空白，因为每项自带一格）。 -/
def rowsCells (w : ℕ) (rows : List (List Ent)) : List (Option Bool) :=
  (rows.map (itemsCells w)).flatten

theorem rowsCells_cons (w : ℕ) (r : List Ent) (rows : List (List Ent)) :
    rowsCells w (r :: rows) = itemsCells w r ++ rowsCells w rows := by
  simp [rowsCells, List.flatten_cons]

/-- **行块串 = 整条项串**。 -/
theorem rowsCells_eq (w : ℕ) (rows : List (List Ent)) :
    rowsCells w rows = itemsCells w rows.flatten := by
  induction rows with
  | nil => simp [rowsCells, itemsCells]
  | cons r rs ih =>
      rw [rowsCells_cons, ih, ← itemsCells_append, List.flatten_cons]

/-- 每行恰好 `m` 项时，`rows.flatten` 的长度 = `k·m`。 -/
theorem flatten_length (rows : List (List Ent)) (m : ℕ)
    (h : ∀ r ∈ rows, r.length = m) :
    rows.flatten.length = rows.length * m := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
      rw [List.flatten_cons, List.length_append, h r (by simp),
        ih (fun x hx => h x (by simp [hx])), List.length_cons]
      ring

/-- 行块串总长 = `k·m·(3w+1)`。 -/
theorem rowsCells_length (w : ℕ) (rows : List (List Ent)) (m : ℕ)
    (h : ∀ r ∈ rows, r.length = m) (hfit : ∀ r ∈ rows, ∀ e ∈ r, EntFits w e) :
    (rowsCells w rows).length = rows.length * m * (3 * w + 1) := by
  rw [rowsCells_eq, itemsCells_length w rows.flatten
    (by intro e he
        obtain ⟨r, hr, her⟩ := List.mem_flatten.mp he
        exact hfit r hr e her), flatten_length rows m h]

/-- **第 `q·m + a` 项 = 第 `q` 行第 `a` 项**（`flatten` 的下标分解，`getElem?` 版：
`Option` 形式不用带长度证明，好 rewrite）。 -/
theorem flatten_get? (rows : List (List Ent)) (m : ℕ) (h : ∀ r ∈ rows, r.length = m)
    (q a : ℕ) (hq : q < rows.length) (ha : a < m) :
    rows.flatten[q * m + a]? = (rows[q])[a]? := by
  induction rows generalizing q with
  | nil => simp at hq
  | cons r rs ih =>
      have hrl : r.length = m := h r (by simp)
      rw [List.flatten_cons]
      cases q with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by omega)]
      | succ q =>
          have hidx : (q + 1) * m + a = r.length + (q * m + a) := by rw [hrl]; ring
          rw [hidx, List.getElem_cons_succ, List.getElem?_append_right (by omega),
            show r.length + (q * m + a) - r.length = q * m + a from by omega,
            ih (fun x hx => h x (by simp [hx])) q (by simpa using hq)]

/-! ### §2.1 整条项串取指机 `codeWalkTM`（= `fetchTM (k·m)`） -/

/-- 整条项串取指机：状态数 `2·(k·m)+27`（S2 `fetchTM` 在 `m := k·m` 的实例）。 -/
def codeWalkTM (k m : ℕ) : TM (Fin (2 * (k * m) + 27)) (Option Bool) := fetchTM (k * m)

/-- **取指（整条项串）**：从第 0 项首格、状态 `3+i` 出发，走 `i·(3w+1)+1` 步，
停在第 `i` 项首格（第 `i` 项 = 第 `q` 行第 `a` 项，当 `i = q·m+a`）。 -/
theorem codeWalk_run (k m : ℕ) (w i : ℕ) (hi : i ≤ k * m) (items : List Ent)
    (hfit : ∀ e ∈ items, EntFits w e) (hlen : i < items.length)
    (l : List (Option Bool)) (c : Option Bool) (r : List (Option Bool))
    (hcells : itemsCells w items = c :: r) :
    ∃ (c' : Option Bool) (r' : List (Option Bool)),
      itemsCells w (items.drop i) = c' :: r' ∧
      (codeWalkTM k m).run (i * (3 * w + 1) + 1)
          ⟨⟨3 + i, by omega⟩, l, c, r⟩
        = ⟨⟨1, by omega⟩, (itemsCells w (items.take i)).reverse ++ l, c', r'⟩ :=
  fetchTM_run (k * m) i hi w items hfit hlen l c r hcells

/-- **行相位**：从第 0 行首项出发，跳 `q` 整行（共 `q·m` 项），
走 `(q·m)·(3w+1)+1` 步停在第 `q` 行首项首格。 -/
theorem skipRows_run {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w)
    (hm : 0 < m) (q : ℕ) (hq : q < k)
    (l : List (Option Bool)) (c : Option Bool) (r : List (Option Bool))
    (hcells : rowsCells w (codeOf M).rows = c :: r) :
    ∃ (c' : Option Bool) (r' : List (Option Bool)),
      itemsCells w (((codeOf M).rows.flatten).drop (q * m)) = c' :: r' ∧
      (codeWalkTM k m).run ((q * m) * (3 * w + 1) + 1)
          ⟨⟨3 + q * m, by
              have hle : q * m ≤ k * m := Nat.mul_le_mul_right m (Nat.le_of_lt hq)
              omega⟩, l, c, r⟩
        = ⟨⟨1, by omega⟩,
            (itemsCells w (((codeOf M).rows.flatten).take (q * m))).reverse ++ l, c', r'⟩ := by
  have hrowslen : (codeOf M).rows.length = k := codeOf_wellFormed M
  have hrows : ∀ r ∈ (codeOf M).rows, r.length = m := by
    intro r hr
    obtain ⟨q', hq'⟩ := List.mem_ofFn.mp hr
    rw [← hq', List.length_ofFn]
  have hfit : ∀ e ∈ (codeOf M).rows.flatten, EntFits w e := by
    intro e he
    obtain ⟨r, hr, her⟩ := List.mem_flatten.mp he
    obtain ⟨q', hq'⟩ := List.mem_ofFn.mp hr
    rw [← hq'] at her
    exact rowItems_fits M q' w hw1 hw2 hw3 e her
  have hlen : q * m < (codeOf M).rows.flatten.length := by
    rw [flatten_length _ m hrows, hrowslen]
    nlinarith
  have hcells' : itemsCells w (codeOf M).rows.flatten = c :: r := by
    rw [← rowsCells_eq]; exact hcells
  have hcont := codeWalk_run k m w (q * m) (Nat.mul_le_mul_right m (Nat.le_of_lt hq))
    _ hfit hlen l c r hcells'
  obtain ⟨c', r', hdrop, hrun⟩ := hcont
  exact ⟨c', r', hdrop, hrun⟩

/-- 整条项串的每项都装得进 `w`。 -/
theorem codeItems_fits {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w) :
    ∀ e ∈ (codeOf M).rows.flatten, EntFits w e := by
  intro e he
  obtain ⟨r, hr, her⟩ := List.mem_flatten.mp he
  obtain ⟨q', hq'⟩ := List.mem_ofFn.mp hr
  rw [← hq'] at her
  exact rowItems_fits M q' w hw1 hw2 hw3 e her

/-- `flatten` 第 `q·m+a` 项就是 `entryOf M q a`（`getElem?` 形式）。 -/
theorem codeItems_get? {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    (codeOf M).rows.flatten[(q : ℕ) * m + (a : ℕ)]? = some (entryOf M q a) := by
  have hrowslen : (codeOf M).rows.length = k := codeOf_wellFormed M
  have hrows : ∀ r ∈ (codeOf M).rows, r.length = m := by
    intro r hr
    obtain ⟨q', hq'⟩ := List.mem_ofFn.mp hr
    rw [← hq', List.length_ofFn]
  rw [flatten_get? _ m hrows (q : ℕ) (a : ℕ) (by rw [hrowslen]; exact q.isLt) a.isLt]
  rw [show ((codeOf M).rows)[(q : ℕ)] = rowItems M q from List.getElem_ofFn ..]
  rw [show rowItems M q = List.ofFn (fun a : Fin m => entryOf M q a) from rfl,
    List.getElem?_ofFn, dite_eq_left a.isLt]

/-- `flatten` 第 `q·m+a` 项就是 `entryOf M q a`（`get` 形式）。 -/
theorem codeItems_get {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m)
    (hlen : (q : ℕ) * m + (a : ℕ) < (codeOf M).rows.flatten.length) :
    (codeOf M).rows.flatten.get ⟨(q : ℕ) * m + (a : ℕ), hlen⟩ = entryOf M q a := by
  have h := codeItems_get? M q a
  rw [List.getElem?_eq_getElem (h := hlen)] at h
  exact Option.some.inj h

/-- 整条项串 `drop (q·m+a)` 的长度账（取指用）。 -/
theorem codeItems_index_lt {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m)
    (ha : (a : ℕ) + 1 ≤ m) :
    (q : ℕ) * m + (a : ℕ) < (codeOf M).rows.flatten.length := by
  have hrows : ∀ r ∈ (codeOf M).rows, r.length = m := by
    intro r hr
    obtain ⟨q', hq'⟩ := List.mem_ofFn.mp hr
    rw [← hq', List.length_ofFn]
  rw [flatten_length _ m hrows, codeOf_wellFormed]
  show (q : ℕ) * m + (a : ℕ) < k * m
  have h2 : ((q : ℕ) + 1) * m ≤ k * m := Nat.mul_le_mul_right m (by have := q.isLt; omega)
  nlinarith

/-- **取指的语义（整条项串）**：停在第 `q·m+a` 项首格时，定宽解码器读出 `entryOf M q a`。 -/
theorem codeWalk_entry {k m : ℕ} (M : TM (Fin k) (Fin m)) (w : ℕ)
    (hw1 : k + 1 < w) (hw2 : m + 1 < w) (hw3 : 3 < w) (_hm : 0 < m)
    (q : Fin k) (a : Fin m) :
    readEntW w (deOption (itemsCells w
        (((codeOf M).rows.flatten).drop ((q : ℕ) * m + (a : ℕ)))))
      = some (entryOf M q a,
          false :: deOption (itemsCells w
            (((codeOf M).rows.flatten).drop ((q : ℕ) * m + (a : ℕ) + 1)))) := by
  have hlen := codeItems_index_lt M q a (by have := a.isLt; omega)
  rw [itemsCells_readEntW w _ (codeItems_fits M w hw1 hw2 hw3) _ hlen,
    codeItems_get M q a hlen]

/-! ## §3 语义核心：一步完全由 `entryOf` 的三个字段决定

这段是第 6/7 条的「语义那一半」，**不依赖任何带子布局**：`entryOf M q a = ⟨dst, sym, dir⟩`
三个字段合起来就是 `M.δ q a` 的全部信息，于是「按 `dst` 改状态、按 `sym` 写格、
按 `dir` 移头」这一步**逐字等于** `M.step`。第 4 段要证的只是「那台带子机器确实实现
`stepByEntry` 这个函数」。 -/

/-- 方向反编码（`dirCode` 的逆）。 -/
def dirOfCode : ℕ → Dir
  | 0 => Dir.left
  | 1 => Dir.right
  | _ => Dir.stay

theorem dirOfCode_dirCode (d : Dir) : dirOfCode (UnivFinS1.dirCode d) = d := by
  cases d <;> rfl

/-- `entryOf` 的三个字段（定义展开）。 -/
theorem entryOf_dst {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    (entryOf M q a).dst = ((M.δ q a).1 : ℕ) := rfl

theorem entryOf_sym {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    (entryOf M q a).sym = ((M.δ q a).2.1 : ℕ) := rfl

theorem entryOf_dir {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m) :
    (entryOf M q a).dir = UnivFinS1.dirCode ((M.δ q a).2.2) := rfl

/-- **按入口字段走一步**：写 `sym`、按 `dir` 移头、进 `dst`。 -/
def stepByEntry {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m)
    (l r : List (Fin m)) : Cfg (Fin k) (Fin m) :=
  TM.move M ⟨(entryOf M q a).dst, by have := entryOf_bounds M q a; omega⟩ l
    ⟨(entryOf M q a).sym, by have := entryOf_bounds M q a; omega⟩ r
    (dirOfCode (entryOf M q a).dir)

/-- **语义核心（`simStep_eq` 的纯语义版）**：非停机格局上，按 `entryOf` 三个字段走一步
= `M.step`。格局**逐字相等**（同一个 `Cfg`），所以第 4 段只差「带子机器实现
`stepByEntry`」这一层编码/解码。 -/
theorem stepByEntry_eq {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m)
    (l r : List (Fin m)) (hnh : ¬ M.halted ⟨q, l, a, r⟩) :
    stepByEntry M q a l r = M.step ⟨q, l, a, r⟩ := by
  unfold stepByEntry TM.step
  rw [if_neg hnh]
  have hq' : (⟨(entryOf M q a).dst, by have := entryOf_bounds M q a; omega⟩ : Fin k)
      = (M.δ q a).1 := Fin.ext rfl
  have ha' : (⟨(entryOf M q a).sym, by have := entryOf_bounds M q a; omega⟩ : Fin m)
      = (M.δ q a).2.1 := Fin.ext rfl
  have hdir' : dirOfCode (entryOf M q a).dir = (M.δ q a).2.2 := by
    rw [show (entryOf M q a).dir = UnivFinS1.dirCode ((M.δ q a).2.2) from rfl, dirOfCode_dirCode]
  rw [hq', ha', hdir']

/-- 反方向（第 4 段引用更方便）：`M.step` = 按字段走一步。 -/
theorem step_eq_stepByEntry {k m : ℕ} (M : TM (Fin k) (Fin m)) (q : Fin k) (a : Fin m)
    (l r : List (Fin m)) (hnh : ¬ M.halted ⟨q, l, a, r⟩) :
    M.step ⟨q, l, a, r⟩ = stepByEntry M q a l r :=
  (stepByEntry_eq M q a l r hnh).symm

/-! ## §4 `walkTM D`：从当前位置**右走恰好 D 格**（常数偏移搬运的骨架）

`copySpanTM`（NOTES_L22_S3 §4.2）每一步要「从 A 游标走常数 `d` 格到 B 游标」。
这台机就是那个动作：状态 `3+k` = 「已走 k 格、还要走 `D-k` 格」，`D` 是常数（写在机器里）。
状态数 `D+4`。 -/

/-- 右走恰好 `D` 格后进接受态（`D` 是常数）。 -/
def walkTM (D : ℕ) : TM (Fin (D + 4)) (Option Bool) where
  start := ⟨3, by omega⟩
  accept := ⟨1, by omega⟩
  reject := ⟨2, by omega⟩
  blank := none
  inp := some
  δ := fun q a =>
    let i : ℕ := (q : ℕ)
    if h : 3 ≤ i ∧ i < 3 + D then (⟨i + 1, by omega⟩, a, Dir.right)
    else (⟨1, by omega⟩, a, Dir.stay)

/-- 一步：还没走满就右移一格。 -/
theorem walkTM_step {D k : ℕ} (hk : k < D) (l : List (Option Bool)) (a c' : Option Bool)
    (r' : List (Option Bool)) :
    (walkTM D).step ⟨⟨3 + k, by omega⟩, l, a, c' :: r'⟩
      = ⟨⟨3 + k + 1, by omega⟩, a :: l, c', r'⟩ := by
  have hh : ¬ (walkTM D).halted ⟨⟨3 + k, by omega⟩, l, a, c' :: r'⟩ := by
    simp only [TM.halted, walkTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [if_neg hh]
  rw [show (walkTM D).δ ⟨3 + k, by omega⟩ a
        = (⟨3 + k + 1, by omega⟩, a, Dir.right) from by
    simp only [walkTM]
    rw [dite_eq_left (show 3 ≤ 3 + k ∧ 3 + k < 3 + D from ⟨by omega, by omega⟩)]]
  simp only [TM.move]

/-- 走满 `D` 格（状态 `3+k`，`k = D`）：就地进接受态。 -/
theorem walkTM_accept {D k : ℕ} (hk : k = D) (l : List (Option Bool)) (a : Option Bool)
    (r : List (Option Bool)) :
    (walkTM D).step ⟨⟨3 + k, by omega⟩, l, a, r⟩ = ⟨⟨1, by omega⟩, l, a, r⟩ := by
  have hh : ¬ (walkTM D).halted ⟨⟨3 + k, by omega⟩, l, a, r⟩ := by
    simp only [TM.halted, walkTM, Fin.mk.injEq]
    omega
  unfold TM.step
  rw [if_neg hh]
  rw [show (walkTM D).δ ⟨3 + k, by omega⟩ a = (⟨1, by omega⟩, a, Dir.stay) from by
    simp only [walkTM]
    rw [dite_eq_right (show ¬ (3 ≤ 3 + k ∧ 3 + k < 3 + D) from by omega)]]
  simp only [TM.move]

/-- **`walkTM` 主引理**：从 `3+k` 出发走 `n+1` 步（`n` 格 + 收尾），右带要够长。
（结果用 `drop n` 的 `headD`/`tail` 表述：免得在陈述里带长度证明。） -/
theorem walkTM_go (D : ℕ) :
    ∀ (n k : ℕ) (_hk : k + n = D), ∀ (l : List (Option Bool)) (a : Option Bool)
      (cells : List (Option Bool)), n ≤ cells.length →
    (walkTM D).run (n + 1) ⟨⟨3 + k, by omega⟩, l, a, cells⟩
      = ⟨⟨1, by omega⟩, ((a :: cells).take n).reverse ++ l,
          ((a :: cells).drop n).headD none, ((a :: cells).drop n).tail⟩ := by
  intro n
  induction n with
  | zero =>
      intro k hk l a cells _
      have hkD : k = D := by omega
      rw [show (0 + 1 : ℕ) = 1 from rfl]
      rw [show (walkTM D).run 1 ⟨⟨3 + k, by omega⟩, l, a, cells⟩
            = (walkTM D).step ⟨⟨3 + k, by omega⟩, l, a, cells⟩ from rfl,
        walkTM_accept hkD]
      simp
  | succ n ih =>
      intro k hk l a cells hlen
      have hkD : k < D := by omega
      obtain ⟨c, cs, rfl⟩ : ∃ c cs, cells = c :: cs := by
        cases cells with
        | nil => simp at hlen
        | cons c cs => exact ⟨c, cs, rfl⟩
      have hlen' : n ≤ cs.length := by simpa using hlen
      rw [show (n + 1 + 1 : ℕ) = (n + 1) + 1 from rfl]
      rw [show (walkTM D).run ((n + 1) + 1) ⟨⟨3 + k, by omega⟩, l, a, c :: cs⟩
            = (walkTM D).run (n + 1)
                ((walkTM D).step ⟨⟨3 + k, by omega⟩, l, a, c :: cs⟩) from rfl]
      rw [walkTM_step hkD l a c cs]
      rw [show ((⟨3 + k + 1, by omega⟩) : Fin (D + 4)) = ⟨3 + (k + 1), by omega⟩ from
        Fin.ext rfl]
      rw [ih (k + 1) (by omega) (a :: l) c cs hlen']
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.nil_append, List.drop_succ_cons, List.cons_append]

/-- **`walkTM_run`**：从当前位置（起点状态 `3`）右走 `D` 格，共 `D+1` 步。 -/
theorem walkTM_run (D : ℕ) (l : List (Option Bool)) (a : Option Bool)
    (cells : List (Option Bool)) (hlen : D ≤ cells.length) :
    (walkTM D).run (D + 1) ⟨⟨3, by omega⟩, l, a, cells⟩
      = ⟨⟨1, by omega⟩, ((a :: cells).take D).reverse ++ l,
          ((a :: cells).drop D).headD none, ((a :: cells).drop D).tail⟩ := by
  have h := walkTM_go D D 0 (by omega) l a cells (by simpa using hlen)
  simpa using h

/-! ## §5 公理白名单核对 -/

#print axioms PvsNP.UnivFinS3.writeBits_go
#print axioms PvsNP.UnivFinS3.refixTM_run
#print axioms PvsNP.UnivFinS3.rowsCells_eq
#print axioms PvsNP.UnivFinS3.flatten_get?
#print axioms PvsNP.UnivFinS3.skipRows_run
#print axioms PvsNP.UnivFinS3.codeWalk_entry
#print axioms PvsNP.UnivFinS3.stepByEntry_eq
#print axioms PvsNP.UnivFinS3.walkTM_go

end UnivFinS3
end PvsNP
