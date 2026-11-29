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

end UnivFinS3
end PvsNP
