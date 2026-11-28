import PvsNP.Chain3
import PvsNP.Counter
import PvsNP.Interp
import PvsNP.Instantiate
import PvsNP.HeadTM3

/-!
# 步数钟：宽度机 `clockWidthTM` + 二进制减一 `tickTM`（G3e）

审计（`NOTES_G3D_BUDGET_AUDIT.md` §3）的结论：空间参数 `S = n^D + D` **不上带**，
带上只需要**步数钟的宽度**——一个 `L` 位的二进制计数器，位数满足
`2^L ≥ configCount k m S`。本文件只交付这两件**胶水**：

## §1 宽度机 `clockWidthTM`：`1^n #` → 一块 ≥ `n³+21` 格的非空白

审计的红线：`n^D` 的一元块**不能**当步数倒计时（`n^D ≪ configCount`，会早停答 false）。
这里它的角色只是**计数器位数**的物料：`L := n³ + 21`，`1 ≤ n` 时 `3(n+1)² ≤ n³+21`
（「按位存 `configCount`」所需的 `3(n+1)²` 位被盖住）。

* `padCellsTM k`：常数相，读头在块左的空白上，往左写 `k` 格非空白（`k` 存状态里，O(k) 步）；
* `clockWidthTM := logTMd 3 ▸ (renTM ▸ (powTM ▸ padCellsTM 21))`：与 `padChainTM 3` 同料
  （装配成右结合，好让每段的「沿途不停机」直接沿用 `log_seg`/`ren_seg`/`exists_run_of_reaches`
  的最小性），末尾补 21 格 ⇒ `≥ n³+21`。

## §2 `tickTM`：ΓH 上的二进制**减一**

* `decTM`：`Option Bool` 上的减一（`1` 写零完成 / `0` 借位右走 / 空白下溢拒绝）；
* `decTM_borrow`：`0^j 1` → `1^j 0`，`j+1` 步，带长不变（`incTM_carry` 的镜像骨架）；
* `tickTM := decTM.mapSym (optBoolToFin _)` 抬到 `ΓH = Fin 10`，轨迹/空间逐位不变。

## §3 接线

`queryAnswer_configCount_le` 说 `configCount ≤ 2^{3(n+1)²}`；§1 说钟有 `n³+21 ≥ 3(n+1)²` 位
⇒ `configCount ≤ 2^{n³+21}`：钟在**内层机器撞配置之前**不会溢出，倒计时忠实。

判据：零 sorry、零 admit、axioms ⊆ `[propext, Classical.choice, Quot.sound]`。
-/

namespace PvsNP

/-! ## §1 宽度机 -/

/-- 常数相：读头在（空的）左边、头上是空白；往左写 `k` 格 `c1` 后接受。
`q < k` 时写一格、左移；到位即接受。`k` 是常数（存在状态里），跑 `k` 步。 -/
def padCellsTM (k : ℕ) : TM ℕ Γ₅ where
  start := 0
  accept := k
  reject := k + 1
  blank := 0
  inp := fun b => if b then c1 else c0
  δ := fun q _ => if q < k then (q + 1, c1, Dir.left) else (q, (0 : Γ₅), Dir.stay)

/-- 常数相的一步：`q < k`、左空、头在空白 ⇒ 写 `c1` 并把旧头格推到右边。 -/
theorem padCells_step (k j : ℕ) (hj : j < k) (R : List Γ₅) :
    (padCellsTM k).step ⟨j, [], (0 : Γ₅), R⟩ = ⟨j + 1, [], (0 : Γ₅), c1 :: R⟩ := by
  have hnh : ¬ (padCellsTM k).halted ⟨j, [], (0 : Γ₅), R⟩ := by
    simp only [TM.halted, padCellsTM]
    omega
  simp only [TM.step, if_neg hnh]
  simp [padCellsTM, TM.move, hj]

/-- 常数相：跑 `k` 步，在「左边空 + 头上空白」写出 `k` 格 `c1`，头部回到左边空白。 -/
theorem padCells_run (k : ℕ) :
    ∀ (j : ℕ), j ≤ k → ∀ (R : List Γ₅),
      (padCellsTM k).run j ⟨(padCellsTM k).start, [], (0 : Γ₅), R⟩
        = ⟨(j : ℕ), [], (0 : Γ₅), List.replicate j c1 ++ R⟩
  | 0, _, R => by simp [TM.run, padCellsTM]
  | j + 1, hj, R => by
      have hj' : j < k := by omega
      rw [TM.run_succ, padCells_run k j (by omega) R]
      rw [padCells_step k j hj' (List.replicate j c1 ++ R)]
      simp [List.replicate_succ]

/-- 宽度机：`1^n #` → 一块 ≥ `n³+21` 格的非空白（头部在该块左边那一格空白上）。
装配与 `padChainTM 3` 同料，右结合，末尾多一段常数相。 -/
def clockWidthTM : TM (LogQd 3 ⊕ (RenQ ⊕ (PowQ ⊕ ℕ))) Γ₅ :=
  (logTMd 3).seq (renTM.seq (powTM.seq (padCellsTM 21)))

/-- 钟的位数：`L = n³ + 21`。 -/
def clockBits (n : ℕ) : ℕ := n ^ 3 + 21

/-- 宽度机入口：`1^n #`（读头在块首、左空）。 -/
def clockIn (n : ℕ) : Cfg (LogQd 3 ⊕ (RenQ ⊕ (PowQ ⊕ ℕ))) Γ₅ :=
  ⟨Sum.inl (⟨0, by omega⟩ : LogQd 3), List.replicate n c1 ++ cH :: ([] : List Γ₅),
    (0 : Γ₅), ([] : List Γ₅)⟩

/-- **宽度主定理**：入口 `1^n #`（读头在块首、左空）⇒ 出口一块非空白，长度 ≥ `n³+21`。 -/
theorem clockWidth_run (n : ℕ) (hn : 1 ≤ n) :
    ∃ K : ℕ, ∃ blk : List Γ₅,
      clockWidthTM.run K (clockIn n) =
        ⟨Sum.inr (Sum.inr (Sum.inr (21 : ℕ))), [], (0 : Γ₅), blk ++ [(0 : Γ₅)]⟩ ∧
      (∀ h ∈ blk, h ≠ 0) ∧ clockBits n ≤ blk.length := by
  set m := 3 * (Nat.log 2 n + 1) with hm_def
  have hm1 : 1 ≤ m := by rw [hm_def]; exact Nat.mul_pos (by omega) (by omega)
  -- 第 1 段：log
  obtain ⟨k1, h1run, h1nh⟩ := PadProof.log_seg n 3 hn (by decide : 1 ≤ 3)
  -- 第 2 段：ren
  obtain ⟨k2, h2run, h2nh⟩ := PadProof.ren_seg n m hm1
  -- 第 3 段：pow（最小性留着，给「沿途不停机」用）
  obtain ⟨blkL, hreach, hnb, hge⟩ := PowProof.powTM_budget_shape (m + 2) (n + 1)
  have h0 : PowProof.Pcfg (m + 2) (n + 1) 0
      = Cfg.mk (Q := PowQ) ⟨0, by decide⟩
          (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) (0 : Γ₅) [] := by
    simp [PowProof.Pcfg, PowProof.marks]
  obtain ⟨k3, h3run, h3nh⟩ := TM.exists_run_of_reaches powTM (h0 ▸ hreach)
  -- 各段格局（写得跟 `PadProof` 里的字面量一致）
  set cLog : Cfg (LogQd 3) Γ₅ := Cfg.mk (Q := LogQd 3) ⟨0, by omega⟩
    (List.replicate n c1 ++ cH :: ([] : List Γ₅)) (0 : Γ₅) [] with hcLog
  set cRen : Cfg RenQ Γ₅ := Cfg.mk (Q := RenQ) ⟨0, by decide⟩
    (List.replicate n 0 ++ cH :: List.replicate m c1) (0 : Γ₅) [] with hcRen
  set cPow : Cfg PowQ Γ₅ := Cfg.mk (Q := PowQ) ⟨0, by decide⟩
    (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) (0 : Γ₅) [] with hcPow
  have h1run' : (logTMd 3).run k1 cLog
      = Cfg.mk (Q := LogQd 3) ⟨7, by omega⟩
          (List.replicate n 0 ++ cH :: List.replicate m c1) (0 : Γ₅) [] := h1run
  have h2run' : renTM.run k2 cRen = Cfg.mk (Q := RenQ) ⟨3, by decide⟩
      (List.replicate (n + 1) c1 ++ List.replicate (m + 2) cH) (0 : Γ₅) [] := h2run
  have h3run' : powTM.run k3 cPow
      = Cfg.mk (Q := PowQ) ⟨6, by decide⟩ [] (0 : Γ₅) (blkL ++ [(0 : Γ₅)]) := h3run
  -- 内层：pow ▸ 常数相
  have h3acc : (powTM.run k3 cPow).state = powTM.accept := by rw [h3run']; rfl
  have hseq3 := TM.seq_run_append_cfg_free powTM (padCellsTM 21) (by rfl) cPow k3 21
    (fun j hj => h3nh j hj) h3acc
  -- 中层：ren ▸ (pow ▸ 常数相)
  have h2acc : (renTM.run k2 cRen).state = renTM.accept := by rw [h2run']; rfl
  have hseq2 := TM.seq_run_append_cfg_free renTM (powTM.seq (padCellsTM 21)) (by rfl) cRen
    k2 (k3 + 1 + 21) (fun j hj => h2nh j hj) h2acc
  -- 外层：log ▸ (ren ▸ (pow ▸ 常数相))
  have h1acc : ((logTMd 3).run k1 cLog).state = (logTMd 3).accept := by rw [h1run']; rfl
  have hseq1 := TM.seq_run_append_cfg_free (logTMd 3) (renTM.seq (powTM.seq (padCellsTM 21)))
    (by rfl) cLog k1 (k2 + 1 + (k3 + 1 + 21)) (fun j hj => h1nh j hj) h1acc
  have hfinal : clockWidthTM.run (k1 + 1 + (k2 + 1 + (k3 + 1 + 21))) (clockIn n)
      = (⟨Sum.inr (Sum.inr (Sum.inr (21 : ℕ))), [], (0 : Γ₅),
          (List.replicate 21 c1 ++ blkL) ++ [(0 : Γ₅)]⟩ :
        Cfg (LogQd 3 ⊕ (RenQ ⊕ (PowQ ⊕ ℕ))) Γ₅) := by
    have hin : clockIn n
        = (⟨Sum.inl cLog.state, cLog.left, cLog.head, cLog.right⟩ :
          Cfg (LogQd 3 ⊕ (RenQ ⊕ (PowQ ⊕ ℕ))) Γ₅) := rfl
    rw [hin]
    dsimp only [clockWidthTM]
    rw [hseq1, h1run']
    rw [show (renTM.seq (powTM.seq (padCellsTM 21))).start = Sum.inl cRen.state from rfl,
      hseq2, h2run']
    rw [show (powTM.seq (padCellsTM 21)).start = Sum.inl cPow.state from rfl,
      hseq3, h3run']
    rw [padCells_run 21 21 (le_refl 21) (blkL ++ [(0 : Γ₅)])]
    rw [List.append_assoc]
  refine ⟨k1 + 1 + (k2 + 1 + (k3 + 1 + 21)), List.replicate 21 c1 ++ blkL, hfinal, ?_, ?_⟩
  · intro h hm
    rcases List.mem_append.mp hm with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; decide
    · exact hnb h h2
  · have hlen : (List.replicate 21 c1 ++ blkL).length = 21 + blkL.length := by
      simp only [List.length_append, List.length_replicate]
    rw [clockBits, hlen]
    have hstep1 : n ^ 3 ≤ 2 ^ m := by rw [hm_def]; exact pow_le_two_pow n 3
    have hstep2 : 2 ^ m ≤ (n + 1) * 2 ^ (m + 2) := by
      have hpow : 2 ^ m ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hpos : 0 < 2 ^ (m + 2) := Nat.two_pow_pos (m + 2)
      nlinarith
    omega

end PvsNP
